/-
# The Cantor-space measure construction

For a semimeasure `μ` that is an exact measure (`IsMeasure μ`) with unit root mass
(`μ [] = 1`), this file constructs the genuine probability measure `cantorMeasure μ`
on the Cantor space `ℕ → Bool` whose mass on the cylinder of a string `x` is `μ x`.
This is the measure-theoretic incarnation of the "semimeasure as sub-probability
measure on `2^≤ω`" picture from `Defs.lean`, specialised to the no-halting case.

The construction goes through the Ionescu–Tulcea theorem (`Kernel.trajMeasure`):
the state spaces are all `Bool`, the root distribution is `rootDist μ`, and the
one-step kernel `stepKernel μ n` reproduces Solomonoff's normalization ratio
`μ (b :: s) / succMass μ s` (Bayes' rule for the immortal process), falling back to
a fair coin on the (never-taken, when `μ` is everywhere positive) zero-mass branch
so that the kernel is unconditionally Markov.

Main results:
* `cantorMeasure_pathCyl` — the defining property: `cantorMeasure μ (pathCyl x) = μ x`.
* `cantorMeasure_unique` — two probability measures agreeing on all cylinders agree
  everywhere (uniqueness of the construction).
* `ratio_setIntegral_le` — the one-step set-integral inequality on cylinder atoms for
  the Solomonoff dominance ratio `ratio ρ μ`, together with its adaptedness
  (`ratio_stronglyAdapted`) and integrability (`ratio_integrable`).
* `ratio_supermartingale` — the atom-level inequality bundled, via
  `MeasureTheory.supermartingale_of_setIntegral_succ_le` and a finite-additivity
  argument over the finite history space (`ratio_succ_setIntegral_le`), into a
  genuine `MeasureTheory.Supermartingale`.  **Note the index shift**: the bundled
  process is `fun n ↦ ratio ρ μ (n + 1)`, not `ratio ρ μ` itself — see that theorem's
  docstring for why the unshifted statement is provably false.
* `ratio_ae_tendsto` — a.s. convergence of `ratio ρ μ n z` as `n → ∞` (via mathlib's
  martingale convergence theorem, negated from `Submartingale.exists_ae_tendsto_of_bdd`).
* `ratio_liminf_pos_of_dominates` — **qualitative Solomonoff completeness**: if `ρ`
  dominates `μ`, the a.s. limit of the ratio is strictly positive.
-/

import SemimeasureTheory.Normalization
import SemimeasureTheory.CountableBarrier
import SemimeasureTheory.Dominance

open scoped ENNReal
open MeasureTheory ProbabilityTheory Preorder Finset Function
open Semimeasure

noncomputable section

/-! ## Cylinders on the Cantor space -/

/-- The cylinder of the string `x`: infinite paths whose length-`|x|` prefix is `x`.
This reuses the `IsPrefixOf` convention from `CountableBarrier.lean` (newest bit at
the head of the list). -/
def pathCyl (x : List Bool) : Set (ℕ → Bool) := {z | IsPrefixOf z x}

@[simp] lemma pathCyl_nil : pathCyl [] = Set.univ := by
  ext z; simp [pathCyl, IsPrefixOf]

lemma pathCyl_cons (b : Bool) (y : List Bool) :
    pathCyl (b :: y) = pathCyl y ∩ (fun z : ℕ → Bool => z y.length) ⁻¹' {b} := by
  ext z
  simp [pathCyl, IsPrefixOf]

lemma measurableSet_pathCyl (x : List Bool) : MeasurableSet (pathCyl x) := by
  induction x with
  | nil => simp
  | cons b y ih =>
    rw [pathCyl_cons]
    exact ih.inter ((measurable_pi_apply y.length) (measurableSet_singleton b))

/-- The two length-`(|y|+1)` extensions of `y` partition its cylinder. -/
lemma pathCyl_union (y : List Bool) : pathCyl y = pathCyl (false :: y) ∪ pathCyl (true :: y) := by
  rw [pathCyl_cons, pathCyl_cons]
  ext z
  by_cases hb : z y.length
  · simp [hb]
  · simp [Bool.eq_false_iff.2 hb]

lemma pathCyl_disjoint (y : List Bool) :
    Disjoint (pathCyl (false :: y)) (pathCyl (true :: y)) := by
  rw [pathCyl_cons, pathCyl_cons, Set.disjoint_left]
  intro z hzf hzt
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hzf hzt
  exact absurd (hzf.2.symm.trans hzt.2) (by decide)

/-! ## Finite histories

`Hist n := Π i : Iic n, Bool` is the state space of trajectories up to time `n`
(inclusive), i.e. `n + 1` bits.  `histString` reads such a history off as a
`List Bool` (newest bit, i.e. time `n`, at the head, matching the `IsPrefixOf`
convention); `histOf` is built directly from a list and is a two-sided inverse of
`histString` on lists of the matching length (`histString_histOf` below). -/

/-- The constant state family `n ↦ Bool` used to feed the Ionescu–Tulcea machinery
(`Kernel.partialTraj`, `Kernel.traj`): spelling it as a named function (rather than
the literal `Bool`) lets Lean's elaborator pattern-match the implicit state family
of those constructions instead of failing at a higher-order unification problem. -/
abbrev CState : ℕ → Type := fun _ => Bool

/-- The finite history space at time `n`: an assignment of a bit to every time
`i ≤ n`. -/
abbrev Hist (n : ℕ) := Π i : Iic n, CState i

/-- Read off a finite history as a string, newest bit (time `n`) at the head. -/
def histString : (n : ℕ) → Hist n → List Bool
  | 0, h => [h ⟨0, mem_Iic.2 le_rfl⟩]
  | (n + 1), h =>
      h ⟨n + 1, mem_Iic.2 le_rfl⟩ ::
        histString n (frestrictLe₂ (π := CState) (Nat.le_succ n) h)

@[simp] lemma histString_length (n : ℕ) (h : Hist n) : (histString n h).length = n + 1 := by
  induction n with
  | zero => simp [histString]
  | succ n ih => simp [histString, ih]

/-- Build a finite history directly from a list: the bit at time `i ≤ n` is read off
by walking into the list from the head. -/
def histOf : (n : ℕ) → List Bool → Hist n
  | 0, x => fun _ => x.headI
  | (n + 1), x => fun i =>
      if hcase : (i : ℕ) = n + 1 then x.headI
      else histOf n x.tail ⟨i, mem_Iic.2 (by
        have hi : (i : ℕ) ≤ n + 1 := mem_Iic.1 i.2
        omega)⟩

/-- The top bit of `histOf (n + 1) (b :: y)` (the level-`(n+1)` coordinate) is `b`, for
*any* tail `y` — `histOf` peels off list structure independently of length matching. -/
lemma histOf_succ_top (n : ℕ) (b : Bool) (y : List Bool) :
    (histOf (n + 1) (b :: y)) ⟨n + 1, mem_Iic.2 le_rfl⟩ = b := by
  simp [histOf]

/-- Restricting `histOf (n + 1) (b :: y)` to `Iic n` recovers `histOf n y` — again for
*any* tail `y`. -/
lemma histOf_succ_restrict (n : ℕ) (b : Bool) (y : List Bool) :
    frestrictLe₂ (π := CState) (Nat.le_succ n) (histOf (n + 1) (b :: y)) = histOf n y := by
  funext i
  have hi : (i : ℕ) ≤ n := mem_Iic.1 i.2
  have hne : (i : ℕ) ≠ n + 1 := by omega
  simp only [frestrictLe₂_apply]
  show (if hcase : (i : ℕ) = n + 1 then (b :: y).headI
        else histOf n (b :: y).tail ⟨i, _⟩) = histOf n y i
  rw [dif_neg hne]
  rfl

/-- **Round trip**: reading a length-`(n+1)` list off `histOf` and back through
`histString` recovers the list. -/
lemma histString_histOf :
    ∀ (n : ℕ) (x : List Bool), x.length = n + 1 → histString n (histOf n x) = x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    match x, hx with
    | [b], _ => simp [histString, histOf]
  | succ n ih =>
    intro x hx
    match x, hx with
    | (b :: y), hx =>
      have hy : y.length = n + 1 := by simpa using hx
      show histString (n + 1) (histOf (n + 1) (b :: y)) = b :: y
      rw [histString, histOf_succ_top, histOf_succ_restrict, ih y hy]

/-- The cylinder-membership criterion for `histString`: an infinite path extends the
history string of `h` iff its restriction to `Iic n` is exactly `h`. -/
lemma isPrefixOf_histString_iff :
    ∀ (n : ℕ) (h : Hist n) (z : ℕ → Bool),
      IsPrefixOf z (histString n h) ↔ frestrictLe n z = h := by
  intro n
  induction n with
  | zero =>
    intro h z
    show IsPrefixOf z [h ⟨0, mem_Iic.2 le_rfl⟩] ↔ frestrictLe 0 z = h
    show (IsPrefixOf z [] ∧ z ([] : List Bool).length = h ⟨0, mem_Iic.2 le_rfl⟩) ↔ _
    constructor
    · rintro ⟨-, hz⟩
      funext i
      have : i = (⟨0, mem_Iic.2 le_rfl⟩ : Iic 0) := Subsingleton.elim i _
      rw [this, frestrictLe_apply]
      simpa using hz
    · intro hz
      refine ⟨trivial, ?_⟩
      have := congrFun hz ⟨0, mem_Iic.2 le_rfl⟩
      rw [frestrictLe_apply] at this
      simpa using this
  | succ n ih =>
    intro h z
    show (IsPrefixOf z (histString n
          (frestrictLe₂ (π := CState) (Nat.le_succ n) h))
        ∧ z (histString n (frestrictLe₂ (π := CState) (Nat.le_succ n) h)).length
          = h ⟨n + 1, mem_Iic.2 le_rfl⟩) ↔ frestrictLe (n + 1) z = h
    rw [ih (frestrictLe₂ (π := CState) (Nat.le_succ n) h) z, histString_length]
    constructor
    · rintro ⟨hrestrict, htop⟩
      funext i
      have hi : (i : ℕ) ≤ n + 1 := mem_Iic.1 i.2
      rcases eq_or_lt_of_le hi with heq | hlt
      · have hival : i = (⟨n + 1, mem_Iic.2 le_rfl⟩ : Iic (n + 1)) := Subtype.ext heq
        rw [hival, frestrictLe_apply]
        exact htop
      · have hin : (i : ℕ) ≤ n := by omega
        have := congrFun hrestrict ⟨(i : ℕ), mem_Iic.2 hin⟩
        rw [frestrictLe_apply, frestrictLe₂_apply] at this
        simpa using this
    · intro hz
      refine ⟨?_, ?_⟩
      · funext i
        have hin : (i : ℕ) ≤ n + 1 := le_trans (mem_Iic.1 i.2) (Nat.le_succ n)
        have := congrFun hz ⟨(i : ℕ), mem_Iic.2 hin⟩
        rw [frestrictLe_apply] at this
        rw [frestrictLe₂_apply]
        simpa using this
      · have := congrFun hz ⟨n + 1, mem_Iic.2 le_rfl⟩
        rw [frestrictLe_apply] at this
        simpa using this

/-- The cylinder of `x` (`x.length = n + 1`) is exactly the preimage, under
restriction to `Iic n`, of the singleton `{histOf n x}`. -/
lemma pathCyl_eq_frestrictLe_preimage {n : ℕ} {x : List Bool} (hx : x.length = n + 1) :
    pathCyl x = (frestrictLe n) ⁻¹' ({histOf n x} : Set (Hist n)) := by
  have hrw : x = histString n (histOf n x) := (histString_histOf n x hx).symm
  ext z
  show IsPrefixOf z x ↔ frestrictLe n z ∈ ({histOf n x} : Set (Hist n))
  rw [Set.mem_singleton_iff]
  conv_lhs => rw [hrw]
  exact isPrefixOf_histString_iff n (histOf n x) z

/-- Reading a finite history off `frestrictLe n z` recovers the length-`(n+1)` prefix
of `z` (the bridge between `histString`/`Hist n` and the `prefixList` convention used
for cylinders and dominance elsewhere in the codebase). -/
lemma histString_frestrictLe (n : ℕ) (z : ℕ → Bool) :
    histString n (frestrictLe n z) = prefixList z (n + 1) := by
  induction n with
  | zero => simp [histString, frestrictLe_apply, prefixList]
  | succ n ih =>
    have hrestrict :
        frestrictLe₂ (π := CState) (Nat.le_succ n) (frestrictLe (n + 1) z) = frestrictLe n z := by
      funext i
      rw [frestrictLe₂_apply, frestrictLe_apply, frestrictLe_apply]
    show (frestrictLe (n + 1) z ⟨n + 1, mem_Iic.2 le_rfl⟩) ::
        histString n (frestrictLe₂ (π := CState) (Nat.le_succ n) (frestrictLe (n + 1) z)) =
        prefixList z (n + 2)
    rw [hrestrict, ih, frestrictLe_apply]
    rfl

/-- Every path in the length-`n` cylinder of `x` has `x` as its length-`n` prefix. -/
lemma prefixList_eq_of_mem_pathCyl (n : ℕ) (x : List Bool) (hx : x.length = n)
    (z : ℕ → Bool) (hz : z ∈ pathCyl x) : prefixList z n = x := by
  match n, hx with
  | 0, hx =>
    have hx0 : x = [] := List.length_eq_zero_iff.1 hx
    simp [hx0, prefixList]
  | (n + 1), hx =>
    rw [pathCyl_eq_frestrictLe_preimage hx] at hz
    have hz' : frestrictLe n z = histOf n x := hz
    rw [← histString_frestrictLe, hz', histString_histOf n x hx]

/-! ## The Markov kernel and root distribution -/

/-- The one-step kernel: given the history `h` (read off as the string `s := histString n h`),
the next bit is `b` with probability `μ (b :: s) / succMass μ s` — Solomonoff normalization,
i.e. conditioning on immortality (`Normalization.lean`).  On the junk branch
`succMass μ s = 0` (never taken when `μ` is everywhere positive) we fall back to a fair
coin, so that the kernel is unconditionally Markov. -/
def stepKernel (μ : Semimeasure) (n : ℕ) : Kernel (Hist n) (CState (n + 1)) where
  toFun h :=
    if Semimeasure.succMass μ (histString n h) ≠ 0 then
      (μ (false :: histString n h) / Semimeasure.succMass μ (histString n h)) •
          Measure.dirac false +
        (μ (true :: histString n h) / Semimeasure.succMass μ (histString n h)) •
          Measure.dirac true
    else (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  measurable' := measurable_of_countable _

lemma stepKernel_apply (μ : Semimeasure) (n : ℕ) (h : Hist n) :
    stepKernel μ n h =
      if Semimeasure.succMass μ (histString n h) ≠ 0 then
        (μ (false :: histString n h) / Semimeasure.succMass μ (histString n h)) •
            Measure.dirac false +
          (μ (true :: histString n h) / Semimeasure.succMass μ (histString n h)) •
            Measure.dirac true
      else (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true := rfl

instance stepKernel_isMarkovKernel (μ : Semimeasure) (n : ℕ) :
    IsMarkovKernel (stepKernel μ n) := by
  refine ⟨fun h => ⟨?_⟩⟩
  rw [stepKernel_apply]
  split_ifs with hcase
  · simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [ENNReal.div_add_div_same]
    show Semimeasure.succMass μ (histString n h) / Semimeasure.succMass μ (histString n h) = 1
    exact ENNReal.div_self hcase (μ.succMass_ne_top _)
  · simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two

/-- The root distribution: the law of the first bit, `μ [false] • δ_false + μ [true] • δ_true`. -/
def rootDist (μ : Semimeasure) : Measure Bool :=
  μ [false] • Measure.dirac false + μ [true] • Measure.dirac true

lemma rootDist_isProbabilityMeasure (μ : Semimeasure) (hm : Semimeasure.IsMeasure μ)
    (hr : μ [] = 1) : IsProbabilityMeasure (rootDist μ) := by
  constructor
  rw [rootDist, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have := hm []
  rwa [hr] at this

/-- **The Cantor measure**: the probability measure on `ℕ → Bool` obtained by starting
from `rootDist μ` and iterating `stepKernel μ` via the Ionescu–Tulcea theorem. -/
def cantorMeasure (μ : Semimeasure) : Measure (ℕ → Bool) :=
  Kernel.trajMeasure (rootDist μ) (stepKernel μ)

lemma cantorMeasure_isProbabilityMeasure (μ : Semimeasure) (hm : Semimeasure.IsMeasure μ)
    (hr : μ [] = 1) : IsProbabilityMeasure (cantorMeasure μ) := by
  haveI := rootDist_isProbabilityMeasure μ hm hr
  unfold cantorMeasure
  infer_instance

/-! ## Finite-dimensional laws and the recursive step

The core computational engine: `finDist μ n` is the finite-dimensional law of
`cantorMeasure μ` restricted to `Hist n`, and it satisfies a one-step recursion via
`stepKernel` (`finDist_succ_singleton`) that mirrors Solomonoff normalization
peeling off one bit at a time. -/

/-- Extend a finite history to a full (junk-padded) infinite path, agreeing with `h`
on `Iic a`. -/
def histExtend (a : ℕ) (h : Hist a) : ℕ → Bool := fun i =>
  if hi : i ≤ a then h ⟨i, mem_Iic.2 hi⟩ else false

lemma frestrictLe_histExtend (a : ℕ) (h : Hist a) : frestrictLe a (histExtend a h) = h := by
  funext i
  have hi : (i : ℕ) ≤ a := mem_Iic.1 i.2
  rw [frestrictLe_apply, histExtend, dif_pos hi]

/-- The key singleton-evaluation formula for `partialTraj` at a one-step extension:
the mass at `p'` given history `h` is nonzero only when `p'` restricts to `h`, in
which case it is exactly the one-step kernel's mass at the new bit. -/
lemma partialTraj_succ_singleton (κ : (n : ℕ) → Kernel (Hist n) (CState (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a : ℕ) (h : Hist a) (p' : Hist (a + 1)) :
    Kernel.partialTraj κ a (a + 1) h {p'} =
      if frestrictLe₂ (π := CState) (Nat.le_succ a) p' = h then
        κ a h {p' ⟨a + 1, mem_Iic.2 le_rfl⟩}
      else 0 := by
  classical
  set x₀ : ℕ → Bool := histExtend a h with hx₀def
  have hx₀ : frestrictLe a x₀ = h := frestrictLe_histExtend a h
  set S : Set (ℕ → Bool) := (frestrictLe (a + 1)) ⁻¹' ({p'} : Set (Hist (a + 1))) with hSdef
  set f : (ℕ → Bool) → ℝ≥0∞ := S.indicator 1 with hfdef
  have hmS : MeasurableSet S := measurable_frestrictLe (a + 1) (measurableSet_singleton p')
  have hmf : Measurable f := measurable_const.indicator hmS
  have h1 : Kernel.lmarginalPartialTraj κ a (a + 1) f x₀ =
      Kernel.partialTraj κ a (a + 1) h {p'} := by
    rw [Kernel.lmarginalPartialTraj, hx₀]
    rw [← MeasureTheory.lintegral_indicator_one (measurableSet_singleton p')]
    refine lintegral_congr fun z => ?_
    show f (updateFinset x₀ _ z) = ({p'} : Set (Hist (a + 1))).indicator 1 z
    simp only [hfdef, hSdef, Set.indicator_apply, Set.mem_preimage,
      Set.mem_singleton_iff, frestrictLe_updateFinset, Pi.one_apply]
  have h2 : Kernel.lmarginalPartialTraj κ a (a + 1) f x₀ =
      ∫⁻ x : CState (a + 1), f (update x₀ (a + 1) x) ∂ κ a (frestrictLe a x₀) :=
    Kernel.lmarginalPartialTraj_succ a hmf x₀
  rw [← h1, h2, hx₀]
  by_cases hcond : frestrictLe₂ (π := CState) (Nat.le_succ a) p' = h
  · rw [if_pos hcond]
    have hval : ∀ x : Bool, f (update x₀ (a + 1) x) =
        ({p' ⟨a + 1, mem_Iic.2 le_rfl⟩} : Set Bool).indicator 1 x := by
      intro x
      rw [hfdef, hSdef]
      by_cases hxp : x = p' ⟨a + 1, mem_Iic.2 le_rfl⟩
      · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hxp)]
        rw [Set.indicator_of_mem]
        · rfl
        · show frestrictLe (a + 1) (update x₀ (a + 1) x) = p'
          funext i
          have hi : (i : ℕ) ≤ a + 1 := mem_Iic.1 i.2
          rw [frestrictLe_apply]
          by_cases hia : (i : ℕ) = a + 1
          · have hival : i = (⟨a + 1, mem_Iic.2 le_rfl⟩ : Iic (a + 1)) := Subtype.ext hia
            rw [hival, update_self, hxp]
          · have hia' : (i : ℕ) ≤ a := by omega
            have hine : i ≠ (a + 1 : ℕ) := fun hc => hia hc
            rw [update_of_ne hine]
            have hx0i := congrFun hx₀ ⟨(i : ℕ), mem_Iic.2 hia'⟩
            rw [frestrictLe_apply] at hx0i
            rw [hx0i]
            have hcondi := congrFun hcond ⟨(i : ℕ), mem_Iic.2 hia'⟩
            rw [frestrictLe₂_apply] at hcondi
            rw [← hcondi]
      · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxp)]
        rw [Set.indicator_of_notMem]
        show ¬ frestrictLe (a + 1) (update x₀ (a + 1) x) = p'
        intro hcontra
        apply hxp
        have hc := congrFun hcontra ⟨a + 1, mem_Iic.2 le_rfl⟩
        rw [frestrictLe_apply, update_self] at hc
        exact hc
    simp_rw [hval]
    rw [MeasureTheory.lintegral_indicator_one (measurableSet_singleton _)]
  · rw [if_neg hcond]
    have hval : ∀ x : Bool, f (update x₀ (a + 1) x) = 0 := by
      intro x
      rw [hfdef, hSdef]
      rw [Set.indicator_of_notMem]
      show ¬ frestrictLe (a + 1) (update x₀ (a + 1) x) = p'
      intro hcontra
      apply hcond
      funext i
      have hi : (i : ℕ) ≤ a := mem_Iic.1 i.2
      have hc := congrFun hcontra ⟨(i : ℕ), mem_Iic.2 (le_trans hi (Nat.le_succ a))⟩
      rw [frestrictLe_apply] at hc
      rw [frestrictLe₂_apply]
      have hia' : (i : ℕ) ≠ (a + 1 : ℕ) := by omega
      rw [update_of_ne hia'] at hc
      rw [hx₀def, histExtend] at hc
      simp only [hi, dite_true] at hc
      exact hc.symm
    simp_rw [hval]
    simp

/-- The finite-dimensional law: the distribution, under `cantorMeasure μ`, of the
trajectory restricted to `Iic n`. -/
def finDist (μ : Semimeasure) (n : ℕ) : Measure (Hist n) :=
  Kernel.partialTraj (stepKernel μ) 0 n ∘ₘ
    (rootDist μ).map (MeasurableEquiv.piUnique (fun i : Iic (0 : ℕ) => CState i)).symm

lemma cantorMeasure_map_frestrictLe (μ : Semimeasure) (m : ℕ) :
    (cantorMeasure μ).map (frestrictLe m) = finDist μ m := by
  unfold cantorMeasure finDist
  rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe m),
    Kernel.traj_map_frestrictLe]

lemma finDist_succ (μ : Semimeasure) (n : ℕ) :
    finDist μ (n + 1) = Kernel.partialTraj (stepKernel μ) n (n + 1) ∘ₘ finDist μ n := by
  unfold finDist
  rw [← Kernel.partialTraj_comp_partialTraj' (n + 1) (Nat.zero_le n), Measure.comp_assoc]

lemma lintegral_ite_eq_apply {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [DecidableEq α] (ν : Measure α) (h₀ : α) (g : α → ℝ≥0∞) :
    ∫⁻ h, (if h₀ = h then g h else 0) ∂ν = g h₀ * ν {h₀} := by
  classical
  have heq :
      (fun h => if h₀ = h then g h else 0) = fun h => g h₀ * ({h₀} : Set α).indicator 1 h := by
    funext h
    by_cases hh : h₀ = h
    · rw [if_pos hh, ← hh]
      simp
    · rw [if_neg hh]
      rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hh))]
      simp
  have hind : Measurable (({h₀} : Set α).indicator (1 : α → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_singleton h₀)
  rw [heq, lintegral_const_mul (g h₀) hind,
    MeasureTheory.lintegral_indicator_one (measurableSet_singleton h₀)]

/-- **The one-step recursion for the finite-dimensional laws**: the mass at a
level-`(n+1)` history factors as the mass at its restriction times the one-step
kernel's mass at the new bit. -/
lemma finDist_succ_singleton (μ : Semimeasure) (n : ℕ) (p' : Hist (n + 1)) :
    finDist μ (n + 1) {p'} =
      stepKernel μ n (frestrictLe₂ (π := CState) (Nat.le_succ n) p')
          {p' ⟨n + 1, mem_Iic.2 le_rfl⟩} *
        finDist μ n {frestrictLe₂ (π := CState) (Nat.le_succ n) p'} := by
  rw [finDist_succ, Measure.bind_apply (measurableSet_singleton p') (Kernel.aemeasurable _)]
  simp_rw [partialTraj_succ_singleton (stepKernel μ)]
  exact lintegral_ite_eq_apply (finDist μ n) _ (fun h => stepKernel μ n h {p' ⟨n + 1, mem_Iic.2 le_rfl⟩})

/-- The root-level finite-dimensional law is `rootDist μ` (transported through the
trivial `Hist 0 ≃ Bool` equivalence). -/
lemma rootDist_apply_singleton (μ : Semimeasure) (b : Bool) : rootDist μ {b} = μ [b] := by
  rw [rootDist, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply, Measure.dirac_apply]
  cases b <;> simp

lemma finDist_zero_singleton (μ : Semimeasure) (h : Hist 0) :
    finDist μ 0 {h} = μ [h ⟨0, mem_Iic.2 le_rfl⟩] := by
  unfold finDist
  rw [Kernel.partialTraj_self, Measure.id_comp]
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton h)]
  have hpre : (MeasurableEquiv.piUnique (fun i : Iic (0 : ℕ) => CState i)).symm ⁻¹'
      ({h} : Set (Hist 0)) =
      {(MeasurableEquiv.piUnique (fun i : Iic (0 : ℕ) => CState i)) h} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hz
      rw [← hz, MeasurableEquiv.apply_symm_apply]
    · intro hz
      rw [hz, MeasurableEquiv.symm_apply_apply]
  rw [hpre]
  have hpu : (MeasurableEquiv.piUnique (fun i : Iic (0 : ℕ) => CState i)) h
      = h ⟨0, mem_Iic.2 le_rfl⟩ := rfl
  rw [hpu]
  exact rootDist_apply_singleton μ _

/-! ## The main theorem -/

/-- **Bayes' rule for the one-step kernel**: multiplying the normalized transition
mass by the surviving mass recovers the raw semimeasure mass, for a genuine measure
`μ`.  The zero-mass case is handled by superadditivity: if `μ y = 0` then `μ (b :: y)
= 0` too, so both sides vanish regardless of which branch of `stepKernel` fires. -/
lemma stepKernel_mul_finDist (μ : Semimeasure) (hm : Semimeasure.IsMeasure μ) (n : ℕ)
    (h : Hist n) (b : Bool) (y : List Bool) (hy : histString n h = y) :
    stepKernel μ n h {b} * μ y = μ (b :: y) := by
  rw [stepKernel_apply, hy]
  have hsm : Semimeasure.succMass μ y = μ y := hm y
  by_cases hcase : Semimeasure.succMass μ y ≠ 0
  · rw [if_pos hcase]
    have hne0 : μ y ≠ 0 := hsm ▸ hcase
    have hnetop : μ y ≠ ∞ := μ.ne_top y
    have hdirac : ∀ p q : ℝ≥0∞,
        (p • Measure.dirac false + q • Measure.dirac true) {b} = if b then q else p := by
      intro p q
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton b),
        Measure.dirac_apply' _ (measurableSet_singleton b)]
      cases b <;> simp
    rw [hdirac]
    cases b with
    | false => rw [if_neg (by decide), hsm, ENNReal.div_mul_cancel hne0 hnetop]
    | true => rw [if_pos (by decide), hsm, ENNReal.div_mul_cancel hne0 hnetop]
  · rw [if_neg hcase]
    push Not at hcase
    have hy0 : μ y = 0 := hsm ▸ hcase
    have hby0 : μ (b :: y) = 0 := by
      have hle : μ (b :: y) ≤ Semimeasure.succMass μ y := μ.apply_le_succMass b y
      rw [hcase] at hle
      exact le_zero_iff.1 hle
    rw [hy0, hby0, mul_zero]

/-- **The defining property of the Cantor measure**: for a semimeasure `μ` which is
an exact measure with unit root mass, the mass `cantorMeasure μ` assigns to the
cylinder of `x` is exactly `μ x`. -/
theorem cantorMeasure_pathCyl (μ : Semimeasure) (hm : Semimeasure.IsMeasure μ)
    (hr : μ [] = 1) (x : List Bool) : cantorMeasure μ (pathCyl x) = μ x := by
  haveI := cantorMeasure_isProbabilityMeasure μ hm hr
  induction x with
  | nil => simp [hr]
  | cons b y ih =>
    set m := y.length with hm_def
    have hxlen : (b :: y).length = m + 1 := by simp [hm_def]
    have hstep : cantorMeasure μ (pathCyl (b :: y)) = finDist μ m {histOf m (b :: y)} := by
      rw [pathCyl_eq_frestrictLe_preimage hxlen,
        ← Measure.map_apply (measurable_frestrictLe m) (measurableSet_singleton _),
        cantorMeasure_map_frestrictLe]
    rw [hstep]
    match m, hm_def with
    | 0, hm_def =>
      have hy0 : y = [] := List.length_eq_zero_iff.1 hm_def.symm
      subst hy0
      rw [finDist_zero_singleton]
      rfl
    | (k + 1), hm_def =>
      have hy : y.length = k + 1 := hm_def.symm
      rw [finDist_succ_singleton, histOf_succ_top, histOf_succ_restrict]
      have hcyl : cantorMeasure μ (pathCyl y) = finDist μ k {histOf k y} := by
        rw [pathCyl_eq_frestrictLe_preimage hy,
          ← Measure.map_apply (measurable_frestrictLe k) (measurableSet_singleton _),
          cantorMeasure_map_frestrictLe]
      rw [← hcyl, ih]
      exact stepKernel_mul_finDist μ hm k (histOf k y) b y (histString_histOf k y hy)

/-! ## Uniqueness

Any two probability measures agreeing on all cylinders `pathCyl x` coincide.  The
proof routes through mathlib's `IsProjectiveLimit.unique`: both measures are the
projective limit of the *same* family of finite-dimensional marginals, because
agreement on cylinders forces their `Iic n`-marginals to agree on every singleton
of the (countable) finite history space, hence everywhere (`Measure.ext_of_singleton`). -/

/-- **Uniqueness of the Cantor measure construction**: two probability measures on
`ℕ → Bool` that agree on every cylinder `pathCyl x` are equal. -/
theorem cantorMeasure_unique (P Q : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : ∀ x : List Bool, P (pathCyl x) = Q (pathCyl x)) :
    P = Q := by
  have hmap : ∀ n : ℕ, P.map (frestrictLe n) = Q.map (frestrictLe n) := by
    intro n
    apply Measure.ext_of_singleton
    intro hh
    have hset : (frestrictLe n) ⁻¹' ({hh} : Set (Hist n)) = pathCyl (histString n hh) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, pathCyl, Set.mem_setOf_eq]
      exact (isPrefixOf_histString_iff n hh z).symm
    rw [Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton hh),
      Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton hh), hset,
      h (histString n hh)]
  let Fam : (I : Finset ℕ) → Measure (Π i : I, CState i) := fun I => P.map I.restrict
  have hproj : IsProjectiveMeasureFamily Fam := by
    intro I J hJI
    show P.map J.restrict = (P.map I.restrict).map (Finset.restrict₂ (π := CState) hJI)
    rw [Measure.map_map (by fun_prop) (by fun_prop), ← Finset.restrict₂_comp_restrict hJI]
  have hP : IsProjectiveLimit P Fam := fun _ => rfl
  have hQ : IsProjectiveLimit Q Fam := by
    rw [isProjectiveLimit_nat_iff hproj]
    intro n
    show Q.map (frestrictLe n) = P.map (Iic n).restrict
    rw [← hmap n]
    rfl
  haveI hFin : ∀ I : Finset ℕ, IsProbabilityMeasure (Fam I) :=
    fun _ => Measure.isProbabilityMeasure_map (by fun_prop)
  exact hP.unique hQ

/-! ## Layer M2 (scaffold): the Solomonoff-ratio process

The dominance ratio `ratio ρ μ n = ρ (prefixList z n) / μ (prefixList z n)` is a
supermartingale for the natural filtration when `μ` is an everywhere-positive
measure: dominance (`ρ (b :: x) ≤` compatible with) superadditivity of `ρ` gives a
one-step decrease in conditional expectation.  This section proves the *adaptedness*
and *integrability* of the process and the *one-step set-integral inequality on
cylinder atoms* (`ratio_setIntegral_le`), which is the exact hypothesis pattern of
mathlib's `MeasureTheory.supermartingale_of_setIntegral_succ_le` — the ready-made
characterization lemma for `ℕ`-indexed supermartingales from one-step set-integral
inequalities.  Bundling this atom-level statement into the mathlib lemma's hypothesis
(`∀ s, MeasurableSet[𝒢 i] s → ...`, i.e. *every* measurable set, not just atoms) needs
one further finite-additivity step — summing the atom inequality over the finite
partition of `Hist n` underlying an arbitrary `MeasurableSet[Filtration.piLE n] s` —
which is not carried out here; see the docstring of `ratio_setIntegral_le` for the
precise gap. -/

/-- The (real-valued) Solomonoff dominance ratio at time `n`: the odds `ρ` assigns to
the observed length-`n` history relative to `μ`. -/
noncomputable def ratio (ρ μ : Semimeasure) (n : ℕ) (z : ℕ → Bool) : ℝ :=
  (ρ (prefixList z n)).toReal / (μ (prefixList z n)).toReal

/-- `ratio ρ μ n` is adapted to the natural filtration `Filtration.piLE`: it factors
through the length-`n` history, hence is measurable with respect to the information
available at time `n` (in fact already at time `n - 1`). -/
lemma ratio_stronglyMeasurable (ρ μ : Semimeasure) (n : ℕ) :
    StronglyMeasurable[Filtration.piLE (X := CState) n] (ratio ρ μ n) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  cases n with
  | zero =>
    have hconst : ratio ρ μ 0 =
        (fun _ : Hist 0 => (ρ []).toReal / (μ []).toReal) ∘ frestrictLe 0 := by
      funext z; simp [ratio, prefixList]
    rw [hconst]
    exact ((measurable_of_countable _).comp (comap_measurable (frestrictLe 0))).stronglyMeasurable
  | succ k =>
    have hfact : ratio ρ μ (k + 1) =
        (fun h : Hist (k + 1) =>
            (ρ (histString k (frestrictLe₂ (π := CState) (Nat.le_succ k) h))).toReal /
              (μ (histString k (frestrictLe₂ (π := CState) (Nat.le_succ k) h))).toReal) ∘
          frestrictLe (k + 1) := by
      funext z
      simp only [ratio, Function.comp_apply]
      have hrestrict :
          frestrictLe₂ (π := CState) (Nat.le_succ k) (frestrictLe (k + 1) z) = frestrictLe k z := by
        funext i
        rw [frestrictLe₂_apply, frestrictLe_apply, frestrictLe_apply]
      rw [hrestrict, histString_frestrictLe]
    rw [hfact]
    exact ((measurable_of_countable _).comp
      (comap_measurable (frestrictLe (k + 1)))).stronglyMeasurable

/-- `StronglyAdapted` bundling of `ratio_stronglyMeasurable`. -/
lemma ratio_stronglyAdapted (ρ μ : Semimeasure) :
    StronglyAdapted (Filtration.piLE (X := CState)) (ratio ρ μ) :=
  ratio_stronglyMeasurable ρ μ

/-- `ratio ρ μ n` takes only finitely many values (one per length-`n` string), so it
is integrable against any probability measure. -/
lemma ratio_integrable (ρ μ : Semimeasure) (hm : Semimeasure.IsMeasure μ) (hr : μ [] = 1)
    (n : ℕ) : Integrable (ratio ρ μ n) (cantorMeasure μ) := by
  haveI := cantorMeasure_isProbabilityMeasure μ hm hr
  cases n with
  | zero =>
    have hconst : ratio ρ μ 0 = fun _ => (ρ []).toReal / (μ []).toReal := by
      funext z; simp [ratio, prefixList]
    rw [hconst]
    exact integrable_const _
  | succ k =>
    have hfact : ratio ρ μ (k + 1) =
        (fun h : Hist k => (ρ (histString k h)).toReal / (μ (histString k h)).toReal) ∘
          frestrictLe k := by
      funext z
      simp only [ratio, Function.comp_apply, ← histString_frestrictLe]
    rw [hfact]
    haveI : IsProbabilityMeasure ((cantorMeasure μ).map (frestrictLe k)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    exact Integrable.comp_measurable Integrable.of_finite (measurable_frestrictLe k)

/-- `ratio ρ μ n` is constant, equal to `ρ x / μ x`, on the atom `pathCyl x` of a
length-`n` string `x`; hence its set-integral over that atom collapses to `(ρ x).toReal`
whenever `μ x ≠ 0`. -/
lemma setIntegral_ratio_atom (ρ μ : Semimeasure) (hm : Semimeasure.IsMeasure μ)
    (hr : μ [] = 1) (n : ℕ) (x : List Bool) (hx : x.length = n) (hxpos : μ x ≠ 0) :
    ∫ ω in pathCyl x, ratio ρ μ n ω ∂(cantorMeasure μ) = (ρ x).toReal := by
  haveI := cantorMeasure_isProbabilityMeasure μ hm hr
  have heq : Set.EqOn (ratio ρ μ n) (fun _ => (ρ x).toReal / (μ x).toReal) (pathCyl x) := by
    intro z hz
    show ratio ρ μ n z = (ρ x).toReal / (μ x).toReal
    rw [ratio, prefixList_eq_of_mem_pathCyl n x hx z hz]
  rw [setIntegral_congr_fun (measurableSet_pathCyl x) heq, setIntegral_const,
    measureReal_def, cantorMeasure_pathCyl μ hm hr, smul_eq_mul, mul_comm,
    div_mul_cancel₀]
  exact (ENNReal.toReal_ne_zero).2 ⟨hxpos, μ.ne_top x⟩

/-- **The one-step set-integral inequality on cylinder atoms** for the dominance
ratio: this is exactly the hypothesis pattern of mathlib's
`MeasureTheory.supermartingale_of_setIntegral_succ_le`, but only checked on the atoms
`pathCyl x` of the generating π-system rather than on *every* `MeasurableSet[piLE n]`
set.  Extending it to arbitrary measurable sets — and hence to a bundled
`MeasureTheory.Supermartingale (ratio ρ μ) Filtration.piLE (cantorMeasure μ)` via that
characterization lemma — needs one further finite-additivity step: an arbitrary
`s` with `MeasurableSet[Filtration.piLE n] s` corresponds (via
`Filtration.piLE_eq_comap_frestrictLe`) to `(frestrictLe n) ⁻¹' S` for some
`S : Set (Hist n)`, and since `Hist n` is *finite*, `S` is a finite union of
singletons `{h}` with `(frestrictLe n) ⁻¹' {h} = pathCyl (histString n h)`; summing
the atom inequality below over that finite partition (via `setIntegral_union`/
`Finset.sum` additivity) gives the general case.  This last step is the concrete,
bounded gap left for a follow-up. -/
theorem ratio_setIntegral_le (ρ μ : Semimeasure) (hm : Semimeasure.IsMeasure μ)
    (hr : μ [] = 1) (hpos : ∀ x, μ x ≠ 0) (n : ℕ) (x : List Bool) (hx : x.length = n) :
    ∫ ω in pathCyl x, ratio ρ μ (n + 1) ω ∂(cantorMeasure μ) ≤
      ∫ ω in pathCyl x, ratio ρ μ n ω ∂(cantorMeasure μ) := by
  haveI := cantorMeasure_isProbabilityMeasure μ hm hr
  rw [setIntegral_ratio_atom ρ μ hm hr n x hx (hpos x)]
  have hfalse := setIntegral_ratio_atom ρ μ hm hr (n + 1) (false :: x)
    (by simp [hx]) (hpos (false :: x))
  have htrue := setIntegral_ratio_atom ρ μ hm hr (n + 1) (true :: x)
    (by simp [hx]) (hpos (true :: x))
  rw [pathCyl_union x,
    setIntegral_union (pathCyl_disjoint x) (measurableSet_pathCyl (true :: x))
      (ratio_integrable ρ μ hm hr (n + 1)).integrableOn
      (ratio_integrable ρ μ hm hr (n + 1)).integrableOn,
    hfalse, htrue]
  have hsum : ρ (false :: x) + ρ (true :: x) ≤ ρ x := ρ.superadditive x
  calc (ρ (false :: x)).toReal + (ρ (true :: x)).toReal
      = (ρ (false :: x) + ρ (true :: x)).toReal := (ENNReal.toReal_add (ρ.ne_top _) (ρ.ne_top _)).symm
    _ ≤ (ρ x).toReal := ENNReal.toReal_mono (ρ.ne_top x) hsum

/-! ## Layer M3: the bundled supermartingale and its a.s. convergence

**The index shift.** `Filtration.piLE n` carries the information of coordinates
`Iic n = {0, …, n}`, i.e. `n + 1` observed bits.  `ratio ρ μ n`, on the other hand,
depends on `prefixList z n`, i.e. exactly `n` observed bits (coordinates `Iio n`).
So the process that is *tightly* adapted to `piLE n` is not `ratio ρ μ n` itself but
`ratio ρ μ (n + 1)` (`ratio_succ_stronglyMeasurable`).  Concretely, the literal
statement `Supermartingale (ratio ρ μ) Filtration.piLE (cantorMeasure μ)` is **false**:
it would force the pointwise (not merely averaged) inequality `ratio ρ μ (n+1) z ≤
ratio ρ μ n z` for every single cylinder atom `pathCyl (b :: y)` — e.g. with `ρ y = μ y
= 1`, `μ (false :: y) = μ (true :: y) = 1/2` (a fair coin) and `ρ (false :: y) = 0.9`,
`ρ (true :: y) = 0.05` (superadditive: `0.9 + 0.05 ≤ 1`), the ratio at `false :: y` is
`0.9 / 0.5 = 1.8 > 1 = ` the ratio at `y`.  The supermartingale property is an
*averaging* statement (`ratio_setIntegral_le`, which sums over *both* children of `y`)
and only becomes a pointwise-adapted statement once the process is shifted by one
step relative to `piLE`.  We therefore bundle `fun n ↦ ratio ρ μ (n + 1)`. -/

/-- `(frestrictLe n) ⁻¹' {h}` is exactly the cylinder of the history string of `h`
(the singleton-preimage form of `pathCyl_eq_frestrictLe_preimage`, stated directly
from `isPrefixOf_histString_iff` without needing a length hypothesis on the string). -/
lemma pathCyl_histString_eq_preimage (n : ℕ) (h : Hist n) :
    pathCyl (histString n h) = (frestrictLe n) ⁻¹' ({h} : Set (Hist n)) := by
  ext z
  simpa [pathCyl] using isPrefixOf_histString_iff n h z

/-- **Tight adaptedness**: `ratio ρ μ (n + 1)` — which uses exactly the `Iic n`
coordinates — is measurable with respect to `piLE n` (sharper than
`ratio_stronglyMeasurable ρ μ (n + 1) : StronglyMeasurable[piLE (n+1)] _`, which only
records adaptedness one filtration-step later). -/
lemma ratio_succ_stronglyMeasurable (ρ μ : Semimeasure) (n : ℕ) :
    StronglyMeasurable[Filtration.piLE (X := CState) n] (ratio ρ μ (n + 1)) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  have hfact : ratio ρ μ (n + 1) =
      (fun h : Hist n => (ρ (histString n h)).toReal / (μ (histString n h)).toReal) ∘
        frestrictLe n := by
    funext z
    simp only [ratio, Function.comp_apply, ← histString_frestrictLe]
  rw [hfact]
  exact ((measurable_of_countable _).comp (comap_measurable (frestrictLe n))).stronglyMeasurable

/-- **The one-step set-integral inequality, on *every* `MeasurableSet[piLE i]` set**
(not just cylinder atoms): an arbitrary such `s` is `(frestrictLe i) ⁻¹' S` for some
`S : Set (Hist i)` (`MeasurableSpace.measurableSet_comap`), and since `Hist i` is
finite, `S` is a finite union of singletons, each pulling back to a cylinder atom
(`pathCyl_histString_eq_preimage`); summing `ratio_setIntegral_le` over that finite
disjoint partition (`MeasureTheory.integral_biUnion_finset`) closes the gap flagged
in `ratio_setIntegral_le`. -/
lemma ratio_succ_setIntegral_le (ρ μ : Semimeasure) (hm : Semimeasure.IsMeasure μ)
    (hr : μ [] = 1) (hpos : ∀ x, μ x ≠ 0) (i : ℕ) (s : Set (ℕ → Bool))
    (hs : MeasurableSet[Filtration.piLE (X := CState) i] s) :
    ∫ ω in s, ratio ρ μ (i + 2) ω ∂(cantorMeasure μ) ≤
      ∫ ω in s, ratio ρ μ (i + 1) ω ∂(cantorMeasure μ) := by
  classical
  haveI := cantorMeasure_isProbabilityMeasure μ hm hr
  rw [Filtration.piLE_eq_comap_frestrictLe, MeasurableSpace.measurableSet_comap] at hs
  obtain ⟨S, -, hS⟩ := hs
  set T : Finset (Hist i) := S.toFinite.toFinset with hTdef
  have hST : (↑T : Set (Hist i)) = S := S.toFinite.coe_toFinset
  have hseq : s = ⋃ h ∈ T, pathCyl (histString i h) := by
    rw [← hS]
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hz
      refine ⟨frestrictLe i z, ?_, ?_⟩
      · rw [← hST] at hz; exact Finset.mem_coe.mp hz
      · rw [pathCyl_histString_eq_preimage]
        exact rfl
    · rintro ⟨h, hhT, hz⟩
      rw [pathCyl_histString_eq_preimage] at hz
      have hzh : frestrictLe i z = h := hz
      rw [hzh, ← hST]
      exact Finset.mem_coe.mpr hhT
  have hdisj : Set.Pairwise (↑T : Set (Hist i)) (Disjoint on fun h => pathCyl (histString i h)) := by
    intro h1 _ h2 _ hne
    simp only [Function.onFun]
    rw [pathCyl_histString_eq_preimage, pathCyl_histString_eq_preimage, Set.disjoint_left]
    intro z hz1 hz2
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz1 hz2
    exact hne (hz1.symm.trans hz2)
  rw [hseq,
    integral_biUnion_finset T (fun h _ => measurableSet_pathCyl _) hdisj
      (fun h _ => (ratio_integrable ρ μ hm hr (i + 2)).integrableOn),
    integral_biUnion_finset T (fun h _ => measurableSet_pathCyl _) hdisj
      (fun h _ => (ratio_integrable ρ μ hm hr (i + 1)).integrableOn)]
  refine Finset.sum_le_sum fun h _ => ?_
  exact ratio_setIntegral_le ρ μ hm hr hpos (i + 1) (histString i h) (histString_length i h)

/-- **The bundled supermartingale**: with the index shift explained above, the
one-step-ahead dominance ratio is a supermartingale for `Filtration.piLE` under
`cantorMeasure μ`, whenever `μ` is an everywhere-positive measure of unit root mass. -/
theorem ratio_supermartingale (ρ μ : Semimeasure) (hm : Semimeasure.IsMeasure μ)
    (hr : μ [] = 1) (hpos : ∀ x, μ x ≠ 0) :
    Supermartingale (fun n => ratio ρ μ (n + 1)) (Filtration.piLE (X := CState))
      (cantorMeasure μ) := by
  haveI := cantorMeasure_isProbabilityMeasure μ hm hr
  refine supermartingale_of_setIntegral_succ_le
    (fun n => ratio_succ_stronglyMeasurable ρ μ n)
    (fun n => ratio_integrable ρ μ hm hr (n + 1)) ?_
  intro i s hs
  exact ratio_succ_setIntegral_le ρ μ hm hr hpos i s hs

/-! ### L¹-boundedness and a.s. convergence -/

lemma ratio_nonneg (ρ μ : Semimeasure) (n : ℕ) (z : ℕ → Bool) : 0 ≤ ratio ρ μ n z :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- The supermartingale's expectation is non-increasing and bounded by `ρ []`, hence
by `1`: chain `ratio_supermartingale`'s expectation monotonicity down to the root. -/
lemma ratio_succ_integral_le_one (ρ μ : Semimeasure) (hm : Semimeasure.IsMeasure μ)
    (hr : μ [] = 1) (hpos : ∀ x, μ x ≠ 0) (n : ℕ) :
    ∫ ω, ratio ρ μ (n + 1) ω ∂(cantorMeasure μ) ≤ 1 := by
  haveI := cantorMeasure_isProbabilityMeasure μ hm hr
  have h1 : ∫ ω, ratio ρ μ (n + 1) ω ∂(cantorMeasure μ) ≤
      ∫ ω, ratio ρ μ 1 ω ∂(cantorMeasure μ) := by
    have hle := (ratio_supermartingale ρ μ hm hr hpos).setIntegral_le (Nat.zero_le n)
      MeasurableSet.univ
    simpa using hle
  have h2 : ∫ ω, ratio ρ μ 1 ω ∂(cantorMeasure μ) ≤ ∫ ω, ratio ρ μ 0 ω ∂(cantorMeasure μ) := by
    simpa using ratio_setIntegral_le ρ μ hm hr hpos 0 [] rfl
  have h3 : ∫ ω, ratio ρ μ 0 ω ∂(cantorMeasure μ) = (ρ []).toReal := by
    simpa using setIntegral_ratio_atom ρ μ hm hr 0 [] rfl (hpos [])
  calc ∫ ω, ratio ρ μ (n + 1) ω ∂(cantorMeasure μ)
      ≤ ∫ ω, ratio ρ μ 1 ω ∂(cantorMeasure μ) := h1
    _ ≤ ∫ ω, ratio ρ μ 0 ω ∂(cantorMeasure μ) := h2
    _ = (ρ []).toReal := h3
    _ ≤ 1 := by
        rw [show (1 : ℝ) = (1 : ℝ≥0∞).toReal from rfl]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (ρ.le_one [])

/-- Uniform `L¹` bound for the (negated, shifted) ratio process, as required by
mathlib's a.s. martingale convergence theorem. -/
lemma ratio_succ_eLpNorm_bdd (ρ μ : Semimeasure) (hm : Semimeasure.IsMeasure μ)
    (hr : μ [] = 1) (hpos : ∀ x, μ x ≠ 0) (n : ℕ) :
    eLpNorm (-(ratio ρ μ (n + 1))) 1 (cantorMeasure μ) ≤ (1 : ℝ≥0∞) := by
  haveI := cantorMeasure_isProbabilityMeasure μ hm hr
  rw [eLpNorm_neg, eLpNorm_one_eq_lintegral_enorm]
  have heq : ∀ z, ‖ratio ρ μ (n + 1) z‖ₑ = ENNReal.ofReal (ratio ρ μ (n + 1) z) := fun z =>
    Real.enorm_eq_ofReal (ratio_nonneg ρ μ (n + 1) z)
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal (ratio_integrable ρ μ hm hr (n + 1))
    (Filter.Eventually.of_forall (ratio_nonneg ρ μ (n + 1)))]
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (ratio_succ_integral_le_one ρ μ hm hr hpos n)

/-- **A.s. convergence of the dominance ratio** (qualitative Solomonoff, convergence
half): under `cantorMeasure μ`, `ratio ρ μ n z` converges as `n → ∞`, for
`cantorMeasure μ`-a.e. `z`.  Proved via mathlib's `Submartingale.exists_ae_tendsto_of_bdd`
applied to `-(fun n ↦ ratio ρ μ (n + 1))` (an `L¹`-bounded submartingale, via
`Supermartingale.neg`), then unwinding the negation and the index shift
(`tendsto_add_atTop_iff_nat`: convergence of `n ↦ a (n + 1)` is the same as
convergence of `a`). -/
theorem ratio_ae_tendsto (ρ μ : Semimeasure) (hm : Semimeasure.IsMeasure μ)
    (hr : μ [] = 1) (hpos : ∀ x, μ x ≠ 0) :
    ∀ᵐ z ∂(cantorMeasure μ), ∃ L : ℝ,
      Filter.Tendsto (fun n => ratio ρ μ n z) Filter.atTop (nhds L) := by
  haveI := cantorMeasure_isProbabilityMeasure μ hm hr
  have hsub : Submartingale (-(fun n => ratio ρ μ (n + 1)))
      (Filtration.piLE (X := CState)) (cantorMeasure μ) :=
    (ratio_supermartingale ρ μ hm hr hpos).neg
  have hbdd : ∀ n, eLpNorm ((-(fun m => ratio ρ μ (m + 1))) n) 1 (cantorMeasure μ) ≤
      (1 : ℝ≥0∞) := by
    intro n
    show eLpNorm (-(ratio ρ μ (n + 1))) 1 (cantorMeasure μ) ≤ (1 : ℝ≥0∞)
    exact ratio_succ_eLpNorm_bdd ρ μ hm hr hpos n
  filter_upwards [hsub.exists_ae_tendsto_of_bdd hbdd] with z hz
  obtain ⟨c, hc⟩ := hz
  refine ⟨-c, ?_⟩
  have hneg : Filter.Tendsto (fun n => ratio ρ μ (n + 1) z) Filter.atTop (nhds (-c)) := by
    have := hc.neg
    simpa using this
  exact (Filter.tendsto_add_atTop_iff_nat (f := fun m => ratio ρ μ m z) 1).mp hneg

/-! ### The qualitative Solomonoff corollary -/

/-- Dominance forces `c ≠ ∞`: otherwise `c * μ x = ∞` at any `x` with `μ x ≠ 0` (e.g.
`x = []`), forcing `ρ x = ∞`, contradicting `ρ.ne_top`. -/
lemma Dominates.const_ne_top {ρ μ : Semimeasure} (hpos : ∀ x, μ x ≠ 0) {c : ℝ≥0∞}
    (hcle : ∀ x, c * μ x ≤ ρ x) : c ≠ ∞ := by
  intro hctop
  have hle := hcle []
  rw [hctop, ENNReal.top_mul (hpos [])] at hle
  exact ρ.ne_top [] (top_le_iff.mp hle)

/-- **Qualitative Solomonoff completeness**: if `ρ` multiplicatively dominates `μ`,
the a.s.-convergent dominance ratio converges to a *strictly positive* limit — the
predictor `ρ` never asymptotically forgets the true environment `μ`.  The uniform
lower bound `ratio ρ μ n z ≥ c.toReal > 0` (for the dominance constant `c`) holds at
*every* `n` and *every* `z` (not just a.e.), since `hpos` keeps every denominator
`μ (prefixList z n)` positive and finite; passing to the a.e. limit preserves it. -/
theorem ratio_liminf_pos_of_dominates (ρ μ : Semimeasure) (hm : Semimeasure.IsMeasure μ)
    (hr : μ [] = 1) (hpos : ∀ x, μ x ≠ 0) (hdom : Dominates ρ μ) :
    ∀ᵐ z ∂(cantorMeasure μ), ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto (fun n => ratio ρ μ n z) Filter.atTop (nhds L) := by
  obtain ⟨c, hc0, hcle⟩ := hdom
  have hcnetop : c ≠ ∞ := Dominates.const_ne_top hpos hcle
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hcnetop
  have hratio_ge : ∀ n z, c.toReal ≤ ratio ρ μ n z := by
    intro n z
    set x := prefixList z n with hxdef
    have hxpos : μ x ≠ 0 := hpos x
    have hxnetop : μ x ≠ ∞ := μ.ne_top x
    have hxtoRealPos : 0 < (μ x).toReal := ENNReal.toReal_pos hxpos hxnetop
    have hmulle : (c * μ x).toReal ≤ (ρ x).toReal := ENNReal.toReal_mono (ρ.ne_top x) (hcle x)
    rw [ENNReal.toReal_mul] at hmulle
    show c.toReal ≤ (ρ x).toReal / (μ x).toReal
    rw [le_div_iff₀ hxtoRealPos]
    exact hmulle
  filter_upwards [ratio_ae_tendsto ρ μ hm hr hpos] with z hz
  obtain ⟨L, hL⟩ := hz
  refine ⟨L, ?_, hL⟩
  have hLge : c.toReal ≤ L := ge_of_tendsto' hL (fun n => hratio_ge n z)
  linarith

/-- **On-sequence prediction-ratio convergence** (Solomonoff's qualitative
convergence, on-sequence form).  For `μ`-almost every sequence `z`, the
one-step ratio `ratio (n+1) / ratio n` — which is exactly the realized
posterior ratio `(ρ(z_n | z_{<n})) / (μ(z_n | z_{<n}))` whenever the
`ρ`-conditional is defined — converges to `1`.  Immediate from
`ratio_liminf_pos_of_dominates`: a sequence converging to a strictly
positive limit has consecutive-term ratios converging to `1`. -/
theorem ratio_succ_div_tendsto_one (ρ μ : Semimeasure) (hm : Semimeasure.IsMeasure μ)
    (hr : μ [] = 1) (hpos : ∀ x, μ x ≠ 0) (hdom : Dominates ρ μ) :
    ∀ᵐ z ∂(cantorMeasure μ), Filter.Tendsto
      (fun n => ratio ρ μ (n + 1) z / ratio ρ μ n z) Filter.atTop (nhds 1) := by
  filter_upwards [ratio_liminf_pos_of_dominates ρ μ hm hr hpos hdom] with z hz
  obtain ⟨L, hLpos, htend⟩ := hz
  have hshift : Filter.Tendsto (fun n => ratio ρ μ (n + 1) z) Filter.atTop (nhds L) :=
    htend.comp (Filter.tendsto_add_atTop_nat 1)
  have hdiv := hshift.div htend (ne_of_gt hLpos)
  rw [div_self (ne_of_gt hLpos)] at hdiv
  exact hdiv

end
