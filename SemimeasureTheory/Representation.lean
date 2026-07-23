/-
# Theorem A: semimeasures are sub-probability measures on the completed sequence space

A semimeasure `ν` is, up to now, a *string function* `List Bool → ℝ≥0∞` subject to
`ν [] ≤ 1` and superadditivity.  This file exhibits the promised measure-theoretic
picture behind that data: `ν` IS (represents) an honest sub-probability measure on
the completed space `2* ∪ 2^ω` of finite-or-infinite binary sequences, realized here
as the measurable space `Traj := ℕ → Option Bool` of time-indexed processes that emit
a bit `some b` at each live step and `none` forever after halting.

The construction is an application of the Ionescu–Tulcea theorem
(`Mathlib.Probability.Kernel.IonescuTulcea`): `ν` determines an initial distribution
`rootDist ν` on the first symbol and a family of Markov transition kernels
`stepKernel ν n` (conditional continuation/halting probabilities given the string read
off so far), and `trajMeasure` assembles these into a probability measure `preRep ν` on
`Traj`.  A one-point correction at the "already dead" trajectory (`repMeasure`) repairs
the bookkeeping so that:

* `repMeasure ν (liveCyl x) = ν x` for every nonempty string `x` (cylinder mass IS the
  semimeasure value), and
* `repMeasure ν {point x} = defect ν x` (atoms at finite points ARE the halting
  defects), and
* `repMeasure ν Set.univ = ν []` (total mass IS the root value).

This is the representation theorem underlying the Zvonkin–Levin (1970, Def. 3.6)
picture of semimeasures as measures on the completed space; as far as we are aware
this is its first machine formalization.

Main definitions: `OptPrefix`, `liveCyl`, `H`, `histString`, `histOf`, `stepKernel`,
`rootDist`, `preRep`, `deadPoint`, `point`, `repMeasure`.

Main theorems: `preRep_liveCyl`, `repMeasure_liveCyl`, `preRep_point`,
`repMeasure_point`, `repMeasure_univ`.
-/

import SemimeasureTheory.Defs
import SemimeasureTheory.Normalization

open scoped ENNReal Classical
open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Preorder

namespace CompletedRep

/-! ## The ambient space of time-indexed processes -/

/-- The ambient measurable space: a process valued in `Option Bool`, `some b` meaning
"emitted bit `b` at this time" and `none` meaning "halted by this time". -/
abbrev Traj : Type := ℕ → Option Bool

/-- `Option Bool` gets the discrete (`⊤`) measurable space: mathlib has no default
instance for `Option` of a measurable space. -/
instance : MeasurableSpace (Option Bool) := ⊤

/-! ## Live cylinders

`OptPrefix ω x` mirrors `IsPrefixOf` from `CountableBarrier.lean`: it says `x` is the
length-`|x|` prefix read off the *live* trajectory `ω`, respecting the head-is-newest
convention (`b :: y` extends `y`, and the head bit of `b :: y` is the bit emitted at
time `y.length`). -/
def OptPrefix (ω : Traj) : List Bool → Prop
  | [] => True
  | b :: y => OptPrefix ω y ∧ ω y.length = some b

instance OptPrefix.instDecidable (ω : Traj) : ∀ x : List Bool, Decidable (OptPrefix ω x)
  | [] => isTrue trivial
  | b :: y =>
    haveI : Decidable (OptPrefix ω y) := OptPrefix.instDecidable ω y
    decidable_of_iff (OptPrefix ω y ∧ ω y.length = some b) (by simp [OptPrefix])

/-- The *live cylinder* of `x`: trajectories whose first `|x|` steps read off exactly
`x` (and, in particular, never halt before time `|x|`). -/
def liveCyl (x : List Bool) : Set Traj := {ω | OptPrefix ω x}

@[simp] lemma mem_liveCyl (x : List Bool) (ω : Traj) : ω ∈ liveCyl x ↔ OptPrefix ω x := Iff.rfl

@[simp] lemma liveCyl_nil : liveCyl [] = Set.univ := by
  ext ω; simp [liveCyl, OptPrefix]

lemma liveCyl_cons (b : Bool) (y : List Bool) :
    liveCyl (b :: y) = liveCyl y ∩ (fun ω : Traj => ω y.length) ⁻¹' {some b} := by
  ext ω; simp [liveCyl, OptPrefix]

/-- Live cylinders are measurable: everything is measurable since `Option Bool` (and
hence `Traj = ℕ → Option Bool` under the product `MeasurableSpace`) carries the
discrete `⊤`-generated structure. -/
theorem measurableSet_liveCyl (x : List Bool) : MeasurableSet (liveCyl x) := by
  induction x with
  | nil => simp
  | cons b y ih =>
    rw [liveCyl_cons]
    exact ih.inter (measurable_pi_apply y.length (MeasurableSpace.measurableSet_top))

/-! ## History spaces

`H n` is the space of "trajectories up to time `n`" used by the Ionescu–Tulcea
machinery.  `histString` reads off the corresponding string (assuming every
coordinate is live, i.e. `some`), with the head-is-newest convention: the head of
`histString h` is the bit at time `n`.  `histOf x hx` is the inverse: the all-live
history whose string is `x`. -/

/-- History up to time `n`: a coordinate for every time `≤ n`. -/
abbrev H (n : ℕ) : Type := Π _ : Finset.Iic n, Option Bool

/-- Read the live string off a history, newest bit (time `n`) at the head.
Coordinates that happen to be `none` default to `false`; this function is only ever
used on `histOf`-histories, where that default is never invoked. -/
def histString (n : ℕ) (h : H n) : List Bool :=
  List.ofFn fun j : Fin (n + 1) => (h ⟨n - (j : ℕ), Finset.mem_Iic.2 (Nat.sub_le n j)⟩).getD false

/-- Every coordinate of the history is live (`some`), i.e. the process has not yet
halted by time `n`. -/
def allSome (n : ℕ) (h : H n) : Prop := ∀ i, (h i).isSome

/-- The all-live history corresponding to a string `x` of length `n + 1`: the bit at
time `i` (for `i ≤ n`) is the bit of `x` at position `n - i` from the head. -/
def histOf {n : ℕ} (x : List Bool) (hx : x.length = n + 1) : H n :=
  fun i => some (x.get ⟨n - (i : ℕ), by
    have hi : (i : ℕ) ≤ n := Finset.mem_Iic.mp i.2
    omega⟩)

@[simp] lemma allSome_histOf {n : ℕ} (x : List Bool) (hx : x.length = n + 1) :
    allSome n (histOf x hx) := fun _ => rfl

/-- **Round-trip lemma**: reading the string off the history built from `x` recovers
`x`.  This pins down the head-is-newest convention on `H n`. -/
theorem histString_histOf {n : ℕ} (x : List Bool) (hx : x.length = n + 1) :
    histString n (histOf x hx) = x := by
  apply List.ext_getElem
  · simp [histString, hx]
  · intro j hj1 hj2
    have hjn : n - (n - j) = j := by omega
    simp only [histString, histOf, List.getElem_ofFn, hjn, Option.getD_some, List.get_eq_getElem]

-- Sanity check on the head-is-newest convention: a concrete two-bit example.
example : histString 1 (histOf [true, false] rfl) = [true, false] := by decide

/-! ## The transition kernel

Given the live string `s := histString n h` read off a history `h : H n` that is
all-live (`allSome n h`), the next symbol is `false` with probability
`ν (false :: s) / ν s`, `true` with probability `ν (true :: s) / ν s`, and the
process halts (`none`) with probability `defect ν s / ν s` — conditioning on survival
to `s`.  Off this "sensible" locus (`h` not all-live, or `ν s = 0`) the kernel is the
*dead kernel* `dirac none`.  This makes `none` an absorbing state definitionally:
whenever the coordinate at the current top time is already `none`, `h` fails to be
all-live and the kernel outputs `dirac none` no matter what. -/

/-- The one-step transition kernel built from `ν`, at history-depth `n`. -/
noncomputable def stepKernel (ν : Semimeasure) (n : ℕ) : Kernel (H n) (Option Bool) where
  toFun h :=
    if allSome n h then
      if ν (histString n h) ≠ 0 then
        let s := histString n h
        (ν (false :: s) / ν s) • Measure.dirac (some false)
          + (ν (true :: s) / ν s) • Measure.dirac (some true)
          + (Semimeasure.defect ν s / ν s) • Measure.dirac none
      else Measure.dirac none
    else Measure.dirac none
  measurable' := measurable_of_countable _

lemma stepKernel_apply_of_live {ν : Semimeasure} {n : ℕ} {h : H n} (ha : allSome n h)
    (hs : ν (histString n h) ≠ 0) :
    stepKernel ν n h =
      let s := histString n h
      (ν (false :: s) / ν s) • Measure.dirac (some false)
        + (ν (true :: s) / ν s) • Measure.dirac (some true)
        + (Semimeasure.defect ν s / ν s) • Measure.dirac none := by
  show (if allSome n h then (if ν (histString n h) ≠ 0 then _ else _) else _) = _
  rw [if_pos ha, if_pos hs]

lemma stepKernel_apply_of_dead {ν : Semimeasure} {n : ℕ} {h : H n}
    (hd : ¬ allSome n h ∨ ν (histString n h) = 0) :
    stepKernel ν n h = Measure.dirac none := by
  show (if allSome n h then (if ν (histString n h) ≠ 0 then _ else _) else _) = _
  rcases hd with hd | hd
  · rw [if_neg hd]
  · by_cases ha : allSome n h
    · rw [if_pos ha, if_neg (not_not.2 hd)]
    · rw [if_neg ha]

instance stepKernel_isMarkovKernel (ν : Semimeasure) (n : ℕ) :
    IsMarkovKernel (stepKernel ν n) := by
  refine ⟨fun h => ?_⟩
  by_cases ha : allSome n h
  · by_cases hs : ν (histString n h) = 0
    · rw [stepKernel_apply_of_dead (Or.inr hs)]; infer_instance
    · rw [stepKernel_apply_of_live ha hs]
      set s := histString n h with hsdef
      refine ⟨?_⟩
      simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
      have hne_top : ν s ≠ ∞ := ν.ne_top s
      calc ν (false :: s) / ν s + ν (true :: s) / ν s + Semimeasure.defect ν s / ν s
          = (Semimeasure.defect ν s + (ν (false :: s) + ν (true :: s))) / ν s := by
            rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same]
            ring_nf
        _ = ν s / ν s := by rw [Semimeasure.defect_add_cancel]
        _ = 1 := ENNReal.div_self hs hne_top
  · rw [stepKernel_apply_of_dead (Or.inl ha)]; infer_instance

/-! ## The initial distribution -/

/-- The distribution of the first symbol: `false` with probability `ν [false]`,
`true` with probability `ν [true]`, and immediate halting (`none`) with the
remaining mass `1 - ν [false] - ν [true]` (which is `≥ 0` by superadditivity at the
empty string). -/
noncomputable def rootDist (ν : Semimeasure) : Measure (Option Bool) :=
  ν [false] • Measure.dirac (some false) + ν [true] • Measure.dirac (some true)
    + (1 - ν [false] - ν [true]) • Measure.dirac none

instance rootDist_isProbabilityMeasure (ν : Semimeasure) :
    IsProbabilityMeasure (rootDist ν) := by
  refine ⟨?_⟩
  simp only [rootDist, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  have hle : ν [false] + ν [true] ≤ 1 := le_trans (ν.superadditive []) ν.root_le_one
  rw [tsub_tsub]
  exact add_tsub_cancel_of_le hle

/-! ## The Ionescu–Tulcea trajectory measure -/

/-- The trajectory measure built by starting at `rootDist ν` and iterating
`stepKernel ν`.  This is a probability measure; the correction at `deadPoint`
(`repMeasure`, below) is what actually reproduces `ν` — `preRep` is `1` heavier at
the "always halted" point than it should be, see `preRep_deadPoint`. -/
noncomputable def preRep (ν : Semimeasure) : Measure Traj :=
  trajMeasure (rootDist ν) (stepKernel ν)

instance preRep_isProbabilityMeasure (ν : Semimeasure) : IsProbabilityMeasure (preRep ν) := by
  unfold preRep; infer_instance

/-! ## Finite-dimensional step evaluation

A general-purpose singleton-evaluation formula for `partialTraj`, one time-step at a
time: `partialTraj κ a (a+1) h' {h}` is `κ a h' {new bit}` if `h'` is indeed the
restriction of `h` to times `≤ a`, and `0` otherwise.  This is the elementary content
of Ionescu–Tulcea's one-step kernel being (conditionally) a product measure. -/

/-- If two measurable functions on a finite type jointly determine the point (here:
"restrict to `≤ a`" and "read off time `a + 1`" together determine the point of
`H (a + 1)`), a measure with prescribed image under one of them agrees with its
restriction to the fiber of that image, when intersected with any other set. -/
private lemma measure_inter_eq_of_compl_null {β : Type*} [MeasurableSpace β] (μ : Measure β)
    {A : Set β} (B : Set β) (hA : MeasurableSet A) (hAc : μ Aᶜ = 0) : μ (A ∩ B) = μ B := by
  have h1 : μ (B ∩ A) + μ (B \ A) = μ B := measure_inter_add_sdiff B hA
  have h2 : μ (B \ A) = 0 := measure_mono_null (fun _ hx => hx.2) hAc
  rw [h2, add_zero, Set.inter_comm] at h1
  exact h1

/-- Shorthand for `partialTraj`, specialized to our constant `Option Bool` history
family, to sidestep the same unification issue that motivates `stepRestrict`. -/
noncomputable abbrev pTraj (κ : (n : ℕ) → Kernel (H n) (Option Bool)) (a b : ℕ) :
    Kernel (H a) (H b) :=
  partialTraj (X := fun _ : ℕ => Option Bool) κ a b

/-- Restriction along `a ≤ a + 1`, on our constant `Option Bool` history family.
Spelled out as a named (reducible) definition rather than using `frestrictLe₂`
directly, because the family being constant defeats ordinary unification of the
implicit type family argument of `frestrictLe₂`. -/
abbrev stepRestrict (a : ℕ) : H (a + 1) → H a :=
  frestrictLe₂ (π := fun _ : ℕ => Option Bool) (Nat.le_succ a)

/-- The bit read off at the new top time. -/
abbrev stepEval (a : ℕ) (h : H (a + 1)) : Option Bool := h ⟨a + 1, Finset.mem_Iic.2 le_rfl⟩

lemma measurable_stepRestrict (a : ℕ) : Measurable (stepRestrict a) :=
  measurable_frestrictLe₂ (X := fun _ : ℕ => Option Bool) _

lemma measurable_stepEval (a : ℕ) : Measurable (stepEval a) := measurable_pi_apply _

lemma stepRestrict_apply (a : ℕ) (h : H (a + 1)) (i : Finset.Iic a) :
    stepRestrict a h i = h ⟨i.1, Finset.mem_Iic.2 ((Finset.mem_Iic.mp i.2).trans a.le_succ)⟩ :=
  frestrictLe₂_apply (π := fun _ : ℕ => Option Bool) _ h i

/-- Restricting to times `≤ a` and reading off the bit at time `a + 1` together
determine a history in `H (a + 1)`. -/
lemma stepRestrict_prod_eval_injective (a : ℕ) :
    Function.Injective fun h : H (a + 1) => (stepRestrict a h, stepEval a h) := by
  intro h₁ h₂ heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨heq1, heq2⟩ := heq
  funext i
  obtain ⟨i, hi⟩ := i
  rw [Finset.mem_Iic] at hi
  rcases lt_or_eq_of_le hi with hlt | rfl
  · have hile : i ≤ a := by omega
    have := congrFun heq1 ⟨i, Finset.mem_Iic.2 hile⟩
    simpa [stepRestrict_apply] using this
  · simpa [stepEval] using heq2

/-- **One-step singleton evaluation**: given the history `h' : H a`, the probability
that `partialTraj κ a (a + 1)` lands exactly on `h : H (a + 1)` is `κ a h' {bit}` when
`h'` really is the time-`≤ a` restriction of `h` (and `0` otherwise, since then no
mass can possibly land on `h`). -/
theorem partialTraj_succ_self_singleton {κ : (n : ℕ) → Kernel (H n) (Option Bool)}
    [∀ n, IsMarkovKernel (κ n)] (a : ℕ) (h' : H a) (h : H (a + 1)) :
    pTraj κ a (a + 1) h' {h} =
      if h' = stepRestrict a h then κ a h' {stepEval a h} else 0 := by
  have hp_meas : Measurable (stepRestrict a) := measurable_stepRestrict a
  have hq_meas : Measurable (stepEval a) := measurable_stepEval a
  have step1 : (pTraj κ a (a + 1) h').map (stepRestrict a) = Measure.dirac h' := by
    rw [← Kernel.map_apply _ hp_meas, partialTraj_succ_map_frestrictLe₂, partialTraj_self,
      Kernel.id_apply]
  have step2 : (pTraj κ a (a + 1) h').map (stepEval a) = κ a h' := by
    rw [← Kernel.map_apply _ hq_meas, map_partialTraj_succ_self]
  by_cases hcase : h' = stepRestrict a h
  · rw [if_pos hcase]
    have hA : (pTraj κ a (a + 1) h') (stepRestrict a ⁻¹' {stepRestrict a h}) = 1 := by
      rw [← Measure.map_apply hp_meas (measurableSet_singleton _), step1, ← hcase]
      simp
    have hAc : (pTraj κ a (a + 1) h') (stepRestrict a ⁻¹' {stepRestrict a h})ᶜ = 0 := by
      have htot : (pTraj κ a (a + 1) h') (stepRestrict a ⁻¹' {stepRestrict a h})
          + (pTraj κ a (a + 1) h') (stepRestrict a ⁻¹' {stepRestrict a h})ᶜ
          = (pTraj κ a (a + 1) h') Set.univ := by
        have := measure_add_measure_compl (μ := pTraj κ a (a + 1) h')
          (hp_meas (measurableSet_singleton (stepRestrict a h)))
        simpa using this
      have huniv : (pTraj κ a (a + 1) h') Set.univ = 1 := IsProbabilityMeasure.measure_univ
      rw [hA, huniv] at htot
      have htot' : (pTraj κ a (a + 1) h') (stepRestrict a ⁻¹' {stepRestrict a h})ᶜ + 1 =
          0 + 1 := by
        rw [zero_add, add_comm]; exact htot
      exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 htot'
    have hset : ({h} : Set (H (a + 1))) =
        stepRestrict a ⁻¹' {stepRestrict a h} ∩ stepEval a ⁻¹' {stepEval a h} := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hx1, hx2⟩
        exact stepRestrict_prod_eval_injective a (Prod.ext hx1 hx2)
    rw [hset, measure_inter_eq_of_compl_null _ _ (hp_meas (measurableSet_singleton _)) hAc,
      ← Measure.map_apply hq_meas (measurableSet_singleton _), step2]
  · rw [if_neg hcase]
    have hsub : ({h} : Set (H (a + 1))) ⊆ stepRestrict a ⁻¹' {stepRestrict a h} := by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      simp [hx]
    have h0 : (pTraj κ a (a + 1) h') (stepRestrict a ⁻¹' {stepRestrict a h}) = 0 := by
      rw [← Measure.map_apply hp_meas (measurableSet_singleton _), step1,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply]
      simp [hcase]
    exact measure_mono_null hsub h0

/-! ## Reducing live cylinders to finite dimensions

`liveCyl x`, for `x` of length `n + 1`, is exactly the preimage of the singleton
`{histOf x hx} : Set (H n)` under `frestrictLe n : Traj → H n`.  Knowing a
trajectory's restriction to times `≤ n` is exactly knowing its restriction to times
`≤ n - 1` together with its value at time `n`; this is the (purely combinatorial)
set-level shadow of `partialTraj_succ_self_singleton`. -/

lemma mem_frestrictLe_preimage_succ (n : ℕ) (h : H (n + 1)) (ω : Traj) :
    frestrictLe (n + 1) ω = h ↔ frestrictLe n ω = stepRestrict n h ∧ ω (n + 1) = stepEval n h := by
  constructor
  · rintro rfl
    refine ⟨?_, rfl⟩
    funext i
    simp [frestrictLe_apply, stepRestrict, frestrictLe₂_apply]
  · rintro ⟨h1, h2⟩
    funext i
    obtain ⟨i, hi⟩ := i
    rw [Finset.mem_Iic] at hi
    rcases lt_or_eq_of_le hi with hlt | rfl
    · have hile : i ≤ n := by omega
      have := congrFun h1 ⟨i, Finset.mem_Iic.2 hile⟩
      simpa [frestrictLe_apply, stepRestrict_apply] using this
    · simpa [frestrictLe_apply, stepEval] using h2

lemma stepRestrict_histOf {n : ℕ} (b : Bool) (y : List Bool) (hy : y.length = n + 1) :
    stepRestrict n (histOf (b :: y) (by simpa using hy)) = histOf y hy := by
  funext i
  obtain ⟨i, hi⟩ := i
  rw [Finset.mem_Iic] at hi
  have hstep : n + 1 - i = (n - i) + 1 := by omega
  simp only [stepRestrict_apply, histOf, hstep, List.get_eq_getElem, List.getElem_cons_succ]

lemma stepEval_histOf {n : ℕ} (b : Bool) (y : List Bool) (hy : y.length = n + 1) :
    stepEval n (histOf (b :: y) (by simpa using hy)) = some b := by
  simp [stepEval, histOf]

/-- **Finite-dimensional reduction of live cylinders**: for `x` of length `n + 1`,
`liveCyl x` is exactly the set of trajectories restricting to `histOf x hx` on times
`≤ n`. -/
theorem liveCyl_eq_preimage :
    ∀ (n : ℕ) (x : List Bool) (hx : x.length = n + 1),
      liveCyl x = (frestrictLe n) ⁻¹' ({histOf x hx} : Set (H n)) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hx
    ext ω
    simp only [liveCyl, Set.mem_setOf_eq, OptPrefix, List.length_nil, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hb⟩
      funext i
      obtain ⟨i, hi⟩ := i
      rw [Finset.mem_Iic] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [frestrictLe_apply, histOf] using hb
    · intro heq
      refine ⟨trivial, ?_⟩
      have := congrFun heq ⟨0, Finset.mem_Iic.2 le_rfl⟩
      simpa [frestrictLe_apply, histOf] using this
  | succ n ih =>
    intro x hx
    match x, hx with
    | [], hx => simp at hx
    | b :: y, hx =>
      have hy : y.length = n + 1 := by simpa using hx
      rw [liveCyl_cons, ih y hy, hy]
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      rw [mem_frestrictLe_preimage_succ n (histOf (b :: y) hx) ω, stepRestrict_histOf b y hy,
        stepEval_histOf b y hy]

/-- Shorthand for `traj`, specialized to our constant `Option Bool` history family. -/
noncomputable abbrev pTrajInf (κ : (n : ℕ) → Kernel (H n) (Option Bool))
    [∀ n, IsMarkovKernel (κ n)] (a : ℕ) : Kernel (H a) Traj :=
  traj (X := fun _ : ℕ => Option Bool) κ a

/-- The `H 0`-valued measure feeding `preRep`: the pushforward of `rootDist ν` along
the (measurable) equivalence identifying `H 0` with `Option Bool`. -/
noncomputable def mu0 (ν : Semimeasure) : Measure (H 0) :=
  (rootDist ν).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0:ℕ) => Option Bool)).symm

lemma preRep_eq_comp (ν : Semimeasure) : preRep ν = (pTrajInf (stepKernel ν) 0) ∘ₘ (mu0 ν) := rfl

/-- The finite-dimensional law of `preRep ν`: restricting to times `≤ n` gives exactly
the composition of `partialTraj` with the `H 0`-valued initial measure `mu0 ν`. -/
theorem preRep_map_frestrictLe (ν : Semimeasure) (n : ℕ) :
    (preRep ν).map (frestrictLe n) = (pTraj (stepKernel ν) 0 n) ∘ₘ (mu0 ν) := by
  rw [preRep_eq_comp, Measure.map_comp _ _ (measurable_frestrictLe n), traj_map_frestrictLe]

lemma mu0_apply (ν : Semimeasure) (h0 : H 0) :
    mu0 ν {h0} = rootDist ν {h0 ⟨0, Finset.mem_Iic.2 le_rfl⟩} := by
  set g := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0:ℕ) => Option Bool) with hg
  have hpre : g.symm ⁻¹' ({h0} : Set (H 0)) = {g h0} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hy; rw [← hy, g.apply_symm_apply]
    · intro hy; rw [hy, g.symm_apply_apply]
  show ((rootDist ν).map g.symm) {h0} = _
  rw [Measure.map_apply g.symm.measurable (measurableSet_singleton _), hpre]
  rfl

lemma rootDist_apply_some (ν : Semimeasure) (b : Bool) : rootDist ν {some b} = ν [b] := by
  simp only [rootDist, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
  cases b <;> simp

/-- Evaluating `stepKernel ν n` at the all-live history of `y`, on the singleton
`{some b}`: the survival-conditioned one-step probability `ν (b :: y) / ν y`. -/
lemma stepKernel_histOf_apply {ν : Semimeasure} {n : ℕ} (y : List Bool) (hy : y.length = n + 1)
    (b : Bool) :
    stepKernel ν n (histOf y hy) {some b} = ν (b :: y) / ν y := by
  by_cases hs : ν (histString n (histOf y hy)) = 0
  · rw [stepKernel_apply_of_dead (Or.inr hs)]
    rw [histString_histOf] at hs
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hb0 : ν (b :: y) = 0 := le_zero_iff.1 (hs ▸ ν.cons_le b y)
    simp [hs, hb0]
  · rw [stepKernel_apply_of_live (allSome_histOf y hy) hs, histString_histOf] at *
    simp only [Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
    cases b <;> simp

/-- **Finite-dimensional evaluation of `preRep`**: for `x` of length `n + 1`, the
finite-dimensional law of `preRep ν` at `histOf x hx` is exactly `ν x`. -/
theorem preRep_comp_histOf (ν : Semimeasure) :
    ∀ (n : ℕ) (x : List Bool) (hx : x.length = n + 1),
      ((pTraj (stepKernel ν) 0 n) ∘ₘ (mu0 ν)) {histOf x hx} = ν x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hx
    show (Kernel.id ∘ₘ (mu0 ν)) {histOf [b] hx} = ν [b]
    rw [Measure.id_comp, mu0_apply]
    have : histOf [b] hx ⟨0, Finset.mem_Iic.2 le_rfl⟩ = some b := rfl
    rw [this, rootDist_apply_some]
  | succ n ih =>
    intro x hx
    match x, hx with
    | [], hx => simp at hx
    | b :: y, hx =>
      have hy : y.length = n + 1 := by simpa using hx
      have hstep : pTraj (stepKernel ν) 0 (n + 1) =
          pTraj (stepKernel ν) n (n + 1) ∘ₖ pTraj (stepKernel ν) 0 n :=
        partialTraj_succ_eq_comp (Nat.zero_le n)
      rw [hstep, ← Measure.comp_assoc]
      set μₙ := (pTraj (stepKernel ν) 0 n) ∘ₘ (mu0 ν) with hμₙ
      have hcountable : (pTraj (stepKernel ν) n (n + 1)) ∘ₘ μₙ =
          Measure.sum (fun h' : H n => μₙ {h'} • (pTraj (stepKernel ν) n (n + 1)) h') :=
        Measure.comp_eq_sum_of_countable
      rw [hcountable, Measure.sum_apply _ (measurableSet_singleton _)]
      have hsingleton : ∀ h' : H n, h' ≠ stepRestrict n (histOf (b :: y) hx) →
          (μₙ {h'} • (pTraj (stepKernel ν) n (n + 1)) h') {histOf (b :: y) hx} = 0 := by
        intro h' hne
        rw [Measure.smul_apply, partialTraj_succ_self_singleton, if_neg hne]
        simp
      rw [tsum_eq_single (stepRestrict n (histOf (b :: y) hx)) hsingleton,
        Measure.smul_apply, partialTraj_succ_self_singleton, if_pos rfl, smul_eq_mul,
        stepRestrict_histOf b y hy, stepEval_histOf b y hy, hμₙ, ih y hy,
        stepKernel_histOf_apply y hy b]
      by_cases hνy : ν y = 0
      · have hb0 : ν (b :: y) = 0 := le_zero_iff.1 (hνy ▸ ν.cons_le b y)
        simp [hνy, hb0]
      · rw [ENNReal.mul_div_cancel hνy (ν.ne_top y)]

/-! ## Layer 1: cylinder mass is the semimeasure value -/

/-- **Theorem A, cylinder mass**: the `preRep`-measure of the live cylinder of any
nonempty string `x` is exactly `ν x`. This is the heart of the representation
theorem: the Ionescu–Tulcea trajectory measure built from `ν`'s conditional
probabilities reproduces `ν` itself on live strings, no adjustment needed. -/
theorem preRep_liveCyl (ν : Semimeasure) (x : List Bool) (hx0 : x ≠ []) :
    preRep ν (liveCyl x) = ν x := by
  have hlen : x.length ≠ 0 := fun h => hx0 (List.length_eq_zero_iff.mp h)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hlen
  have hx : x.length = n + 1 := hn
  rw [liveCyl_eq_preimage n x hx,
    ← Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton _),
    preRep_map_frestrictLe, preRep_comp_histOf]

/-! ## Layer 2: halting defects are atoms

The remaining mass of a semimeasure — the halting defect — shows up as an atom of
`preRep` at the point that lives exactly along `x` and then halts forever.  The key
technical tool is a one-step absorption fact: once a history has an internal `none`
(has already halted), the next step is `none` with probability exactly `1`. -/

/-- A measure on a countable `MeasurableSingletonClass` space is the sum of its
singleton masses. -/
lemma measure_eq_sum_singleton {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) :
    μ = Measure.sum (fun x => μ {x} • Measure.dirac x) := by
  conv_lhs => rw [← Measure.id_comp (μ := μ)]
  exact Measure.comp_eq_sum_of_countable

/-- Evaluating a measure on a countable `MeasurableSingletonClass` space at any set
is a sum over singleton masses. -/
lemma measure_apply_eq_tsum_indicator {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) (s : Set α) :
    μ s = ∑' x, s.indicator (fun x => μ {x}) x := by
  conv_lhs => rw [measure_eq_sum_singleton μ]
  rw [Measure.sum_apply _ (Set.to_countable s).measurableSet]
  congr 1
  funext x
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (Set.to_countable s).measurableSet]
  by_cases hx : x ∈ s <;> simp [hx]

/-- The history extending `h : H n` by one more coordinate `b`. -/
def extendHist (n : ℕ) (h : H n) (b : Option Bool) : H (n + 1) :=
  fun i => if hi : i.1 ≤ n then h ⟨i.1, Finset.mem_Iic.2 hi⟩ else b

@[simp] lemma stepRestrict_extendHist (n : ℕ) (h : H n) (b : Option Bool) :
    stepRestrict n (extendHist n h b) = h := by
  funext i
  have hi : i.1 ≤ n := Finset.mem_Iic.mp i.2
  simp only [stepRestrict_apply, extendHist, dif_pos hi]

@[simp] lemma stepEval_extendHist (n : ℕ) (h : H n) (b : Option Bool) :
    stepEval n (extendHist n h b) = b := by
  simp only [stepEval, extendHist]
  rw [dif_neg (by omega)]

/-- Every history at level `n + 1` is the extension, by its own top bit, of its
restriction to level `n`. -/
lemma extendHist_stepRestrict_stepEval (n : ℕ) (h' : H (n + 1)) :
    extendHist n (stepRestrict n h') (stepEval n h') = h' := by
  funext i
  by_cases hi : i.1 ≤ n
  · simp only [extendHist, dif_pos hi, stepRestrict_apply]
  · have hi' : i.1 = n + 1 := by
      have := Finset.mem_Iic.mp i.2
      omega
    simp only [extendHist, dif_neg hi, stepEval]
    congr 1
    exact Subtype.ext hi'.symm

/-- A measure on a countable `MeasurableSingletonClass` space is determined by its
singleton masses. -/
lemma measure_ext_of_singleton {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {μ ρ : Measure α} (h : ∀ x, μ {x} = ρ {x}) : μ = ρ := by
  rw [measure_eq_sum_singleton μ, measure_eq_sum_singleton ρ]
  exact congrArg Measure.sum (funext fun x => by rw [h])

/-- `pTraj κ n (n + 1) h` is the pushforward of `κ n h` along `extendHist n h`: the
next state is `h` extended by the newly-sampled bit. -/
theorem pTraj_succ_eq_map_extendHist {κ : (n : ℕ) → Kernel (H n) (Option Bool)}
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) (h : H n) :
    pTraj κ n (n + 1) h = (κ n h).map (extendHist n h) := by
  refine measure_ext_of_singleton fun h' => ?_
  rw [partialTraj_succ_self_singleton,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton h')]
  by_cases hcase : h = stepRestrict n h'
  · have hpre : extendHist n h ⁻¹' ({h'} : Set (H (n + 1))) = {stepEval n h'} := by
      ext b
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro heq
        rw [← heq, stepEval_extendHist]
      · intro heq
        rw [heq, hcase, extendHist_stepRestrict_stepEval]
    rw [if_pos hcase, hpre]
  · have hpre : extendHist n h ⁻¹' ({h'} : Set (H (n + 1))) = ∅ := by
      ext b
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro heq
      exact hcase (by rw [← heq, stepRestrict_extendHist])
    rw [if_neg hcase, hpre, measure_empty]

/-- The finite-dimensional law of `preRep ν`, as a function of the level `N`,
starting from `mu0 ν`. -/
noncomputable def muN (ν : Semimeasure) (N : ℕ) : Measure (H N) :=
  (pTraj (stepKernel ν) 0 N) ∘ₘ (mu0 ν)

lemma muN_zero (ν : Semimeasure) : muN ν 0 = mu0 ν := by
  show (pTraj (stepKernel ν) 0 0) ∘ₘ (mu0 ν) = mu0 ν
  rw [show pTraj (stepKernel ν) 0 0 = Kernel.id from partialTraj_self 0, Measure.id_comp]

lemma preRep_map_frestrictLe_eq_muN (ν : Semimeasure) (n : ℕ) :
    (preRep ν).map (frestrictLe n) = muN ν n := preRep_map_frestrictLe ν n

lemma muN_succ_comp (ν : Semimeasure) (N : ℕ) :
    muN ν (N + 1) = (pTraj (stepKernel ν) N (N + 1)) ∘ₘ (muN ν N) := by
  show (pTraj (stepKernel ν) 0 (N + 1)) ∘ₘ (mu0 ν) = _
  rw [show pTraj (stepKernel ν) 0 (N + 1) =
      pTraj (stepKernel ν) N (N + 1) ∘ₖ pTraj (stepKernel ν) 0 N from
      partialTraj_succ_eq_comp (Nat.zero_le N),
    ← Measure.comp_assoc]
  rfl

/-- **One-step absorption**: if every history in `T` has already halted (has an
internal `none`), then the next step is `none` with probability exactly `1` —
extending by one more forced-dead coordinate does not lose any mass. -/
theorem muN_succ_dead (ν : Semimeasure) (N : ℕ) (T : Set (H N))
    (hdead : ∀ h ∈ T, ¬ allSome N h) :
    muN ν (N + 1) ((stepRestrict N) ⁻¹' T ∩ (stepEval N) ⁻¹' ({none} : Set (Option Bool))) =
      muN ν N T := by
  rw [muN_succ_comp]
  set T' := (stepRestrict N) ⁻¹' T ∩ (stepEval N) ⁻¹' ({none} : Set (Option Bool)) with hT'
  have hT'meas : MeasurableSet T' := (Set.toFinite T').measurableSet
  rw [Measure.bind_apply hT'meas (Kernel.aemeasurable _)]
  have hTmeas : MeasurableSet T := (Set.toFinite T).measurableSet
  have hpt : ∀ h : H N, (pTraj (stepKernel ν) N (N + 1) h) T' = T.indicator 1 h := by
    intro h
    rw [pTraj_succ_eq_map_extendHist, Measure.map_apply (measurable_of_countable _) hT'meas]
    have hpre : (extendHist N h) ⁻¹' T' = if h ∈ T then {none} else ∅ := by
      ext b
      simp only [hT', Set.mem_preimage, Set.mem_inter_iff, stepRestrict_extendHist,
        stepEval_extendHist]
      by_cases hh : h ∈ T <;> simp [hh]
    rw [hpre]
    by_cases hh : h ∈ T
    · rw [if_pos hh]
      have hdd : stepKernel ν N h = Measure.dirac none :=
        stepKernel_apply_of_dead (Or.inl (hdead h hh))
      rw [hdd, Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [hh]
    · rw [if_neg hh]
      simp [hh]
  simp_rw [hpt]
  exact lintegral_indicator_one hTmeas

/-! ## The completed representation

`preRep` is a genuine probability measure, but it puts *too much* mass (namely `1`
instead of `defect ν []`) on the point that halts immediately.  `repMeasure` is the
one-point correction: restrict away from `deadPoint`, then add back exactly
`defect ν []` there. -/

/-- The trajectory that halts at the very first step and stays halted forever. -/
def deadPoint : Traj := fun _ => none

/-- The trajectory that lives exactly along `x` and then halts forever
(`point [] = deadPoint`). -/
def point (x : List Bool) : Traj :=
  fun k => if k < x.length then some (x.getD (x.length - 1 - k) false) else none

lemma point_nil : point [] = deadPoint := by
  funext k; simp [point, deadPoint]

/-- **The completed representation** of a semimeasure: `preRep`, corrected at the
"already dead" point so that the total mass is exactly `ν []` (see
`repMeasure_univ`). -/
noncomputable def repMeasure (ν : Semimeasure) : Measure Traj :=
  (preRep ν).restrict {deadPoint}ᶜ + (Semimeasure.defect ν []) • Measure.dirac deadPoint

lemma deadPoint_notMem_liveCyl {x : List Bool} (hx : x ≠ []) : deadPoint ∉ liveCyl x := by
  cases x with
  | nil => exact absurd rfl hx
  | cons b y =>
    intro hmem
    have := hmem.2
    simp [deadPoint] at this

/-- **`repMeasure` reproduces `ν` on live cylinders**, exactly as `preRep` does: the
one-point correction at `deadPoint` is invisible to any nonempty-string cylinder. -/
theorem repMeasure_liveCyl (ν : Semimeasure) (x : List Bool) (hx : x ≠ []) :
    repMeasure ν (liveCyl x) = ν x := by
  have hnd : deadPoint ∉ liveCyl x := deadPoint_notMem_liveCyl hx
  rw [repMeasure, Measure.add_apply, Measure.restrict_apply (measurableSet_liveCyl x),
    Set.inter_eq_self_of_subset_left (Set.subset_compl_singleton_iff.2 hnd),
    preRep_liveCyl ν x hx, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_liveCyl x)]
  simp [hnd]

/-- Shorthand for `frestrictLe₂`, specialized to the constant `Option Bool` history
family (same unification issue as `stepRestrict`). -/
abbrev genRestrict (n N : ℕ) (hnN : n ≤ N) : H N → H n :=
  frestrictLe₂ (π := fun _ : ℕ => Option Bool) hnN

/-- A cylinder at level `n` is also a cylinder at any higher level `N`. -/
lemma frestrictLe_preimage_lift {n N : ℕ} (hnN : n ≤ N) (A : Set (H n)) :
    (frestrictLe n : Traj → H n) ⁻¹' A =
      (frestrictLe N : Traj → H N) ⁻¹' ((genRestrict n N hnN) ⁻¹' A) := by
  rw [← Set.preimage_comp, frestrictLe₂_comp_frestrictLe]

lemma stepRestrict_comp_frestrictLe (n : ℕ) :
    stepRestrict n ∘ (frestrictLe (n + 1) : Traj → H (n + 1)) = (frestrictLe n : Traj → H n) := by
  funext ω i
  simp [frestrictLe_apply]

lemma stepEval_comp_frestrictLe (n : ℕ) :
    stepEval n ∘ (frestrictLe (n + 1) : Traj → H (n + 1)) = fun ω : Traj => ω (n + 1) := by
  funext ω
  simp [stepEval, frestrictLe_apply]

/-- **Trajectory-level one-step absorption**: if a finite-dimensional condition `T`
at level `N` only holds for already-halted histories, imposing it costs nothing to
also demand `none` at time `N + 1`. -/
lemma preRep_dead_step (ν : Semimeasure) (N : ℕ) (T : Set (H N))
    (hdead : ∀ h ∈ T, ¬ allSome N h) :
    preRep ν ((frestrictLe N : Traj → H N) ⁻¹' T ∩ {ω : Traj | ω (N + 1) = none}) =
      preRep ν ((frestrictLe N : Traj → H N) ⁻¹' T) := by
  have hcomp : (frestrictLe N : Traj → H N) ⁻¹' T ∩ {ω : Traj | ω (N + 1) = none} =
      (frestrictLe (N + 1) : Traj → H (N + 1)) ⁻¹'
        ((stepRestrict N) ⁻¹' T ∩ (stepEval N) ⁻¹' ({none} : Set (Option Bool))) := by
    rw [Set.preimage_inter, ← Set.preimage_comp, ← Set.preimage_comp, stepRestrict_comp_frestrictLe,
      stepEval_comp_frestrictLe]
    rfl
  rw [hcomp, ← Measure.map_apply (measurable_frestrictLe (N + 1)) ((Set.toFinite _).measurableSet),
    preRep_map_frestrictLe_eq_muN, muN_succ_dead ν N T hdead, ← preRep_map_frestrictLe_eq_muN,
    Measure.map_apply (measurable_frestrictLe N) (Set.toFinite _).measurableSet]

/-! ## Iterating absorption: halting defects are atoms -/

/-- The event of being `none` at every time from `a` to `a + m`. -/
def deadFrom (a : ℕ) : ℕ → Set Traj
  | 0 => {ω | ω a = none}
  | m + 1 => deadFrom a m ∩ {ω | ω (a + m + 1) = none}

lemma deadFrom_succ (a m : ℕ) :
    deadFrom a (m + 1) = deadFrom a m ∩ {ω | ω (a + m + 1) = none} := rfl

/-- The finite-dimensional shadow of `deadFrom a m`, at level `a + m`: an all-`none`
tail from `a` onwards. -/
def deadSetRec (a : ℕ) : (m : ℕ) → Set (H (a + m))
  | 0 => {h : H a | h ⟨a, Finset.mem_Iic.2 le_rfl⟩ = none}
  | m + 1 =>
    (stepRestrict (a + m)) ⁻¹' (deadSetRec a m) ∩ (stepEval (a + m)) ⁻¹' ({none} : Set (Option Bool))

/-- Every history in `deadSetRec a m` has `none` at the coordinate `a` — in
particular it is never all-live. -/
lemma deadSetRec_coord (a : ℕ) : ∀ m (h : H (a + m)),
    h ∈ deadSetRec a m → h ⟨a, Finset.mem_Iic.2 (Nat.le_add_right a m)⟩ = none := by
  intro m
  induction m with
  | zero => intro h hh; exact hh
  | succ m ih =>
    intro h hh
    have hh1 : stepRestrict (a + m) h ∈ deadSetRec a m := hh.1
    have := ih (stepRestrict (a + m) h) hh1
    rwa [stepRestrict_apply] at this

lemma deadSetRec_not_allSome (a : ℕ) (m : ℕ) (h : H (a + m)) (hh : h ∈ deadSetRec a m) :
    ¬ allSome (a + m) h := by
  intro hall
  have hnone := deadSetRec_coord a m h hh
  have := hall ⟨a, Finset.mem_Iic.2 (Nat.le_add_right a m)⟩
  rw [hnone] at this
  simp at this

/-- `deadFrom a m` is exactly the cylinder of `deadSetRec a m` at level `a + m`. -/
theorem deadFrom_eq_preimage (a m : ℕ) :
    deadFrom a m = (frestrictLe (a + m) : Traj → H (a + m)) ⁻¹' (deadSetRec a m) := by
  induction m with
  | zero =>
    ext ω
    simp [deadFrom, deadSetRec, frestrictLe_apply]
  | succ m ih =>
    rw [deadFrom_succ, ih]
    have hcomp : (frestrictLe (a + m) : Traj → H (a + m)) ⁻¹' (deadSetRec a m) ∩
        {ω : Traj | ω (a + m + 1) = none} =
        (frestrictLe (a + m + 1) : Traj → H (a + m + 1)) ⁻¹'
          ((stepRestrict (a + m)) ⁻¹' (deadSetRec a m) ∩
            (stepEval (a + m)) ⁻¹' ({none} : Set (Option Bool))) := by
      rw [Set.preimage_inter, ← Set.preimage_comp, ← Set.preimage_comp,
        stepRestrict_comp_frestrictLe, stepEval_comp_frestrictLe]
      rfl
    rw [hcomp]
    rfl

/-- **Inductive step**: extending the halting requirement by one more forced-`none`
coordinate does not change the `preRep`-mass. -/
theorem preRep_livePlusDead_succ (ν : Semimeasure) (x : List Bool) {n : ℕ} (hx : x.length = n + 1)
    (m : ℕ) :
    preRep ν (liveCyl x ∩ deadFrom x.length (m + 1)) =
      preRep ν (liveCyl x ∩ deadFrom x.length m) := by
  have hnN : n ≤ x.length + m := by omega
  set N := x.length + m with hNdef
  set T : Set (H N) :=
      (genRestrict n N hnN) ⁻¹' ({histOf x hx} : Set (H n)) ∩ deadSetRec x.length m with hTdef
  have hLD : liveCyl x ∩ deadFrom x.length m = (frestrictLe N : Traj → H N) ⁻¹' T := by
    rw [hTdef, Set.preimage_inter, ← frestrictLe_preimage_lift hnN, ← liveCyl_eq_preimage n x hx,
      ← deadFrom_eq_preimage]
  have hdead : ∀ h ∈ T, ¬ allSome N h := fun h hh => deadSetRec_not_allSome x.length m h hh.2
  rw [deadFrom_succ, ← Set.inter_assoc, hLD]
  rw [preRep_dead_step ν N T hdead, ← hLD]

lemma liveCyl_inter_none_eq_diff (x : List Bool) :
    liveCyl x ∩ {ω : Traj | ω x.length = none} =
      liveCyl x \ (liveCyl (false :: x) ∪ liveCyl (true :: x)) := by
  rw [liveCyl_cons, liveCyl_cons]
  ext ω
  rcases hb : ω x.length with _ | b
  · simp [hb]
  · cases b <;> simp [hb]

/-- **Base case**: at the very first opportunity to halt after `x`, the
`preRep`-mass is exactly the halting defect `defect ν x`. -/
theorem preRep_livePlusDead_zero (ν : Semimeasure) (x : List Bool) (hx0 : x ≠ []) :
    preRep ν (liveCyl x ∩ deadFrom x.length 0) = Semimeasure.defect ν x := by
  show preRep ν (liveCyl x ∩ {ω : Traj | ω x.length = none}) = _
  rw [liveCyl_inter_none_eq_diff]
  have hsub : liveCyl (false :: x) ∪ liveCyl (true :: x) ⊆ liveCyl x := by
    rw [liveCyl_cons, liveCyl_cons]
    exact Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have hdisj : Disjoint (liveCyl (false :: x)) (liveCyl (true :: x)) := by
    rw [liveCyl_cons, liveCyl_cons, Set.disjoint_left]
    rintro ω ⟨-, h1⟩ ⟨-, h2⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
    rw [h1] at h2
    exact absurd h2 (by simp)
  rw [measure_sdiff hsub
      ((measurableSet_liveCyl _).union (measurableSet_liveCyl _)).nullMeasurableSet
      (measure_ne_top _ _),
    measure_union hdisj (measurableSet_liveCyl _),
    preRep_liveCyl ν x hx0, preRep_liveCyl ν (false :: x) (by simp),
    preRep_liveCyl ν (true :: x) (by simp)]
  rfl

/-- **The halting-defect atom, iterated**: at every stage `m`, the `preRep`-mass of
"lives along `x`, then is `none` for `m` more steps" is constant, equal to
`defect ν x`. -/
theorem preRep_livePlusDead (ν : Semimeasure) (x : List Bool) {n : ℕ} (hx : x.length = n + 1) :
    ∀ m, preRep ν (liveCyl x ∩ deadFrom x.length m) = Semimeasure.defect ν x := by
  intro m
  induction m with
  | zero => exact preRep_livePlusDead_zero ν x (by rintro rfl; simp at hx)
  | succ m ih => rw [preRep_livePlusDead_succ ν x hx m, ih]

/-! ## From constant partial masses to the point mass -/

lemma measurableSet_deadFrom (a m : ℕ) : MeasurableSet (deadFrom a m) := by
  induction m with
  | zero =>
    show MeasurableSet ((fun ω : Traj => ω a) ⁻¹' ({none} : Set (Option Bool)))
    exact measurable_pi_apply a (measurableSet_singleton none)
  | succ m ih =>
    have : MeasurableSet ((fun ω : Traj => ω (a + m + 1)) ⁻¹' ({none} : Set (Option Bool))) :=
      measurable_pi_apply (a + m + 1) (measurableSet_singleton none)
    exact ih.inter this

lemma deadFrom_antitone (a : ℕ) : Antitone (deadFrom a) := by
  apply antitone_nat_of_succ_le
  intro m
  rw [deadFrom_succ]
  exact Set.inter_subset_left

lemma measurableSet_liveDead (x : List Bool) (m : ℕ) :
    MeasurableSet (liveCyl x ∩ deadFrom x.length m) :=
  (measurableSet_liveCyl x).inter (measurableSet_deadFrom x.length m)

lemma liveDead_antitone (x : List Bool) : Antitone (fun m => liveCyl x ∩ deadFrom x.length m) :=
  fun _ _ hmm' => Set.inter_subset_inter_right _ (deadFrom_antitone x.length hmm')

lemma mem_deadFrom_iff (a m : ℕ) (ω : Traj) :
    ω ∈ deadFrom a m ↔ ∀ k, a ≤ k → k ≤ a + m → ω k = none := by
  induction m with
  | zero =>
    simp only [deadFrom, Set.mem_setOf_eq, add_zero]
    constructor
    · intro h k hk1 hk2
      have : k = a := by omega
      rw [this]; exact h
    · intro h; exact h a le_rfl le_rfl
  | succ m ih =>
    rw [deadFrom_succ]
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk1 hk2
      rcases Nat.lt_or_ge k (a + m + 1) with hlt | hge
      · exact h1 k hk1 (by omega)
      · have : k = a + m + 1 := by omega
        rw [this]; exact h2
    · intro h
      exact ⟨fun k hk1 hk2 => h k hk1 (by omega), h (a + m + 1) (by omega) le_rfl⟩

lemma point_cons_of_lt {b : Bool} {y : List Bool} {k : ℕ} (hk : k < y.length) :
    point (b :: y) k = point y k := by
  have h1 : y.length + 1 - 1 - k = (y.length - 1 - k) + 1 := by omega
  simp only [point, List.length_cons]
  rw [if_pos (by omega), if_pos hk, h1, List.getD_cons_succ]

lemma point_cons_eq_length {b : Bool} {y : List Bool} :
    point (b :: y) y.length = some b := by
  simp [point]

lemma point_ge_length {x : List Bool} {k : ℕ} (hk : x.length ≤ k) : point x k = none := by
  simp only [point]
  rw [if_neg (by omega)]

lemma optPrefix_congr {ω ω' : Traj} (x : List Bool) (h : ∀ k, k < x.length → ω k = ω' k) :
    OptPrefix ω x ↔ OptPrefix ω' x := by
  induction x with
  | nil => simp [OptPrefix]
  | cons b y ih =>
    simp only [OptPrefix, List.length_cons] at h ⊢
    rw [ih (fun k hk => h k (by omega)), h y.length (by omega)]

lemma optPrefix_point (x : List Bool) : OptPrefix (point x) x := by
  induction x with
  | nil => trivial
  | cons b y ih =>
    refine ⟨?_, point_cons_eq_length⟩
    rw [optPrefix_congr y (fun k hk => point_cons_of_lt hk)]
    exact ih

/-- A trajectory lives along `x` (`OptPrefix`) exactly when it agrees with the
canonical point `point x` on all times `< x.length`. -/
lemma mem_liveCyl_iff_point (x : List Bool) (ω : Traj) :
    ω ∈ liveCyl x ↔ ∀ k, k < x.length → ω k = point x k := by
  induction x with
  | nil => simp [liveCyl, OptPrefix]
  | cons b y ih =>
    rw [mem_liveCyl, OptPrefix, ← mem_liveCyl, ih]
    simp only [List.length_cons]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_or_ge k y.length with hlt | hge
      · rw [h1 k hlt, point_cons_of_lt hlt]
      · have : k = y.length := by omega
        subst this; rw [h2, point_cons_eq_length]
    · intro h
      exact ⟨fun k hk => by rw [h k (by omega), point_cons_of_lt hk],
        by rw [h y.length (by omega), point_cons_eq_length]⟩

/-- `{point x}` is exactly the (decreasing) intersection of "lives along `x`, then
`none` for `m` more steps". -/
theorem iInter_liveDead_eq_point (x : List Bool) :
    ⋂ m, (liveCyl x ∩ deadFrom x.length m) = {point x} := by
  ext ω
  simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    funext k
    by_cases hk : k < x.length
    · exact (mem_liveCyl_iff_point x ω).mp (h 0).1 k hk
    · push Not at hk
      have hnone := (mem_deadFrom_iff x.length (k - x.length) ω).mp (h (k - x.length)).2 k hk
        (by omega)
      rw [hnone, point_ge_length hk]
  · rintro rfl m
    exact ⟨(mem_liveCyl_iff_point x _).mpr (fun k _ => rfl),
      (mem_deadFrom_iff x.length m _).mpr (fun k hk1 _ => point_ge_length hk1)⟩

/-- **`preRep` has an atom of mass `defect ν x` at `point x`** (for `x ≠ []`): the
probability of living exactly along `x` and then halting forever is the halting
defect at `x`. -/
theorem preRep_point (ν : Semimeasure) (x : List Bool) {n : ℕ} (hx : x.length = n + 1) :
    preRep ν {point x} = Semimeasure.defect ν x := by
  rw [← iInter_liveDead_eq_point x,
    (liveDead_antitone x).measure_iInter (fun m => (measurableSet_liveDead x m).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
  simp_rw [preRep_livePlusDead ν x hx]
  exact iInf_const

/-! ## The atom at `deadPoint` -/

lemma rootDist_apply_none (ν : Semimeasure) : rootDist ν {none} = 1 - ν [false] - ν [true] := by
  simp only [rootDist, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
  simp

theorem preRep_deadFrom_zero (ν : Semimeasure) :
    preRep ν (deadFrom 0 0) = 1 - ν [false] - ν [true] := by
  show preRep ν {ω : Traj | ω 0 = none} = _
  have heq : ({ω : Traj | ω 0 = none} : Set Traj) =
      (frestrictLe 0 : Traj → H 0) ⁻¹' ({fun _ => none} : Set (H 0)) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h; funext i
      simpa [frestrictLe_apply, show i.1 = 0 from Nat.le_zero.mp (Finset.mem_Iic.mp i.2)]
    · intro h; have := congrFun h ⟨0, Finset.mem_Iic.2 le_rfl⟩; simpa [frestrictLe_apply] using this
  rw [heq, ← Measure.map_apply (measurable_frestrictLe 0) (measurableSet_singleton _),
    preRep_map_frestrictLe_eq_muN, muN_zero, mu0_apply, rootDist_apply_none]

theorem preRep_deadFrom_succ (ν : Semimeasure) (m : ℕ) :
    preRep ν (deadFrom 0 (m + 1)) = preRep ν (deadFrom 0 m) := by
  rw [deadFrom_succ, deadFrom_eq_preimage]
  exact preRep_dead_step ν (0 + m) (deadSetRec 0 m) (deadSetRec_not_allSome 0 m)

theorem preRep_deadFrom (ν : Semimeasure) :
    ∀ m, preRep ν (deadFrom 0 m) = 1 - ν [false] - ν [true] := by
  intro m
  induction m with
  | zero => exact preRep_deadFrom_zero ν
  | succ m ih => rw [preRep_deadFrom_succ ν m, ih]

/-- **`preRep` has mass `1 - ν [false] - ν [true]` at `deadPoint`**: this is
`preRep`'s "excess" over `ν`, corrected away in `repMeasure` (see
`repMeasure_deadPoint`). -/
theorem preRep_deadPoint (ν : Semimeasure) :
    preRep ν {deadPoint} = 1 - ν [false] - ν [true] := by
  rw [← point_nil, ← iInter_liveDead_eq_point []]
  simp only [liveCyl_nil, Set.univ_inter, List.length_nil]
  rw [(deadFrom_antitone 0).measure_iInter
    (fun m => (measurableSet_deadFrom 0 m).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  simp_rw [preRep_deadFrom ν]
  exact iInf_const

/-! ## `repMeasure` on points, and the total mass -/

lemma point_ne_deadPoint {x : List Bool} (hx0 : x ≠ []) : point x ≠ deadPoint := by
  intro h
  have h0 : point x 0 = deadPoint 0 := congrFun h 0
  rw [deadPoint] at h0
  have hlen : 0 < x.length := List.length_pos_of_ne_nil hx0
  simp only [point, if_pos hlen] at h0
  exact absurd h0 (by simp)

/-- **`repMeasure` has an atom of mass `defect ν x` at `point x`** (`x ≠ []`). -/
theorem repMeasure_point (ν : Semimeasure) (x : List Bool) {n : ℕ} (hx : x.length = n + 1) :
    repMeasure ν {point x} = Semimeasure.defect ν x := by
  have hx0 : x ≠ [] := by rintro rfl; simp at hx
  have hne : point x ≠ deadPoint := point_ne_deadPoint hx0
  have hsub : ({point x} : Set Traj) ⊆ {deadPoint}ᶜ := Set.subset_compl_singleton_iff.2 (Ne.symm hne)
  rw [repMeasure, Measure.add_apply, Measure.restrict_apply (measurableSet_singleton _),
    Set.inter_eq_self_of_subset_left hsub,
    preRep_point ν x hx, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp [Ne.symm hne]

/-- **`repMeasure` has an atom of mass `defect ν []` at `deadPoint`**: exactly the
correction that fixes `preRep`'s excess mass there. -/
theorem repMeasure_deadPoint (ν : Semimeasure) :
    repMeasure ν {deadPoint} = Semimeasure.defect ν [] := by
  rw [repMeasure, Measure.add_apply, Measure.restrict_apply (measurableSet_singleton _),
    Set.inter_compl_self, measure_empty, zero_add, Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp

/-- **`repMeasure` reproduces `ν` on the total mass**: the "already dead" atom's
correction is exactly what is needed to bring the total mass down from `1` to
`ν []`. -/
theorem repMeasure_univ (ν : Semimeasure) : repMeasure ν Set.univ = ν [] := by
  rw [repMeasure, Measure.add_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  have hle : ν [false] + ν [true] ≤ 1 := le_trans (ν.superadditive []) ν.root_le_one
  have hcompl : preRep ν ({deadPoint}ᶜ) = ν [false] + ν [true] := by
    rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _), preRep_deadPoint,
      IsProbabilityMeasure.measure_univ, tsub_tsub, ENNReal.sub_sub_cancel ENNReal.one_ne_top hle]
  rw [hcompl, Semimeasure.defect, add_comm, tsub_add_cancel_of_le (ν.superadditive [])]

/-! ## Corollary: `ν` is a measure iff `repMeasure` has no finite atoms -/

lemma defect_eq_zero_iff (ν : Semimeasure) (x : List Bool) :
    Semimeasure.defect ν x = 0 ↔ ν (false :: x) + ν (true :: x) = ν x := by
  rw [Semimeasure.defect, tsub_eq_zero_iff_le]
  exact ⟨fun h => le_antisymm (ν.superadditive x) h, fun h => h ▸ le_rfl⟩

/-- **`ν` is a genuine measure iff `repMeasure` puts no mass on any finite
trajectory**: the halting defects, which are exactly `repMeasure`'s atoms at finite
points, all vanish. -/
theorem repMeasure_isMeasure_iff (ν : Semimeasure) :
    ν.IsMeasure ↔ ∀ x : List Bool, repMeasure ν {point x} = 0 := by
  constructor
  · intro hm x
    rcases eq_or_ne x [] with rfl | hx0
    · rw [point_nil, repMeasure_deadPoint, hm.defect_eq_zero]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
        (fun h => hx0 (List.length_eq_zero_iff.mp h))
      rw [repMeasure_point ν x hn, hm.defect_eq_zero]
  · intro h x
    rcases eq_or_ne x [] with rfl | hx0
    · rw [← defect_eq_zero_iff, ← repMeasure_deadPoint, ← point_nil]
      exact h []
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
        (fun h' => hx0 (List.length_eq_zero_iff.mp h'))
      rw [← defect_eq_zero_iff, ← repMeasure_point ν x hn]
      exact h x

end CompletedRep
