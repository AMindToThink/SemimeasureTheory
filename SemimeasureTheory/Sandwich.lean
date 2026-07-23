/-
# The mixture sandwich and bounded-ratio inf-absorption

`OpenProblems.InfAbsorption` (Q1) asks whether the pointwise meet of two
positively-weighted mixtures over a fixed countable family `F` is always
dominance-equivalent to a single mixture over `F`.  `CounterexampleInf.lean`
(if present) settles the general question in the negative.  This file
develops the positive side: the *sandwich*

    `mix (w ⊓ v) F ≤ mix w F ⊓ mix v F ≤ mix w F`

always holds pointwise (with constant `1` on the left), and the left
inequality becomes a `DomEquiv` exactly when the weight ratio `w i / (w i ⊓ v i)`
is *bounded* over the index set — a genuinely weaker requirement than `w = v`
or finiteness of the family.

For a *finite* family presented with positive weights, the ratio is
automatically bounded by `C = max_i (w i / (w i ⊓ v i))` (a max of finitely
many finite positive numbers), so finite-family inf-absorption is a special
case of `infAbsorption_of_bounded_ratio` below.  Over an honestly
`ℕ`-indexed presentation there is no such automatic bound: repeated
components can make the ratio `w i / (w i ⊓ v i)` unbounded while
absorption still holds for unrelated reasons (or fails, per the
counterexample) — so the boundedness hypothesis here is the correct, load
bearing generalization, not a technicality to be removed.

Main results:
* `tsum_inf_le_left` / `tsum_inf_le_right` — the weight-meet is subconvex
  whenever `w`, `v` are.
* `mix_inf_weights_le` — the lower sandwich `mix (w ⊓ v) F ≤ mix w F ⊓ mix v F`.
* `inf_mix_le` — the trivial upper sandwich `mix w F ⊓ mix v F ≤ mix w F`.
* `OpenProblems.PosWeights.inf` — `PosWeights` is closed under pointwise `⊓`.
* `infAbsorption_of_bounded_ratio` — **the main theorem**: if
  `w i ≤ C * (w i ⊓ v i)` for a single finite nonzero constant `C` and all
  `i`, then `mix w F ⊓ mix v F` is dominance-equivalent to `mix (w ⊓ v) F`.
  Only the `w`-side bound is needed; the `v`-side inequality is automatic
  from `mix_inf_weights_le` and does not need its own hypothesis.
* `domEquiv_inf_mix_of_bounded_ratio` — repackages the theorem in exactly
  the existential shape of `OpenProblems.InfAbsorption`, witnessing `u = w ⊓ v`.
-/

import SemimeasureTheory.OpenProblems

open scoped ENNReal Classical

namespace Semimeasure

/-! ## Pointwise sandwich -/

/-- The weight-meet has smaller total mass than `w` alone. -/
lemma tsum_inf_le_left (w v : ℕ → ℝ≥0∞) : ∑' i, (w i ⊓ v i) ≤ ∑' i, w i :=
  ENNReal.tsum_le_tsum fun _ => inf_le_left

/-- The weight-meet has smaller total mass than `v` alone. -/
lemma tsum_inf_le_right (w v : ℕ → ℝ≥0∞) : ∑' i, (w i ⊓ v i) ≤ ∑' i, v i :=
  ENNReal.tsum_le_tsum fun _ => inf_le_right

/-- **Lower sandwich.**  The mixture over the pointwise weight-meet is
pointwise `≤` the meet of the two mixtures. -/
lemma mix_inf_weights_le (w v : ℕ → ℝ≥0∞) (F : ℕ → Semimeasure)
    (hw : ∑' i, w i ≤ 1) (hv : ∑' i, v i ≤ 1) (hwv : ∑' i, (w i ⊓ v i) ≤ 1) :
    mix (fun i => w i ⊓ v i) F hwv ≤ mix w F hw ⊓ mix v F hv := by
  intro x
  rw [inf_apply]
  refine le_inf ?_ ?_
  · show ∑' i, (w i ⊓ v i) * F i x ≤ ∑' i, w i * F i x
    exact ENNReal.tsum_le_tsum fun i => mul_le_mul_left inf_le_left _
  · show ∑' i, (w i ⊓ v i) * F i x ≤ ∑' i, v i * F i x
    exact ENNReal.tsum_le_tsum fun i => mul_le_mul_left inf_le_right _

/-- **Upper sandwich** (trivial): the meet of two mixtures is at most either
factor. -/
lemma inf_mix_le (w v : ℕ → ℝ≥0∞) (F : ℕ → Semimeasure)
    (hw : ∑' i, w i ≤ 1) (hv : ∑' i, v i ≤ 1) :
    mix w F hw ⊓ mix v F hv ≤ mix w F hw := by
  intro x
  rw [inf_apply]
  exact inf_le_left

namespace OpenProblems

/-- `PosWeights` is closed under pointwise `⊓`: the sum shrinks (still
subconvex) and positivity survives because `min` of two nonzero `ℝ≥0∞`
values is nonzero. -/
lemma PosWeights.inf {w v : ℕ → ℝ≥0∞} (hw : PosWeights w) (hv : PosWeights v) :
    PosWeights (fun i => w i ⊓ v i) := by
  refine ⟨le_trans (Semimeasure.tsum_inf_le_left w v) hw.1, fun i => ?_⟩
  have hwi : 0 < w i := pos_iff_ne_zero.2 (hw.2 i)
  have hvi : 0 < v i := pos_iff_ne_zero.2 (hv.2 i)
  exact (lt_min hwi hvi).ne'

end OpenProblems

/-! ## The main theorem: bounded-ratio absorption -/

/-- **Bounded-ratio inf-absorption.**  If the weight `w` is uniformly
`C`-dominated by the weight-meet `w ⊓ v` (a single finite nonzero constant
`C` with `w i ≤ C * (w i ⊓ v i)` for every `i`), then the meet of the two
mixtures is dominance-equivalent to the mixture over the weight-meet.

Only the `w`-side bound is assumed; the reverse-direction inequality on the
`v` side is not needed because the argument routes entirely through
`inf_le_left` (bounding the meet of mixtures by `mix w F` alone) before
using `hbound`. -/
theorem infAbsorption_of_bounded_ratio (F : ℕ → Semimeasure) (w v : ℕ → ℝ≥0∞)
    (hw : ∑' i, w i ≤ 1) (hv : ∑' i, v i ≤ 1) (hwv : ∑' i, (w i ⊓ v i) ≤ 1)
    (C : ℝ≥0∞) (hC0 : C ≠ 0) (hCtop : C ≠ ∞)
    (hbound : ∀ i, w i ≤ C * (w i ⊓ v i)) :
    DomEquiv (mix w F hw ⊓ mix v F hv) (mix (fun i => w i ⊓ v i) F hwv) := by
  constructor
  · -- `mix w F ⊓ mix v F` dominates `mix (w ⊓ v) F` (constant `1`).
    exact Dominates.of_le (mix_inf_weights_le w v F hw hv hwv)
  · -- `mix (w ⊓ v) F` dominates `mix w F ⊓ mix v F` (constant `C⁻¹`).
    refine ⟨C⁻¹, ENNReal.inv_ne_zero.2 hCtop, fun x => ?_⟩
    have step1 : C⁻¹ * (mix w F hw ⊓ mix v F hv) x ≤ C⁻¹ * (mix w F hw) x := by
      refine mul_le_mul_right ?_ _
      rw [inf_apply]
      exact inf_le_left
    have step2 : C⁻¹ * (mix w F hw) x
        ≤ C⁻¹ * ∑' i, (C * (w i ⊓ v i)) * F i x := by
      refine mul_le_mul_right ?_ _
      show ∑' i, w i * F i x ≤ ∑' i, (C * (w i ⊓ v i)) * F i x
      exact ENNReal.tsum_le_tsum fun i => mul_le_mul_left (hbound i) _
    have step3 : (∑' i, (C * (w i ⊓ v i)) * F i x) = C * ∑' i, (w i ⊓ v i) * F i x := by
      rw [← ENNReal.tsum_mul_left]
      congr 1
      funext i
      ring
    have step4 : C⁻¹ * (C * ∑' i, (w i ⊓ v i) * F i x) = ∑' i, (w i ⊓ v i) * F i x := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hC0 hCtop, one_mul]
    calc C⁻¹ * (mix w F hw ⊓ mix v F hv) x
        ≤ C⁻¹ * (mix w F hw) x := step1
      _ ≤ C⁻¹ * ∑' i, (C * (w i ⊓ v i)) * F i x := step2
      _ = C⁻¹ * (C * ∑' i, (w i ⊓ v i) * F i x) := by rw [step3]
      _ = ∑' i, (w i ⊓ v i) * F i x := step4
      _ = mix (fun i => w i ⊓ v i) F hwv x := rfl

/-- Repackaging of `infAbsorption_of_bounded_ratio` in the exact existential
shape of `OpenProblems.InfAbsorption`: under the bounded-ratio hypothesis,
the absorption conclusion holds for this particular `(F, w, v)`, witnessed
by `u = w ⊓ v`. -/
theorem domEquiv_inf_mix_of_bounded_ratio (F : ℕ → Semimeasure) (w v : ℕ → ℝ≥0∞)
    (hw : OpenProblems.PosWeights w) (hv : OpenProblems.PosWeights v)
    (C : ℝ≥0∞) (hC0 : C ≠ 0) (hCtop : C ≠ ∞)
    (hbound : ∀ i, w i ≤ C * (w i ⊓ v i)) :
    ∃ (u : ℕ → ℝ≥0∞) (hu : OpenProblems.PosWeights u),
      DomEquiv (mix w F hw.1 ⊓ mix v F hv.1) (mix u F hu.1) := by
  have hwv : OpenProblems.PosWeights (fun i => w i ⊓ v i) := hw.inf hv
  exact ⟨fun i => w i ⊓ v i, hwv,
    infAbsorption_of_bounded_ratio F w v hw.1 hv.1 hwv.1 C hC0 hCtop hbound⟩

/-! ## Finite-range inf-absorption: no ratio hypothesis needed

`infAbsorption_of_bounded_ratio` needs a uniform bound on the weight ratio
`w i / (w i ⊓ v i)`.  When the family `F` has only *finitely many distinct*
values in its range — even though it may still be indexed redundantly over
all of `ℕ`, with arbitrarily large (even infinite) fibers over each value —
no ratio hypothesis is needed at all, for *any* positive weights `w`, `v`.

The idea: group the weights by fiber.  `W G := Σ_{i : F i = G} w i` and
`V G` likewise are the fiber masses; there are only finitely many of them
(one per element of the finite range), so the max ratio
`C := Σ_G (W G / (W G ⊓ V G))` over this *finite* index set is automatically
finite and nonzero — exactly `infAbsorption_of_bounded_ratio`'s hypothesis,
but now derived rather than assumed.  The witness mixture redistributes
each fiber's mass to exactly the fiber-wise weight-meet.

Throughout, fiber masses are computed as `ℕ`-indexed indicator `tsum`s
(`fiberWeight`) — deliberately never as a `tsum` over a subtype of the
fiber — so the whole construction stays inside the existing `tsum`/`ℝ≥0∞`
API together with one finite-`Finset` regrouping identity.

Main results:
* `fiberWeight F a G` — the `a`-weighted mass of the fiber `F ⁻¹' {G}`.
* `tsum_mul_eq_sum_fiberWeight` / `mix_eq_sum_fiberWeight` /
  `tsum_eq_sum_fiberWeight` — the regrouping identity: an `ℕ`-indexed sum
  against `F` collapses to a finite sum over the range, weighted by fiber
  masses.
* `infAbsorption_of_finite_range` — **the main theorem**: for `F` with
  finite range and *any* positive weights `w`, `v` (no ratio hypothesis),
  `mix w F ⊓ mix v F` is dominance-equivalent to a mixture over `F`. -/

section FiniteRange

/-- The `a`-weighted mass of the fiber `F ⁻¹' {G}`, computed as an
indicator `tsum` over `ℕ` — deliberately never a `tsum` over a subtype of
the fiber, so no summability/decidability issues about the fiber itself
ever arise. -/
noncomputable def fiberWeight (F : ℕ → Semimeasure) (a : ℕ → ℝ≥0∞) (G : Semimeasure) : ℝ≥0∞ :=
  ∑' i, if F i = G then a i else 0

/-- A fiber's mass is at most the total mass. -/
lemma fiberWeight_le_tsum (F : ℕ → Semimeasure) (a : ℕ → ℝ≥0∞) (G : Semimeasure) :
    fiberWeight F a G ≤ ∑' i, a i := by
  refine ENNReal.tsum_le_tsum fun i => ?_
  split_ifs
  · exact le_rfl
  · exact zero_le

/-- If every weight is nonzero, so is the mass of every *occupied* fiber
(a fiber that actually appears in the range of `F`). -/
lemma fiberWeight_ne_zero {F : ℕ → Semimeasure} {a : ℕ → ℝ≥0∞} (ha : ∀ i, a i ≠ 0)
    {G : Semimeasure} (hG : G ∈ Set.range F) : fiberWeight F a G ≠ 0 := by
  obtain ⟨i, hi⟩ := hG
  have hle : a i ≤ fiberWeight F a G := by
    show a i ≤ ∑' j, if F j = G then a j else 0
    have h := ENNReal.le_tsum (f := fun j => if F j = G then a j else 0) i
    simpa [hi] using h
  exact (lt_of_lt_of_le (pos_iff_ne_zero.2 (ha i)) hle).ne'

/-- Fiber mass is linear: it commutes with a constant multiple. -/
lemma fiberWeight_const_mul (F : ℕ → Semimeasure) (G : Semimeasure) (c : ℝ≥0∞)
    (p : ℕ → ℝ≥0∞) :
    fiberWeight F (fun i => c * p i) G = c * fiberWeight F p G := by
  show (∑' i, if F i = G then c * p i else 0) = c * ∑' i, if F i = G then p i else 0
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  exact (mul_ite_zero (F i = G) c (p i)).symm

/-- Fiber mass is linear: it commutes with pointwise sums of weights. -/
lemma fiberWeight_add (F : ℕ → Semimeasure) (G : Semimeasure) (p q : ℕ → ℝ≥0∞) :
    fiberWeight F (fun i => p i + q i) G = fiberWeight F p G + fiberWeight F q G := by
  show (∑' i, if F i = G then p i + q i else 0)
      = (∑' i, if F i = G then p i else 0) + ∑' i, if F i = G then q i else 0
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun i => ?_
  split_ifs <;> simp

/-- **The regrouping identity.**  An `ℕ`-indexed sum against `c ∘ F`
collapses to a finite sum over the (finite) range of `F`, weighted by fiber
masses.  Proved purely with `ℕ`-indexed indicator `tsum`s: for each `i` the
inner `Finset.sum` over the range has exactly one nonzero term (the fiber
`F i` belongs to), then `tsum` and `Finset.sum` are swapped (always valid in
`ℝ≥0∞`, where every family is summable), and the constant `c G` is factored
out of each fiber's `tsum`. -/
lemma tsum_mul_eq_sum_fiberWeight {F : ℕ → Semimeasure} (hF : (Set.range F).Finite)
    (a : ℕ → ℝ≥0∞) (c : Semimeasure → ℝ≥0∞) :
    ∑' i, a i * c (F i) = ∑ G ∈ hF.toFinset, fiberWeight F a G * c G := by
  have hmem : ∀ i, F i ∈ hF.toFinset := fun i => hF.mem_toFinset.2 (Set.mem_range_self i)
  have hterm : ∀ i, a i * c (F i)
      = ∑ G ∈ hF.toFinset, (if F i = G then a i else 0) * c G := by
    intro i
    rw [show (∑ G ∈ hF.toFinset, (if F i = G then a i else 0) * c G)
          = ∑ G ∈ hF.toFinset, (if F i = G then a i * c G else 0) from
        Finset.sum_congr rfl fun G _ => ite_zero_mul (F i = G) (a i) (c G),
      Finset.sum_ite_eq_of_mem hF.toFinset (F i) (fun G => a i * c G) (hmem i)]
  calc ∑' i, a i * c (F i)
      = ∑' i, ∑ G ∈ hF.toFinset, (if F i = G then a i else 0) * c G := tsum_congr hterm
    _ = ∑ G ∈ hF.toFinset, ∑' i, (if F i = G then a i else 0) * c G :=
        Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ = ∑ G ∈ hF.toFinset, (∑' i, if F i = G then a i else 0) * c G :=
        Finset.sum_congr rfl fun G _ => ENNReal.tsum_mul_right
    _ = ∑ G ∈ hF.toFinset, fiberWeight F a G * c G := rfl

/-- The regrouping identity, specialized to evaluate a `mix` at a point. -/
lemma mix_eq_sum_fiberWeight {F : ℕ → Semimeasure} (hF : (Set.range F).Finite)
    (a : ℕ → ℝ≥0∞) (ha : ∑' i, a i ≤ 1) (x : List Bool) :
    mix a F ha x = ∑ G ∈ hF.toFinset, fiberWeight F a G * G x := by
  show ∑' i, a i * F i x = ∑ G ∈ hF.toFinset, fiberWeight F a G * G x
  exact tsum_mul_eq_sum_fiberWeight hF a (fun G => G x)

/-- The regrouping identity, specialized to the total weight (`c` constant
`1`): the total weight is the sum of the fiber masses. -/
lemma tsum_eq_sum_fiberWeight {F : ℕ → Semimeasure} (hF : (Set.range F).Finite)
    (a : ℕ → ℝ≥0∞) : ∑' i, a i = ∑ G ∈ hF.toFinset, fiberWeight F a G := by
  simpa using tsum_mul_eq_sum_fiberWeight hF a (fun _ => 1)

/-- **Finite-range inf-absorption.**  If `F` has only finitely many distinct
values (though possibly indexed redundantly over all of `ℕ`, with
arbitrarily large fibers), absorption holds for *every* pair of positive
weights `w`, `v` — no ratio bound is needed, unlike
`infAbsorption_of_bounded_ratio`.  The witness weight
`u i := (W_{F i} ⊓ V_{F i}) / (W_{F i} + V_{F i}) · (w i + v i)`, where
`W_G`, `V_G` are the fiber masses of `w`, `v`, exactly redistributes each
fiber's total mass `w`-and-`v`-combined to the fiber-wise weight-meet
`W_G ⊓ V_G`; the bounded-ratio argument is then run once, at the level of
the finitely many fibers, with `C := Σ_G (W_G / (W_G ⊓ V_G))`. -/
theorem infAbsorption_of_finite_range (F : ℕ → Semimeasure) (hF : (Set.range F).Finite)
    (w v : ℕ → ℝ≥0∞) (hw : OpenProblems.PosWeights w) (hv : OpenProblems.PosWeights v) :
    ∃ (u : ℕ → ℝ≥0∞) (hu : OpenProblems.PosWeights u),
      DomEquiv (mix w F hw.1 ⊓ mix v F hv.1) (mix u F hu.1) := by
  have hw1 : ∑' i, w i ≤ 1 := hw.1
  have hv1 : ∑' i, v i ≤ 1 := hv.1
  set s := hF.toFinset with hs_def
  set W : Semimeasure → ℝ≥0∞ := fiberWeight F w with hW_def
  set V : Semimeasure → ℝ≥0∞ := fiberWeight F v with hV_def
  have hWmem : ∀ G ∈ s, W G ≠ 0 := fun G hG => fiberWeight_ne_zero hw.2 (hF.mem_toFinset.1 hG)
  have hVmem : ∀ G ∈ s, V G ≠ 0 := fun G hG => fiberWeight_ne_zero hv.2 (hF.mem_toFinset.1 hG)
  have hWle1 : ∀ G, W G ≤ 1 := fun G => le_trans (fiberWeight_le_tsum F w G) hw1
  have hVle1 : ∀ G, V G ≤ 1 := fun G => le_trans (fiberWeight_le_tsum F v G) hv1
  have hWtop : ∀ G, W G ≠ ∞ := fun G => ne_top_of_le_ne_top ENNReal.one_ne_top (hWle1 G)
  have hVtop : ∀ G, V G ≠ ∞ := fun G => ne_top_of_le_ne_top ENNReal.one_ne_top (hVle1 G)
  have hWVmem : ∀ G ∈ s, W G ⊓ V G ≠ 0 := fun G hG =>
    (lt_min (pos_iff_ne_zero.2 (hWmem G hG)) (pos_iff_ne_zero.2 (hVmem G hG))).ne'
  have hWVtop : ∀ G, W G ⊓ V G ≠ ∞ := fun G => ne_top_of_le_ne_top (hWtop G) inf_le_left
  -- the per-fiber ratio and the aggregate (finite, nonzero) constant `C`.
  set ratio : Semimeasure → ℝ≥0∞ := fun G => W G / (W G ⊓ V G) with hratio_def
  set C : ℝ≥0∞ := ∑ G ∈ s, ratio G with hC_def
  have hratio_ne_top : ∀ G ∈ s, ratio G ≠ ∞ := fun G hG =>
    ENNReal.div_ne_top (hWtop G) (hWVmem G hG)
  have hCtop : C ≠ ∞ := ENNReal.sum_ne_top.2 hratio_ne_top
  have hsne : s.Nonempty := hF.toFinset_nonempty.2 ⟨F 0, Set.mem_range_self 0⟩
  obtain ⟨G0, hG0⟩ := hsne
  have hratioG0_pos : 0 < ratio G0 := ENNReal.div_pos (hWmem G0 hG0) (hWVtop G0)
  have hC0 : C ≠ 0 :=
    (lt_of_lt_of_le hratioG0_pos (Finset.single_le_sum (fun G _ => zero_le) hG0)).ne'
  have hratio_mul : ∀ G ∈ s, W G = ratio G * (W G ⊓ V G) := fun G hG =>
    (ENNReal.div_mul_cancel (hWVmem G hG) (hWVtop G)).symm
  -- the bounded-ratio argument, run once over the finite fiber set `s`
  -- (a `Finset.sum` version, no `tsum` needed at this level).
  have hFinsetBound : ∀ x : List Bool,
      ∑ G ∈ s, W G * G x ≤ C * ∑ G ∈ s, (W G ⊓ V G) * G x := by
    intro x
    calc ∑ G ∈ s, W G * G x
        = ∑ G ∈ s, ratio G * (W G ⊓ V G) * G x :=
          Finset.sum_congr rfl fun G hG => congrArg (· * G x) (hratio_mul G hG)
      _ ≤ ∑ G ∈ s, C * ((W G ⊓ V G) * G x) := by
          refine Finset.sum_le_sum fun G hG => ?_
          rw [mul_assoc]
          exact mul_le_mul_left (Finset.single_le_sum (fun G' _ => zero_le) hG) _
      _ = C * ∑ G ∈ s, (W G ⊓ V G) * G x := (Finset.mul_sum _ _ _).symm
  -- the witness weight: redistribute each fiber's `(w + v)`-mass to the
  -- fiber-wise weight-meet `W G ⊓ V G`.
  set u : ℕ → ℝ≥0∞ := fun i => (W (F i) ⊓ V (F i)) / (W (F i) + V (F i)) * (w i + v i)
    with hu_def
  have hu_apply : ∀ i, u i = (W (F i) ⊓ V (F i)) / (W (F i) + V (F i)) * (w i + v i) :=
    fun _ => rfl
  have hWVne : ∀ G ∈ s, W G + V G ≠ 0 := fun G hG hz =>
    hWmem G hG (le_antisymm (hz ▸ (le_self_add : W G ≤ W G + V G)) zero_le)
  have hWVne_top : ∀ G, W G + V G ≠ ∞ := fun G => ENNReal.add_ne_top.2 ⟨hWtop G, hVtop G⟩
  have hfiberU : ∀ G ∈ s, fiberWeight F u G = W G ⊓ V G := by
    intro G hG
    have step : fiberWeight F u G
        = fiberWeight F (fun i => (W G ⊓ V G) / (W G + V G) * (w i + v i)) G := by
      show (∑' i, if F i = G then u i else 0)
          = ∑' i, if F i = G then (W G ⊓ V G) / (W G + V G) * (w i + v i) else 0
      refine tsum_congr fun i => ?_
      by_cases h : F i = G
      · rw [if_pos h, if_pos h, hu_apply i, h]
      · rw [if_neg h, if_neg h]
    rw [step, fiberWeight_const_mul, fiberWeight_add, ← hW_def, ← hV_def]
    exact ENNReal.div_mul_cancel (hWVne G hG) (hWVne_top G)
  -- `u` has positive, subconvex weights.
  have hu_ne_zero : ∀ i, u i ≠ 0 := by
    intro i
    have hFi : F i ∈ s := hF.mem_toFinset.2 (Set.mem_range_self i)
    have h1 : (W (F i) ⊓ V (F i)) / (W (F i) + V (F i)) ≠ 0 :=
      (ENNReal.div_pos (hWVmem (F i) hFi) (hWVne_top (F i))).ne'
    have h2 : w i + v i ≠ 0 := fun hz =>
      hw.2 i (le_antisymm (hz ▸ (le_self_add : w i ≤ w i + v i)) zero_le)
    rw [hu_apply i]
    exact mul_ne_zero h1 h2
  have hu_sum : ∑' i, u i ≤ 1 := by
    calc ∑' i, u i = ∑ G ∈ s, fiberWeight F u G := tsum_eq_sum_fiberWeight hF u
      _ = ∑ G ∈ s, (W G ⊓ V G) := Finset.sum_congr rfl hfiberU
      _ ≤ ∑ G ∈ s, W G := Finset.sum_le_sum fun G _ => inf_le_left
      _ = ∑' i, w i := (tsum_eq_sum_fiberWeight hF w).symm
      _ ≤ 1 := hw1
  have hu : OpenProblems.PosWeights u := ⟨hu_sum, hu_ne_zero⟩
  -- both `mix w F` and `mix v F` collapse to the finite fiber sum, and so
  -- does `mix u F` (using `hfiberU` to identify `u`'s fiber mass with
  -- `W G ⊓ V G`); every remaining step is a `Finset.sum` computation.
  have hmixw : ∀ x, mix w F hw1 x = ∑ G ∈ s, W G * G x := mix_eq_sum_fiberWeight hF w hw1
  have hmixv : ∀ x, mix v F hv1 x = ∑ G ∈ s, V G * G x := mix_eq_sum_fiberWeight hF v hv1
  have hmixu : ∀ x, mix u F hu_sum x = ∑ G ∈ s, (W G ⊓ V G) * G x := fun x =>
    (mix_eq_sum_fiberWeight hF u hu_sum x).trans
      (Finset.sum_congr rfl fun G hG => congrArg (· * G x) (hfiberU G hG))
  refine ⟨u, hu, ?_, ?_⟩
  · -- `mix w F ⊓ mix v F` dominates `mix u F` (constant `1`): pointwise,
    -- `mix u F ≤ mix w F` and `mix u F ≤ mix v F` since `W G ⊓ V G ≤ W G, V G`.
    refine ⟨1, one_ne_zero, fun x => ?_⟩
    rw [one_mul]
    show mix u F hu_sum x ≤ (mix w F hw.1 ⊓ mix v F hv.1) x
    rw [inf_apply]
    refine le_inf ?_ ?_
    · calc mix u F hu_sum x
          = ∑ G ∈ s, (W G ⊓ V G) * G x := hmixu x
        _ ≤ ∑ G ∈ s, W G * G x := Finset.sum_le_sum fun G _ => mul_le_mul_left inf_le_left _
        _ = mix w F hw1 x := (hmixw x).symm
    · calc mix u F hu_sum x
          = ∑ G ∈ s, (W G ⊓ V G) * G x := hmixu x
        _ ≤ ∑ G ∈ s, V G * G x := Finset.sum_le_sum fun G _ => mul_le_mul_left inf_le_right _
        _ = mix v F hv1 x := (hmixv x).symm
  · -- `mix u F` dominates `mix w F ⊓ mix v F` (constant `C⁻¹`).
    refine ⟨C⁻¹, ENNReal.inv_ne_zero.2 hCtop, fun x => ?_⟩
    show C⁻¹ * (mix w F hw1 ⊓ mix v F hv1) x ≤ mix u F hu_sum x
    have step1 : C⁻¹ * (mix w F hw1 ⊓ mix v F hv1) x ≤ C⁻¹ * mix w F hw1 x := by
      refine mul_le_mul_right ?_ _
      rw [inf_apply]
      exact inf_le_left
    have step2 : C⁻¹ * mix w F hw1 x ≤ C⁻¹ * (C * ∑ G ∈ s, (W G ⊓ V G) * G x) := by
      refine mul_le_mul_right ?_ _
      rw [hmixw x]
      exact hFinsetBound x
    have step3 : C⁻¹ * (C * ∑ G ∈ s, (W G ⊓ V G) * G x) = ∑ G ∈ s, (W G ⊓ V G) * G x := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hC0 hCtop, one_mul]
    calc C⁻¹ * (mix w F hw1 ⊓ mix v F hv1) x
        ≤ C⁻¹ * mix w F hw1 x := step1
      _ ≤ C⁻¹ * (C * ∑ G ∈ s, (W G ⊓ V G) * G x) := step2
      _ = ∑ G ∈ s, (W G ⊓ V G) * G x := step3
      _ = mix u F hu_sum x := (hmixu x).symm

end FiniteRange

end Semimeasure
