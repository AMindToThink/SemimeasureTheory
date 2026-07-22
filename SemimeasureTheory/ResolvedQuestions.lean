/-
# Resolved questions

Answers, found and machine-checked during this development, to questions
posed in `OpenProblems.lean`.

**Q2 is FALSE**: Solomonoff normalization is *not* monotone with respect
to multiplicative dominance.

Counterexample: let `geoPath` put mass `4^{-n}` on the length-`n`
all-zeros string and `0` elsewhere, and let `λ` be the uniform measure.
Then `λ ≥ geoPath` pointwise (so `λ` dominates with constant 1), but:
* `normalize λ = λ` (normalization fixes measures), while
* `normalize geoPath` is the *Dirac measure on `0^ω`* — conditioning on
  immortality inflates a vanishing but internally-confident path into
  certainty — and no constant `c > 0` satisfies `c · 1 ≤ 2^{-n}` for all
  `n`.

Moral: normalization can move a predictor *out* of the dominance cone of
its normalizer.  Dominance statements about `M` do not automatically
transfer to `M_norm` — which is exactly why Hutter's Problem 2.7 (error
bounds for `M_norm`) has independent content, and why the
Lattimore–Hutter–Gavane separation (`M_norm` predicts bits `M` cannot) is
possible at all.
-/

import SemimeasureTheory.OpenProblems
import SemimeasureTheory.Examples

open scoped ENNReal

namespace Semimeasure.OpenProblems

/-- `AllFalse x`: every bit of `x` is `false` (the all-zeros string). -/
def AllFalse (x : List Bool) : Prop := ∀ b ∈ x, b = false

instance : DecidablePred AllFalse := fun x =>
  inferInstanceAs (Decidable (∀ b ∈ x, b = false))

lemma allFalse_nil : AllFalse [] := by intro b hb; cases hb

lemma allFalse_cons_false {x : List Bool} (h : AllFalse x) :
    AllFalse (false :: x) := by
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · rfl
  · exact h b hb

lemma not_allFalse_cons_true (x : List Bool) : ¬ AllFalse (true :: x) :=
  fun h => by simpa using h true (by simp)

lemma allFalse_of_cons {b : Bool} {x : List Bool} (h : AllFalse (b :: x)) :
    AllFalse x := fun c hc => h c (List.mem_cons_of_mem b hc)

lemma quarter_le_one : (4 : ℝ≥0∞)⁻¹ ≤ 1 := by
  rw [ENNReal.inv_le_one]
  exact one_le_two.trans (by norm_num)

/-- The geometric path semimeasure: mass `4^{-n}` on the all-zeros string
of each length `n`, nothing anywhere else. -/
noncomputable def geoPath : Semimeasure where
  toFun x := if AllFalse x then (4 : ℝ≥0∞)⁻¹ ^ x.length else 0
  root_le_one' := by simp [allFalse_nil]
  superadditive' := by
    intro x
    by_cases h : AllFalse x
    · rw [if_pos (allFalse_cons_false h), if_neg (not_allFalse_cons_true x),
        if_pos h, add_zero, List.length_cons, pow_succ]
      calc (4 : ℝ≥0∞)⁻¹ ^ x.length * 4⁻¹
          ≤ 4⁻¹ ^ x.length * 1 := mul_le_mul_left' quarter_le_one _
        _ = 4⁻¹ ^ x.length := mul_one _
    · have hf : ¬ AllFalse (false :: x) := fun hc => h (allFalse_of_cons hc)
      have ht : ¬ AllFalse (true :: x) := not_allFalse_cons_true x
      rw [if_neg hf, if_neg ht, if_neg h, add_zero]

@[simp] lemma geoPath_apply (x : List Bool) :
    geoPath x = if AllFalse x then (4 : ℝ≥0∞)⁻¹ ^ x.length else 0 := rfl

lemma allFalse_replicate (n : ℕ) : AllFalse (List.replicate n false) :=
  fun _ hb => (List.eq_of_mem_replicate hb)

/-- The uniform measure gives every length-`n` string mass `2^{-n}`. -/
lemma uniform_apply (x : List Bool) :
    Examples.uniform x = (2 : ℝ≥0∞)⁻¹ ^ x.length := by
  induction x with
  | nil =>
    show Examples.bernoulliFun 2⁻¹ [] = 2⁻¹ ^ ([] : List Bool).length
    rw [List.length_nil, pow_zero]
    rfl
  | cons b x ih =>
    show Examples.bernoulliFun 2⁻¹ x * (if b then 2⁻¹ else 1 - 2⁻¹)
      = 2⁻¹ ^ (b :: x).length
    have hif : (if b then (2 : ℝ≥0∞)⁻¹ else 1 - 2⁻¹) = 2⁻¹ := by
      cases b <;> simp [ENNReal.one_sub_inv_two]
    rw [hif, List.length_cons, pow_succ, ← ih]
    rfl

/-- The uniform measure pointwise dominates `geoPath` (constant 1). -/
lemma geoPath_le_uniform : ∀ x, geoPath x ≤ Examples.uniform x := by
  intro x
  rw [uniform_apply, geoPath_apply]
  by_cases h : AllFalse x
  · rw [if_pos h]
    refine pow_le_pow_left' ?_ x.length
    rw [ENNReal.inv_le_inv]
    norm_num
  · rw [if_neg h]
    exact bot_le

/-- Along the all-zeros path, `normalize geoPath` has mass `1` at every
depth: conditioning on immortality turns the leaking-but-confident path
into certainty. -/
lemma normalize_geoPath_replicate (n : ℕ) :
    normalize geoPath (List.replicate n false) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlen : (List.replicate n false).length = n := List.length_replicate
    have hf : geoPath (false :: List.replicate n false) = 4⁻¹ ^ (n + 1) := by
      rw [geoPath_apply,
        if_pos (allFalse_cons_false (allFalse_replicate n)),
        List.length_cons, hlen]
    have ht : geoPath (true :: List.replicate n false) = 0 := by
      rw [geoPath_apply, if_neg (not_allFalse_cons_true _)]
    have hS : succMass geoPath (List.replicate n false) = 4⁻¹ ^ (n + 1) := by
      rw [succMass_def, hf, ht, add_zero]
    rw [List.replicate_succ, normalize_cons, ih, one_mul, hS, hf]
    exact ENNReal.div_self (pow_ne_zero _ (by simp))
      (ENNReal.pow_ne_top (by simp))

/-- **Q2 resolved: normalization is not dominance-monotone.** -/
theorem not_normalizeMonotone : ¬ NormalizeMonotone := by
  intro h
  have hmono := h geoPath Examples.uniform
    (Dominates.of_le geoPath_le_uniform)
  have huni : IsMeasure Examples.uniform := Examples.bernoulli_isMeasure _ _
  rw [normalize_eq_self Examples.uniform huni rfl] at hmono
  obtain ⟨c, hc0, hdom⟩ := hmono
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt hc0
  have hbound := hdom (List.replicate n false)
  rw [normalize_geoPath_replicate, mul_one, uniform_apply,
    List.length_replicate] at hbound
  exact absurd (lt_of_le_of_lt hbound hn) (lt_irrefl _)

end Semimeasure.OpenProblems
