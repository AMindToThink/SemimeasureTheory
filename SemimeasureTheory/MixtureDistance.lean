/-
# Predictive distance between two dominant predictors

Exercise 3.11.10 [C23] of Hutter–Quarel–Catt 2024 ("Predictive difference
between universal mixtures"): the cumulative μ-expected squared difference
between the predictions of two universal mixtures `ξ_w`, `ξ_{w'}` is
bounded by `2(ln w_μ⁻¹ + ln w'_μ⁻¹)`.

Here in the general dominance form: any two semimeasures dominating `μ`
with constants `c₁`, `c₂` predict within cumulative squared distance
`2(ln(1/c₁) + ln(1/c₂))` of *each other* — universal predictors agree
asymptotically, no matter which universal predictor you pick.  Proof:
`(u − v)² ≤ 2(u − w)² + 2(w − v)²` plus two applications of the finitary
completeness bound.
-/

import SemimeasureTheory.SolomonoffBound

namespace SolomonoffBound

variable {μ ρ₁ ρ₂ : List Bool → ℝ} {c₁ c₂ : ℝ}

/-- The μ-weighted squared predictive difference between `ρ₁` and `ρ₂`
at `x`. -/
noncomputable def sqDiff (μ ρ₁ ρ₂ : List Bool → ℝ) (x : List Bool) : ℝ :=
  μ x * ((ρ₁ (false :: x) / ρ₁ x - ρ₂ (false :: x) / ρ₂ x) ^ 2
    + (ρ₁ (true :: x) / ρ₁ x - ρ₂ (true :: x) / ρ₂ x) ^ 2)

lemma sqDiff_le (hμ0 : ∀ x, 0 ≤ μ x) (x : List Bool) :
    sqDiff μ ρ₁ ρ₂ x ≤ 2 * sqErr μ ρ₁ x + 2 * sqErr μ ρ₂ x := by
  have key : ∀ u v w : ℝ, (u - v) ^ 2 ≤ 2 * (w - u) ^ 2 + 2 * (w - v) ^ 2 :=
    fun u v w => by nlinarith [sq_nonneg (2 * w - u - v)]
  have h := hμ0 x
  unfold sqDiff sqErr
  nlinarith [key (ρ₁ (false :: x) / ρ₁ x) (ρ₂ (false :: x) / ρ₂ x)
      (μ (false :: x) / μ x),
    key (ρ₁ (true :: x) / ρ₁ x) (ρ₂ (true :: x) / ρ₂ x)
      (μ (true :: x) / μ x),
    mul_le_mul_of_nonneg_left (key (ρ₁ (false :: x) / ρ₁ x)
      (ρ₂ (false :: x) / ρ₂ x) (μ (false :: x) / μ x)) h,
    mul_le_mul_of_nonneg_left (key (ρ₁ (true :: x) / ρ₁ x)
      (ρ₂ (true :: x) / ρ₂ x) (μ (true :: x) / μ x)) h]

/-- **Predictive agreement of dominant predictors** (general form of
Ex. 3.11.10 [C23], Hutter–Quarel–Catt 2024): two semimeasures dominating
the environment `μ` with constants `c₁`, `c₂` make cumulative squared
predictive difference at most `2(ln(1/c₁) + ln(1/c₂))`. -/
theorem mixture_distance_bound
    (hμ0 : ∀ x, 0 ≤ μ x)
    (hμadd : ∀ x, μ (false :: x) + μ (true :: x) = μ x)
    (hμroot : μ [] = 1)
    (hρ₁0 : ∀ x, 0 ≤ ρ₁ x)
    (hρ₁super : ∀ x, ρ₁ (false :: x) + ρ₁ (true :: x) ≤ ρ₁ x)
    (hρ₁root : ρ₁ [] ≤ 1)
    (hρ₂0 : ∀ x, 0 ≤ ρ₂ x)
    (hρ₂super : ∀ x, ρ₂ (false :: x) + ρ₂ (true :: x) ≤ ρ₂ x)
    (hρ₂root : ρ₂ [] ≤ 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hdom₁ : ∀ x, c₁ * μ x ≤ ρ₁ x)
    (hdom₂ : ∀ x, c₂ * μ x ≤ ρ₂ x) (n : ℕ) :
    ∑ t ∈ Finset.range n, rsum t (sqDiff μ ρ₁ ρ₂)
      ≤ 2 * (Real.log (1 / c₁) + Real.log (1 / c₂)) := by
  have h₁ : ∑ t ∈ Finset.range n, rsum t (sqErr μ ρ₁) ≤ Real.log (1 / c₁) :=
    solomonoff_bound hμ0 hμadd hμroot hρ₁0 hρ₁super hρ₁root hc₁ hdom₁ n
  have h₂ : ∑ t ∈ Finset.range n, rsum t (sqErr μ ρ₂) ≤ Real.log (1 / c₂) :=
    solomonoff_bound hμ0 hμadd hμroot hρ₂0 hρ₂super hρ₂root hc₂ hdom₂ n
  calc ∑ t ∈ Finset.range n, rsum t (sqDiff μ ρ₁ ρ₂)
      ≤ ∑ t ∈ Finset.range n, rsum t
          (fun x => 2 * sqErr μ ρ₁ x + 2 * sqErr μ ρ₂ x) :=
        Finset.sum_le_sum fun t _ => rsum_mono t (sqDiff_le hμ0)
    _ = 2 * (∑ t ∈ Finset.range n, rsum t (sqErr μ ρ₁))
        + 2 * (∑ t ∈ Finset.range n, rsum t (sqErr μ ρ₂)) := by
        have : ∀ t, rsum t (fun x => 2 * sqErr μ ρ₁ x + 2 * sqErr μ ρ₂ x)
            = 2 * rsum t (sqErr μ ρ₁) + 2 * rsum t (sqErr μ ρ₂) := by
          intro t
          rw [rsum_add]
          congr 1
          · rw [show (fun x => 2 * sqErr μ ρ₁ x) = fun x => sqErr μ ρ₁ x * 2 by
              funext x; ring, rsum_mul_const]; ring
          · rw [show (fun x => 2 * sqErr μ ρ₂ x) = fun x => sqErr μ ρ₂ x * 2 by
              funext x; ring, rsum_mul_const]; ring
        rw [Finset.sum_congr rfl fun t _ => this t, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * Real.log (1 / c₁) + 2 * Real.log (1 / c₂) := by
        have := h₁; have := h₂; nlinarith
    _ = 2 * (Real.log (1 / c₁) + Real.log (1 / c₂)) := by ring

end SolomonoffBound
