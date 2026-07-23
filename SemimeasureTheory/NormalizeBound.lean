/-
# Completeness bounds survive normalization and meets

Corollaries of the capstone `solomonoff_bound_of_dominates`, exploiting two
structural facts:

* `le_normalize` — Solomonoff normalization dominates its argument with
  constant `1`, so dominance hypotheses transfer to `normalize ρ`
  *verbatim*.  Consequence: the finitary completeness bound for `M` holds
  word-for-word for `M_norm` with the same constant.  (Hutter's Problem 2.7
  asks for *lower* bounds on `M_norm`; this records that the classical
  *upper* bound is inherited for free — and, per `not_normalizeMonotone`,
  the converse transfer fails: bounds about `normalize ρ` do NOT descend.)
* `Dominates.inf` — the meet of two dominators dominates, so the
  completeness bound holds for the *consensus predictor*
  `normalize (ρ₁ ⊓ ρ₂)`, the object whose halting defect is exactly the
  models' total-variation disagreement (`two_mul_tsum_defect_inf_eq_tv`).
-/

import SemimeasureTheory.RealBridge
import SemimeasureTheory.Normalization

open scoped ENNReal

namespace Semimeasure

/-- Normalization preserves multiplicative dominance of the normalizee:
`normalize ρ` dominates everything `ρ` dominates (same constant). -/
lemma Dominates.normalize_left {ρ ν : Semimeasure} (h : Dominates ρ ν) :
    Dominates (normalize ρ) ν :=
  (Dominates.of_le (le_normalize ρ)).trans h

/-- **The completeness bound survives normalization.**  If `ρ ≽ μ` then the
cumulative squared prediction error of `normalize ρ` against the measure
`μ` obeys the same `log (1/c)` bound as `ρ` itself. -/
theorem solomonoff_bound_normalize (μ ρ : Semimeasure)
    (hμ : IsMeasure μ) (hroot : μ [] = 1) (hdom : Dominates ρ μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      ∑ t ∈ Finset.range n, SolomonoffBound.rsum t (fun x =>
        μ.toRealFun x
          * ((μ.toRealFun (false :: x) / μ.toRealFun x
              - (normalize ρ).toRealFun (false :: x) / (normalize ρ).toRealFun x) ^ 2
           + (μ.toRealFun (true :: x) / μ.toRealFun x
              - (normalize ρ).toRealFun (true :: x) / (normalize ρ).toRealFun x) ^ 2))
      ≤ Real.log (1 / c) :=
  solomonoff_bound_of_dominates μ (normalize ρ) hμ hroot hdom.normalize_left

/-- **The completeness bound holds for the meet of two dominators.** -/
theorem solomonoff_bound_inf (μ ρ₁ ρ₂ : Semimeasure)
    (hμ : IsMeasure μ) (hroot : μ [] = 1)
    (h₁ : Dominates ρ₁ μ) (h₂ : Dominates ρ₂ μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      ∑ t ∈ Finset.range n, SolomonoffBound.rsum t (fun x =>
        μ.toRealFun x
          * ((μ.toRealFun (false :: x) / μ.toRealFun x
              - (ρ₁ ⊓ ρ₂).toRealFun (false :: x) / (ρ₁ ⊓ ρ₂).toRealFun x) ^ 2
           + (μ.toRealFun (true :: x) / μ.toRealFun x
              - (ρ₁ ⊓ ρ₂).toRealFun (true :: x) / (ρ₁ ⊓ ρ₂).toRealFun x) ^ 2))
      ≤ Real.log (1 / c) :=
  solomonoff_bound_of_dominates μ (ρ₁ ⊓ ρ₂) hμ hroot (h₁.inf h₂)

/-- **The consensus predictor obeys the completeness bound.**  The
normalized meet `normalize (ρ₁ ⊓ ρ₂)` — the predictor that bets only on
futures both models jointly permit, renormalized by survival — inherits
the Solomonoff error bound whenever either bound applies to both parents. -/
theorem solomonoff_bound_normalize_inf (μ ρ₁ ρ₂ : Semimeasure)
    (hμ : IsMeasure μ) (hroot : μ [] = 1)
    (h₁ : Dominates ρ₁ μ) (h₂ : Dominates ρ₂ μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      ∑ t ∈ Finset.range n, SolomonoffBound.rsum t (fun x =>
        μ.toRealFun x
          * ((μ.toRealFun (false :: x) / μ.toRealFun x
              - (normalize (ρ₁ ⊓ ρ₂)).toRealFun (false :: x)
                  / (normalize (ρ₁ ⊓ ρ₂)).toRealFun x) ^ 2
           + (μ.toRealFun (true :: x) / μ.toRealFun x
              - (normalize (ρ₁ ⊓ ρ₂)).toRealFun (true :: x)
                  / (normalize (ρ₁ ⊓ ρ₂)).toRealFun x) ^ 2))
      ≤ Real.log (1 / c) :=
  solomonoff_bound_of_dominates μ (normalize (ρ₁ ⊓ ρ₂)) hμ hroot
    (h₁.inf h₂).normalize_left

end Semimeasure
