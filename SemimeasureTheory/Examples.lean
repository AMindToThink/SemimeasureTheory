/-
# Examples

Concrete instances exercising the whole API: Bernoulli measures, halting
processes, mixtures, and an end-to-end instantiation of the completeness
bound for a two-environment universal mixture.
-/

import SemimeasureTheory.Defs
import SemimeasureTheory.Dominance
import SemimeasureTheory.Normalization
import SemimeasureTheory.RealBridge

open scoped ENNReal

namespace Semimeasure.Examples

/-- The Bernoulli(`p`) i.i.d. measure as a semimeasure (`p ≤ 1`):
each bit is `true` with probability `p`. -/
noncomputable def bernoulliFun (p : ℝ≥0∞) : List Bool → ℝ≥0∞
  | [] => 1
  | (b :: x) => bernoulliFun p x * (if b then p else 1 - p)

noncomputable def bernoulli (p : ℝ≥0∞) (hp : p ≤ 1) : Semimeasure where
  toFun := bernoulliFun p
  root_le_one' := le_rfl
  superadditive' := by
    intro x
    show bernoulliFun p x * (1 - p) + bernoulliFun p x * p ≤ bernoulliFun p x
    rw [← mul_add, tsub_add_cancel_of_le hp, mul_one]

/-- Bernoulli processes are measures: no mass halts. -/
theorem bernoulli_isMeasure (p : ℝ≥0∞) (hp : p ≤ 1) :
    IsMeasure (bernoulli p hp) := by
  intro x
  show bernoulliFun p x * (1 - p) + bernoulliFun p x * p = bernoulliFun p x
  rw [← mul_add, tsub_add_cancel_of_le hp, mul_one]

/-- The fair-coin (uniform) measure. -/
noncomputable def uniform : Semimeasure := bernoulli 2⁻¹ (by simp)

/-- A two-environment family. -/
noncomputable def twoEnvs (p q : ℝ≥0∞) (hp : p ≤ 1) (hq : q ≤ 1) :
    ℕ → Semimeasure :=
  fun i => if i = 0 then bernoulli p hp else bernoulli q hq

/-- End-to-end: the canonical mixture over `{Bernoulli p, Bernoulli q}`
has cumulative squared prediction error at most a finite constant against
the true environment `Bernoulli p` — Solomonoff completeness, fully
machine-checked, instantiated. -/
theorem mixture_error_bound (p q : ℝ≥0∞) (hp : p ≤ 1) (hq : q ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      ∑ t ∈ Finset.range n, SolomonoffBound.rsum t (fun x =>
        ((bernoulli p hp).toRealFun x)
          * (((bernoulli p hp).toRealFun (false :: x) / (bernoulli p hp).toRealFun x
              - (mix geometricWeights (twoEnvs p q hp hq)
                  tsum_geometricWeights_le_one).toRealFun (false :: x)
                / (mix geometricWeights (twoEnvs p q hp hq)
                  tsum_geometricWeights_le_one).toRealFun x) ^ 2
           + ((bernoulli p hp).toRealFun (true :: x) / (bernoulli p hp).toRealFun x
              - (mix geometricWeights (twoEnvs p q hp hq)
                  tsum_geometricWeights_le_one).toRealFun (true :: x)
                / (mix geometricWeights (twoEnvs p q hp hq)
                  tsum_geometricWeights_le_one).toRealFun x) ^ 2))
      ≤ Real.log (1 / c) := by
  refine solomonoff_bound_of_dominates _ _ (bernoulli_isMeasure p hp) rfl ?_
  have huniv := mixture_isUniversal geometricWeights (twoEnvs p q hp hq)
    tsum_geometricWeights_le_one geometricWeights_ne_zero 0
  simpa [twoEnvs] using huniv

end Semimeasure.Examples
