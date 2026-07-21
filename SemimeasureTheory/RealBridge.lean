/-
# Bridge to real-valued statements

The analytic results (finitary Solomonoff completeness) are stated for
real-valued string functions.  This file provides the `toReal` bridge from
`Semimeasure` (valued in `ℝ≥0∞`) so those hypotheses can be discharged by
any bundled semimeasure, and in particular by mixtures — yielding the
universal-mixture corollary of the completeness bound.
-/

import SemimeasureTheory.Defs
import SemimeasureTheory.Dominance
import SemimeasureTheory.SolomonoffBound

open scoped ENNReal

namespace Semimeasure

/-- The real-valued string function of a semimeasure. -/
noncomputable def toRealFun (ν : Semimeasure) (x : List Bool) : ℝ :=
  (ν x).toReal

lemma toRealFun_nonneg (ν : Semimeasure) (x : List Bool) :
    0 ≤ ν.toRealFun x := ENNReal.toReal_nonneg

lemma toRealFun_le_one (ν : Semimeasure) (x : List Bool) :
    ν.toRealFun x ≤ 1 := by
  rw [toRealFun, show (1 : ℝ) = (1 : ℝ≥0∞).toReal from rfl]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (ν.le_one x)

lemma toRealFun_superadditive (ν : Semimeasure) (x : List Bool) :
    ν.toRealFun (false :: x) + ν.toRealFun (true :: x) ≤ ν.toRealFun x := by
  rw [toRealFun, toRealFun, toRealFun,
    ← ENNReal.toReal_add (ν.ne_top _) (ν.ne_top _)]
  exact ENNReal.toReal_mono (ν.ne_top x) (ν.superadditive x)

lemma toRealFun_root_le_one (ν : Semimeasure) : ν.toRealFun [] ≤ 1 :=
  ν.toRealFun_le_one []

/-- For a measure, the real-valued function is exactly additive. -/
lemma IsMeasure.toRealFun_add {ν : Semimeasure} (h : IsMeasure ν)
    (x : List Bool) :
    ν.toRealFun (false :: x) + ν.toRealFun (true :: x) = ν.toRealFun x := by
  rw [toRealFun, toRealFun, toRealFun,
    ← ENNReal.toReal_add (ν.ne_top _) (ν.ne_top _), h x]

/-- Real-valued multiplicative dominance transfers from `Dominates`. -/
lemma Dominates.toRealFun {ρ ν : Semimeasure} (h : Dominates ρ ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ν.toRealFun x ≤ ρ.toRealFun x := by
  obtain ⟨c, hc0, hdom⟩ := h
  have hcpos : 0 < c := lt_of_le_of_ne (by simp) (Ne.symm hc0)
  -- replace c by min c 1 to avoid ∞
  refine ⟨(c ⊓ 1).toReal, ?_, fun x => ?_⟩
  · rw [ENNReal.toReal_pos_iff]
    exact ⟨lt_min hcpos zero_lt_one,
      lt_of_le_of_lt inf_le_right (by norm_num)⟩
  · show (c ⊓ 1).toReal * (ν x).toReal ≤ (ρ x).toReal
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ρ.ne_top x)
      (le_trans (mul_le_mul_right' inf_le_left _) (hdom x))

/-- The mixture dominance bound in real form: the mixture's mass is at
least `(w i).toReal` times the component's mass.  Together with the
finitary completeness theorem this yields the universal-mixture error
bound `≤ ln (1 / w i)`. -/
lemma mix_toRealFun_dominates (w : ℕ → ℝ≥0∞) (ν : ℕ → Semimeasure)
    (hw : ∑' i, w i ≤ 1) (i : ℕ) (x : List Bool) :
    (w i).toReal * (ν i).toRealFun x ≤ (mix w ν hw).toRealFun x := by
  rw [toRealFun, toRealFun, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono ((mix w ν hw).ne_top x) (le_mix w ν hw i x)

/-- **Solomonoff completeness for bundled semimeasures.**  If the
semimeasure `ρ` multiplicatively dominates the measure `μ` (unit total
mass), then there is a constant `c > 0` with cumulative squared prediction
error at most `log (1/c)`, uniformly over all horizons.  Instantiating `ρ`
with a universal element (`exists_universal`) makes this Solomonoff/Hutter
completeness minus only the effectivity of the enumeration. -/
theorem solomonoff_bound_of_dominates (μ ρ : Semimeasure)
    (hμ : IsMeasure μ) (hroot : μ [] = 1) (hdom : Dominates ρ μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      ∑ t ∈ Finset.range n, SolomonoffBound.rsum t (fun x =>
        μ.toRealFun x
          * ((μ.toRealFun (false :: x) / μ.toRealFun x
              - ρ.toRealFun (false :: x) / ρ.toRealFun x) ^ 2
           + (μ.toRealFun (true :: x) / μ.toRealFun x
              - ρ.toRealFun (true :: x) / ρ.toRealFun x) ^ 2))
      ≤ Real.log (1 / c) := by
  obtain ⟨c, hc, hcdom⟩ := hdom.toRealFun
  refine ⟨c, hc, fun n => ?_⟩
  exact SolomonoffBound.solomonoff_bound
    μ.toRealFun_nonneg hμ.toRealFun_add
    (by rw [toRealFun, hroot, ENNReal.toReal_one])
    ρ.toRealFun_nonneg ρ.toRealFun_superadditive ρ.toRealFun_root_le_one
    hc hcdom n

end Semimeasure
