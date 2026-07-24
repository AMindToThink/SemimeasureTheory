/-
# The Bernoulli ladder: Q5's escape candidate, posed formally

`OpenProblems.InfAbsorptionPositive` (Q5) asks whether the mixture-escape
phenomenon (`MixtureEscape.not_infAbsorption`) survives everywhere-positive
components.  The sticky investigation answered it for one family shape —
absorption at every fixed `δ > 0` (`stickyAbsorption_holds`), escape only
at the degenerate Dirac boundary — which suggested support geometry is the
dividing line.  Session-4 numerics (`semimeasure-research`,
`docs/Q5_CANDIDATES.md`, `exp_q5_bernoulli2*.py`) overturned that reading:
the **Bernoulli neighboring-rung ladder** below is everywhere positive with
full-entropy components, yet the candidate floor decays `×½` per level with
no plateau (exact rationals to level 4) — the escape signature.  The
mechanism: what the crossed-weight squeeze needs is not exact zeros but
*unbounded local dominance ratios along a scale matched to the weight
ratios* — pairs of neighboring Bernoulli biases judged on ever-longer
strings supply exactly that, while every sticky-type family (bounded
per-step deviation odds) cannot.

This file records the family and the formal escape statement
(`LadderEscape`), plus the reduction: `LadderEscape` refutes
`InfAbsorptionPositive`.  **`LadderEscape` itself is unproved here** — a
paper proof following the Q1 architecture with quantitative separation
estimates is drafted (`Q5_LADDER_PROOF_DRAFT.md`, session scratchpad) and
awaits adversarial refereeing; machine-checking it is the next
formalization target after that.  Per the project's method, only the
statement is committed at this stage.

The crossed weights are literally `MixtureEscape.W`/`V` (`a_n = 2^{-(n+2)}`
on the even slot, `e_n = 4^{-(n+1)}` on the odd slot, swapped in `V`), so
their subconvexity/positivity lemmas are reused as-is.
-/

import SemimeasureTheory.Examples
import SemimeasureTheory.MixtureEscape

open scoped ENNReal

namespace Semimeasure

/-- Rung bias `β_j = 2^{-(j+2)}`: rung `j` of the ladder is the i.i.d.
Bernoulli measure emitting `1` with probability `β_j`.  Pair `n` of the
family owns the *neighboring* rungs `2n` and `2n + 1` — close enough to
share a "stem" (strings with a 1-fraction between the two biases, where
both have comparable mass), far enough that each side's typical set
separates them by a factor unbounded in the string scale. -/
noncomputable def rungBias (j : ℕ) : ℝ≥0∞ := 2⁻¹ ^ (j + 2)

lemma rungBias_ne_zero (j : ℕ) : rungBias j ≠ 0 :=
  pow_ne_zero _ (by simp)

lemma rungBias_le_one (j : ℕ) : rungBias j ≤ 1 :=
  pow_le_one' (ENNReal.inv_le_one.mpr one_le_two) _

lemma rungBias_lt_one (j : ℕ) : rungBias j < 1 := by
  have h1 : rungBias j ≤ 2⁻¹ ^ 1 :=
    pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.mpr one_le_two)
      (by omega : 1 ≤ j + 2)
  rw [pow_one] at h1
  exact lt_of_le_of_lt h1 (ENNReal.inv_lt_one.mpr (by norm_num : (1 : ℝ≥0∞) < 2))

/-- The ladder family: component `j` is Bernoulli(`β_j`).  With the
crossed weights `W`/`V`, pair `n` is the couple (`F (2n)`, `F (2n+1)`) =
(Bernoulli `β_{2n}`, Bernoulli `β_{2n+1}`). -/
noncomputable def ladderFam : ℕ → Semimeasure := fun j =>
  Examples.bernoulli (rungBias j) (rungBias_le_one j)

/-- Every ladder component is everywhere positive: each one-step factor is
either `β_j ≠ 0` or `1 - β_j ≠ 0` (the bias is strictly between `0` and
`1`). -/
theorem ladderFam_pos : ∀ (j : ℕ) (x : List Bool), ladderFam j x ≠ 0 := by
  intro j x
  have hp0 : rungBias j ≠ 0 := rungBias_ne_zero j
  have hp1 : (1 : ℝ≥0∞) - rungBias j ≠ 0 := by
    intro hc
    exact absurd (tsub_eq_zero_iff_le.mp hc) (not_le.mpr (rungBias_lt_one j))
  show Examples.bernoulliFun (rungBias j) x ≠ 0
  induction x with
  | nil => simp [Examples.bernoulliFun]
  | cons b y ih =>
    show Examples.bernoulliFun (rungBias j) y * (if b then rungBias j else 1 - rungBias j) ≠ 0
    exact mul_ne_zero ih (by cases b <;> simpa)

/-- **Q5 general — the ladder escape (FORMAL TARGET, unproved).**  No
positive subconvex weight system `u` makes the meet of the two crossed
ladder mixtures dominance-equivalent to a single mixture over the ladder.
Together with `not_infAbsorptionPositive_of_ladderEscape` below this would
settle `InfAbsorptionPositive` in the negative.  Status: escape signature
confirmed numerically (exact to level 4, `docs/Q5_CANDIDATES.md`); paper
proof drafted, awaiting adversarial refereeing; not machine-checked. -/
def LadderEscape : Prop :=
  ∀ (u : ℕ → ℝ≥0∞) (hu : OpenProblems.PosWeights u),
    ¬ DomEquiv (mix W ladderFam W_posWeights.1 ⊓ mix V ladderFam V_posWeights.1)
        (mix u ladderFam hu.1)

/-- The reduction: the ladder escape refutes `InfAbsorptionPositive` — the
ladder is everywhere positive, so it is a legal instance of Q5's
quantifier, and escape for it denies the promised absorbing `u`. -/
theorem not_infAbsorptionPositive_of_ladderEscape (h : LadderEscape) :
    ¬ OpenProblems.InfAbsorptionPositive := by
  intro habs
  obtain ⟨u, hu, hequiv⟩ :=
    habs ladderFam W V W_posWeights V_posWeights ladderFam_pos
  exact h u hu hequiv

end Semimeasure
