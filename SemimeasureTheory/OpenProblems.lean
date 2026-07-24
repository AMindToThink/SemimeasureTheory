/-
# Open problems, stated formally

This file contains *no proofs* — its contribution is precision.  Each
definition below is a `Prop` that makes a previously informal question
well-posed inside the formal development.  (`def`, not `theorem`: nothing
here is claimed *in this file*.)

Context (established in this development + literature, 2026):
* Every universal *mixture* fails posterior convergence on some Martin-Löf
  random sequence (Lattimore–Hutter 2013), and normalization does not help.
* The dominant lower-semicomputable semimeasures strictly exceed the
  mixtures (Wood–Sunehag–Hutter 2011); Hutter's Problem 2.3(a) — does some
  dominant non-mixture semimeasure converge on all random sequences? — is
  open (100€).
* This development proved the universal class is closed under `⊓`
  (`IsUniversalFor.inf`), giving concrete dominant candidates that are not
  obviously mixtures.  The questions below carve that observation into
  exact statements.

## Status ledger (updated 2026-07-23; all four original questions settled)

* **Q1 `InfAbsorption` — FALSE.**  `MixtureEscape.not_infAbsorption`:
  interleaved Dirac-path family with crossed geometric weights; the meet of
  the two mixtures is equivalent to no mixture over the family (the proof
  works for arbitrary weight functions `u`, not just positive subconvex
  ones).  Positive complements: `Sandwich.infAbsorption_of_bounded_ratio`
  (absorption under a weight-ratio bound, e.g. finite families) and
  `MixtureEscape.inf_domEquiv_mix_of_mem` (absorption for families
  containing their meets and mixtures — e.g. the effective family, via
  `universal_unique`).  Escape is exactly non-closure under `⊓`.
* **Q2 `NormalizeMonotone` — FALSE.**
  `ResolvedQuestions.not_normalizeMonotone` (previous session).
* **Q3 `InfDefectBound` — TRUE**, and never needed the measure hypotheses:
  `MeetDefect.infDefectBound_holds` proves it for all semimeasures.  The
  identity the question was fishing for is
  `MeetDefect.two_mul_tsum_defect_inf_eq_tv`: for probability measures the
  meet's total halting mass is *exactly* the total variation distance
  (half the cylinder-limit L1 distance).
* **Q4 `DominantNonMixture` — TRUE for an explicit family**:
  `MixtureEscape.dominantNonMixture_fam`, a purely order-theoretic
  machine-checked instance of the Wood–Sunehag–Hutter separation.
* **Q5 `InfAbsorptionPositive` — OPEN in general; the sticky test family is
  settled POSITIVELY and machine-checked** (2026-07-23 second pass):
  `StickyAbsorption.stickyAbsorption_holds` proves
  `StickyFamily.StickyAbsorption` — for every fixed `δ ∈ (0, 2⁻¹]` the meet
  of the crossed sticky mixtures is dominance-equivalent to the plain
  mixture, with explicit constants (`c₁ = 1`, `c₂ = (1 + 8δ⁻¹)⁻¹`).  Since
  `sticky_zero_eq_diracPath` identifies `δ = 0` with the Q1 escape family,
  the escape⟷absorption boundary for this family is exactly the loss of
  full support: a machine-checked support-geometry dichotomy.  What remains
  open is the universally-quantified `InfAbsorptionPositive` below (all
  everywhere-positive families) — where the frontier has since MOVED
  (session 4, late): the Bernoulli neighboring-rung ladder
  (`LadderEscape.lean`) shows the escape signature numerically (exact
  rationals to level 4, `docs/Q5_CANDIDATES.md` in the research repo), so
  `InfAbsorptionPositive` is now expected FALSE, with `LadderEscape` the
  formal target and `not_infAbsorptionPositive_of_ladderEscape` the
  machine-checked reduction.  The paper proof has been adversarially
  refereed (verdict CORRECT-WITH-FIXES, fixes applied:
  `docs/Q5_LADDER_PROOF_DRAFT.md` + `docs/referee/` in the research
  repo).  The ledger flips to FALSE once `LadderEscape` itself is
  machine-checked — the remaining gap is formalization, not mathematics.
-/

import SemimeasureTheory.Dominance
import SemimeasureTheory.Normalization

open scoped ENNReal

namespace Semimeasure.OpenProblems

/-- Positive subconvex weight systems. -/
def PosWeights (w : ℕ → ℝ≥0∞) : Prop := (∑' i, w i ≤ 1) ∧ ∀ i, w i ≠ 0

/-- **Q1 (inf-absorption).**  For a fixed countable family `F`, is the
pointwise infimum of two positively-weighted mixtures over `F` always
dominance-equivalent to a *single* mixture over `F`?

Remarks (proved on paper during this session, worth formalizing):
* For *finite* families the answer is YES with constant
  `max_i (w_i / min(w_i, v_i))`.
* In general `mix (w ⊓ v) F ≤ mix w F ⊓ mix v F ≤ mix w F`, so the inf is
  sandwiched between mixtures; the question is whether the lower sandwich
  is tight up to a constant, or whether for some infinite family the inf
  escapes the mixture class *within the dominance order over `F`*.
* If NO for the family of all lower semicomputable semimeasures, the
  `⊓`-construction produces dominance-classes of universal objects with
  genuinely non-mixture structure — new territory for Hutter's
  Problem 2.3(a).  (Note ML-convergence is *not* dominance-invariant —
  Hutter–Muchnik — so even a YES leaves the `⊓`-candidates interesting:
  equivalence does not transfer convergence.) -/
def InfAbsorption : Prop :=
  ∀ (F : ℕ → Semimeasure) (w v : ℕ → ℝ≥0∞)
    (hw : PosWeights w) (hv : PosWeights v),
    ∃ (u : ℕ → ℝ≥0∞) (hu : PosWeights u),
      DomEquiv (mix w F hw.1 ⊓ mix v F hv.1) (mix u F hu.1)

/-- **Q2 (normalization monotonicity).**  Is Solomonoff normalization
monotone with respect to dominance?  `normalize` fixes measures, inflates
semimeasures (`le_normalize`), and repairs defects — but conditioning is
notoriously non-monotone, and a counterexample would sharpen the
Lattimore–Hutter–Gavane phenomenon (normalization changes *which* bits are
predicted, not just by how much). -/
def NormalizeMonotone : Prop :=
  ∀ ν ρ : Semimeasure, Dominates ρ ν → Dominates (normalize ρ) (normalize ν)

/-- **Q3 (defect of the inf).**  The inf of two *measures* need not be a
measure.  Quantitatively: is the total halting mass of `μ₁ ⊓ μ₂` bounded
by (a constant times) the total variation-type distance between `μ₁` and
`μ₂` at infinity?  A clean identity here would make the `⊓`-operation's
departure from the measure class exactly measurable, tying Q1 to the
geometry of the dominance order near the measures. -/
def InfDefectBound : Prop :=
  ∀ μ₁ μ₂ : Semimeasure, IsMeasure μ₁ → IsMeasure μ₂ →
    (∑' t : ℕ, levelSum t (defect (μ₁ ⊓ μ₂)))
      ≤ (μ₁ [] + μ₂ []) - 2 * tailMass (μ₁ ⊓ μ₂)

/-- **Q4 (Hutter Problem 2.3(a), structural surrogate).**  The faithful
statement needs Martin-Löf randomness (not yet formalized here).  The
dominance-order surrogate: does there exist, for every countable family
`F` containing a designated true measure `μ`, a semimeasure that dominates
all of `F` yet is NOT dominance-equivalent to any mixture over `F`?
(Wood–Sunehag–Hutter answered YES for the effective family by an explicit
construction; a purely order-theoretic proof — or refutation for
particular families — would locate exactly where effectivity matters.) -/
def DominantNonMixture (F : ℕ → Semimeasure) : Prop :=
  ∃ ξ : Semimeasure, IsUniversalFor F ξ ∧
    ∀ (u : ℕ → ℝ≥0∞) (hu : PosWeights u), ¬ DomEquiv ξ (mix u F hu.1)

/-- **Q5 (inf-absorption for everywhere-positive families) — OPEN.**  The
counterexample refuting `InfAbsorption` (`MixtureEscape.not_infAbsorption`)
leans on components with *disjoint tails*: Dirac paths give each component
private strings where every other component vanishes, which is what pins
the candidate weights down.  Does absorption hold when no component ever
vanishes?  Concretely: for families of everywhere-positive semimeasures
(e.g. Bernoulli or Markov measures with parameters in `(0,1)`), is the meet
of two positively-weighted mixtures always dominance-equivalent to a single
mixture over the family?  A YES would locate the escape phenomenon entirely
in the support geometry; a NO (with, say, a Bernoulli family) would show it
is intrinsic to the dominance order.  Numerically probeable with the
`semimeasure-research` Python library before attempting either direction. -/
def InfAbsorptionPositive : Prop :=
  ∀ (F : ℕ → Semimeasure) (w v : ℕ → ℝ≥0∞)
    (hw : PosWeights w) (hv : PosWeights v),
    (∀ i x, F i x ≠ 0) →
    ∃ (u : ℕ → ℝ≥0∞) (hu : PosWeights u),
      DomEquiv (mix w F hw.1 ⊓ mix v F hv.1) (mix u F hu.1)

end Semimeasure.OpenProblems
