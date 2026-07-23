# SemimeasureTheory

A Lean 4 / mathlib formalization of **semimeasure theory** — the mathematics
underlying Solomonoff induction, Levin's universal prior, and Hutter's AIXI.

A *(continuous) semimeasure* is `ν : 2* → [0,1]` with `ν(ε) ≤ 1` and
`ν(x) ≥ ν(x0) + ν(x1)`. The organizing thesis of this development: a
semimeasure is not a "defective measure" but an **exact sub-probability
measure on the completed space `2^≤ω` of finite-or-infinite sequences** —
processes that are allowed to die — with three equivalent faces (measure,
domain-theoretic, martingale). The 2024 Hutter–Quarel–Catt book poses the
systematic development of this measure theory as open exercises
(Ex. 2.7.6 [C40o], 2.7.7 [C50o]); this repository is a machine-checked
foundation for it.

All modules build **sorry-free** against mathlib (Lean 4.32.0); the
analytic results depend only on `propext`, `Classical.choice`, `Quot.sound`.

## Modules

| Module | Contents |
|---|---|
| `Defs` | `Semimeasure` structure; level sums; countable **mixtures dominate components** (abstract Zvonkin–Levin); meet-semilattice under pointwise order; halting `defect`, `tailMass`, and the σ-additive **mass decomposition** `ν(ε) = Σ defect + tail`. |
| `Domain` | ω-complete partial order (pointwise chain sups); depth-`n` truncations; **every semimeasure is the ω-sup of its finite approximants** — the probabilistic-powerdomain skeleton behind lower semicomputability. |
| `Martingale` | **Order isomorphism** `Semimeasure ≃o Supermartingale` (`d(x) = 2^{|x|}ν(x)`): semimeasures = fair-coin betting strategies with unit capital. |
| `Normalization` | Solomonoff normalization as **conditioning on immortality**: always a semimeasure, dominates the original with constant 1, is a genuine measure when `ν > 0`, fixes normalized measures. |
| `Dominance` | Multiplicative dominance preorder; dominance-equivalence setoid; **universality of positively-weighted mixtures**; uniqueness of universal elements up to `Θ(1)`; **the universal class is closed under `⊓`** (candidates in the open gap of Hutter's Problem 2.3(a)). |
| `SolomonoffBound` | **Finitary Solomonoff completeness** (believed to be the first machine-checked version in any proof assistant): `ρ ≥ c·μ` implies cumulative μ-expected squared prediction error `≤ ln(1/c)`, uniformly in the horizon — including a from-scratch two-point subnormalized Pinsker inequality (Hutter's entropy inequality) and exact KL chain-rule telescoping. Plus the two-component mixture corollary. |
| `RealBridge` | `toReal` bridge and the capstone: `solomonoff_bound_of_dominates` for bundled semimeasures — universality ⇒ completeness, end to end. |
| `CountableBarrier` | No semimeasure dominates the Dirac path measures of every infinite sequence: **universality is intrinsically countable**, explaining why effectivity is the canonical selection principle. |
| `MixtureDistance` | Book Ex. 3.11.10 [C23]: two predictors dominating `μ` with constants `c₁, c₂` predict within cumulative squared distance `2(ln(1/c₁)+ln(1/c₂))` of each other. |
| `OpenProblems` | Formal `Prop`-statements of the sharp questions this framework surfaces — with a status ledger: **all four original questions are now settled** (Q1 FALSE, Q2 FALSE, Q3 TRUE, Q4 TRUE for an explicit family); `InfAbsorptionPositive` (Q5) is the new frontier. |
| `ResolvedQuestions` | **Q2 resolved negatively**: normalization is *not* dominance-monotone (`not_normalizeMonotone`, explicit `geoPath` vs uniform counterexample). |
| `MixtureEscape` | **Q1 resolved negatively** (`not_infAbsorption`): the meet of two mixtures over a countable Dirac-path family is dominance-equivalent to *no* mixture over that family. **Q4 resolved positively** (`dominantNonMixture_fam`): that meet is universal yet non-mixture — a purely order-theoretic Wood–Sunehag–Hutter separation. Plus `inf_domEquiv_mix_of_mem`: families containing their meets and mixtures absorb (escape = non-closure under `⊓`). |
| `MeetDefect` | **Q3 resolved positively for all semimeasures** (`infDefectBound_holds`), and the sharp identity `two_mul_tsum_defect_inf_eq_tv`: **the meet of two probability measures leaks exactly their total variation distance**. |
| `Sandwich` | The mixture sandwich `mix (w⊓v) ≤ mix w ⊓ mix v ≤ mix w` and positive absorption results: `infAbsorption_of_bounded_ratio` (bounded weight-ratio) and finite-range families via fiberwise regrouping. |
| `NormalizeBound` | Completeness bounds survive normalization and meets: `solomonoff_bound_normalize` (the `M_norm` upper bound, verbatim constant — Problem 2.7's upper half), `solomonoff_bound_inf`, and `solomonoff_bound_normalize_inf` (the **consensus predictor** obeys the bound). |
| `Examples` | Bernoulli environments; end-to-end machine-checked completeness bound for a concrete universal mixture. |
| `Representation` | **Theorem A**: semimeasures ARE sub-probability measures on the completed sequence space `2^≤ω`, built by Ionescu–Tulcea (`Kernel.traj`) with an absorbing death state — cylinder mass = `ν x`, total mass = root mass, **atoms at finite points = halting defects** (`repMeasure_point`), measures = atomless representations. Believed first machine-checking of the Zvonkin–Levin representation. |
| `CantorMeasure` | The measure-restricted construction on Cantor space (`cantorMeasure_pathCyl`: `P_μ⟦x⟧ = μ x`, projective-limit uniqueness) and **qualitative Solomonoff, machine-checked**: the dominance-ratio process is a genuine `MeasureTheory.Supermartingale` (`ratio_supermartingale`), converges `P_μ`-a.s. (`ratio_ae_tendsto`), and under `Dominates ρ μ` the a.s. limit is strictly positive (`ratio_liminf_pos_of_dominates`). |

Future work: on-sequence conditional-ratio convergence (`d_{n+1}/d_n → 1`
from the positive-limit theorem); package the representation as a bijection
on the coherent subtype; Martin-Löf tests toward the faithful
Problem 2.3(a); prove the Q5 sticky-family absorption law.

## Convention

Strings are `List Bool` with the **most recent bit at the head** (`b :: x`
extends `x`), so structural induction matches temporal extension.

## Build

```
elan default stable   # or let lean-toolchain pin it
lake exe cache get
lake build
```

Companion executable models (exact-arithmetic Python library + experiments)
live in the sibling `semimeasure-research/` directory.
