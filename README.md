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
| `CountableBarrier` | *(in progress)* No semimeasure dominates the Dirac measures of uncountably many paths: **universality is intrinsically countable**, explaining why effectivity is the canonical selection principle. |
| `Representation` | *(in progress)* Theorem A: semimeasures = sub-probability Borel measures on `2^≤ω`; the defect is the halting atom. |
| `Examples` | Bernoulli environments; end-to-end machine-checked completeness bound for a concrete universal mixture. |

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
