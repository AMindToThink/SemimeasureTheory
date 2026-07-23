/-
# Sticky absorption, machine-checked (Q5, sticky instance)

This file completes the formalization of `docs/Q5_STICKY_PROOF.md`
(`semimeasure-research` repo): **absorption holds for the sticky family at
every fixed stickiness `δ ∈ (0, 2⁻¹]`** — the meet of the two crossed-weight
mixtures is dominance-equivalent to the plain (uncrossed) mixture,

  `stickyAbsorption_holds : StickyAbsorption`,

with explicit witness constants `c₁ = 1` and `c₂ = (1 + 8δ⁻¹)⁻¹`.  (The paper
proof's constant is `1 + 9/(2δ)`; the constant here is `1 + 8/δ` because we
lower-bound `m` by its single `n = 0` term rather than the full `∑ eₙ = 1/3`
— both are `Θ(1/δ)`, and `DomEquiv` is existential in the constant.)

This is the positive counterpoint to the machine-checked escape at `δ = 0`
(`MixtureEscape.not_infAbsorption`): `sticky_zero_eq_diracPath` identifies the
`δ = 0` boundary with the escape family exactly, so the pair of results is a
support-geometry dichotomy: Dirac paths escape, everywhere-positive sticky
softenings absorb, uniformly in depth, at every fixed `δ > 0`.

Proof structure (`Q5_STICKY_PROOF.md` Lemmas 6–8 + main assembly; Lemmas 0–5
are in `StickyFamily.lean`):

* Part A — `timeBit`, time-indexed bit access for the head-newest string
  representation, and the characterization of `divergeIndex` in terms of it
  (`divergeIndex_eq_none_iff_timeBit`, `divergeIndex_eq_some_of_timeBit`,
  `timeBit_of_divergeIndex_some`).  This is the bit-level engine that turns
  "first divergence" bookkeeping into plain logic.
* Part B — the divergence index of `x` against every non-private component:
  at `n < p` it is `n`, at `n > p` it is `p` (`p` = the private index of
  `x`), and in the all-zero case `some n` for `n < |x|`, `none` beyond
  (`divergeIndex_zPath_of_lt_private` &c.).  Lemma 3's quantitative content.
* Part C — Lemma 6: the excess tail sum away from the private index is
  `≤ 2⁻¹^|x|` (`tail_sum_le`, `stickySA_le_of_none`), by splitting the series
  at the private index: the head is dominated by `δ·Σ(1-δ)^n·2^{-(|x|+1)}
  = 2^{-(|x|+1)}`, the tail telescopes through `∑_{n>p} aₙ = a_p`, which
  exactly cancels the `2^p` growth of the common diverged value.
* Part D — Lemma 7: the private excess term is `≤ 2⁻¹^|x|`
  (`private_term_le`), via the `min(A_p, B_p)` closed form
  (`min_sticky_private`) in the deep case and `sticky ≤ 1` at the boundary.
* Part E — Lemma 2: the plain mixture is bounded below, `m(x) ≥ δ·2^{-(|x|+2)}`
  (`mixM_ge`), from the single `n = 0` component and uniform positivity
  (`sticky_ge`); this is the load-bearing use of `δ ≠ 0`, vacuous at the
  Dirac boundary — exactly why the technique (correctly) gives nothing there.
* Part F — Lemma 8 + main theorem: `ξ = m + (SA ⊓ SB) ≤ m + 2·2⁻¹^|x|
  ≤ (1 + 8δ⁻¹)·m`, the root case by direct comparison, and the trivial
  direction `m ≤ ξ` by termwise weight monotonicity.
-/

import SemimeasureTheory.StickyFamily

open scoped ENNReal

namespace Semimeasure

/-! ## Part A: time-indexed bits and the `divergeIndex` characterization -/

/-- The bit of `x` at *time* `i` (default `false` out of range).  Strings are
head-newest (the head of `b :: y` is the bit at time `y.length`), so time
order is the reverse of list order. -/
def timeBit (x : List Bool) (i : ℕ) : Bool := x.reverse.getD i false

lemma timeBit_cons_of_lt {y : List Bool} {i : ℕ} (b : Bool) (hi : i < y.length) :
    timeBit (b :: y) i = timeBit y i := by
  unfold timeBit
  rw [List.reverse_cons]
  exact List.getD_append _ _ _ _ (by simpa using hi)

lemma timeBit_cons_length {y : List Bool} (b : Bool) :
    timeBit (b :: y) y.length = b := by
  unfold timeBit
  rw [List.reverse_cons, List.getD_append_right _ _ _ _ (by simp)]
  simp

/-- `x` does not diverge from `z` iff every bit of `x` matches `z` at its
time position. -/
theorem divergeIndex_eq_none_iff_timeBit (z : ℕ → Bool) :
    ∀ x : List Bool, divergeIndex z x = none ↔ ∀ i, i < x.length → timeBit x i = z i := by
  intro x
  induction x with
  | nil => simp
  | cons b y ih =>
    constructor
    · intro h i hi
      rw [List.length_cons] at hi
      cases hy : divergeIndex z y with
      | some k =>
        exfalso
        have hstep : divergeIndex z (b :: y) = some k := by
          rw [divergeIndex_cons, hy]; rfl
        rw [hstep] at h; exact absurd h (by simp)
      | none =>
        have hb : z y.length = b := by
          by_contra hb
          rw [divergeIndex_cons, hy] at h; simp [hb] at h
        by_cases hiy : i < y.length
        · rw [timeBit_cons_of_lt b hiy]; exact (ih.mp hy) i hiy
        · have hieq : i = y.length := by omega
          subst hieq
          rw [timeBit_cons_length]; exact hb.symm
    · intro h
      have hy : divergeIndex z y = none :=
        ih.mpr fun i hi => by
          rw [← timeBit_cons_of_lt b hi]
          exact h i (by rw [List.length_cons]; omega)
      have hb : z y.length = b := by
        have hbit := h y.length (by rw [List.length_cons]; omega)
        rw [timeBit_cons_length] at hbit; exact hbit.symm
      rw [divergeIndex_cons, hy]; simp [hb]

/-- Constructor: if `x`'s bit at time `j` disagrees with `z` and all earlier
bits agree, then `x` first diverges from `z` exactly at `j`. -/
theorem divergeIndex_eq_some_of_timeBit (z : ℕ → Bool) :
    ∀ (x : List Bool) (j : ℕ), j < x.length → timeBit x j ≠ z j →
      (∀ i, i < j → timeBit x i = z i) → divergeIndex z x = some j := by
  intro x
  induction x with
  | nil => intro j hj _ _; simp at hj
  | cons b y ih =>
    intro j hj hne hagree
    rw [List.length_cons] at hj
    by_cases hjy : j < y.length
    · have hy : divergeIndex z y = some j :=
        ih j hjy (by rwa [timeBit_cons_of_lt b hjy] at hne)
          (fun i hi => by
            rw [← timeBit_cons_of_lt b (lt_trans hi hjy)]; exact hagree i hi)
      rw [divergeIndex_cons, hy]; rfl
    · have hjeq : j = y.length := by omega
      subst hjeq
      have hbne : z y.length ≠ b := by
        rw [timeBit_cons_length] at hne
        exact fun hc => hne hc.symm
      have hynone : divergeIndex z y = none :=
        (divergeIndex_eq_none_iff_timeBit z y).mpr fun i hi => by
          rw [← timeBit_cons_of_lt b hi]; exact hagree i hi
      rw [divergeIndex_cons, hynone]; simp [hbne]

/-- Destructor: a first divergence at `k` means the bit at time `k` disagrees
with `z` and all earlier bits agree. -/
theorem timeBit_of_divergeIndex_some (z : ℕ → Bool) :
    ∀ (x : List Bool) (k : ℕ), divergeIndex z x = some k →
      timeBit x k ≠ z k ∧ ∀ i, i < k → timeBit x i = z i := by
  intro x
  induction x with
  | nil => intro k h; simp at h
  | cons b y ih =>
    intro k h
    cases hy : divergeIndex z y with
    | some k' =>
      have hstep : divergeIndex z (b :: y) = some k' := by
        rw [divergeIndex_cons, hy]; rfl
      rw [hstep] at h
      injection h with hkk
      obtain ⟨hne, hagree⟩ := ih k' hy
      have hkL : k' < y.length := divergeIndex_lt_length hy
      rw [← hkk]
      exact ⟨by rwa [timeBit_cons_of_lt b hkL],
        fun i hi => by rw [timeBit_cons_of_lt b (lt_trans hi hkL)]; exact hagree i hi⟩
    | none =>
      have hb : z y.length ≠ b := by
        intro hb
        rw [divergeIndex_cons, hy] at h; simp [hb] at h
      have hk : k = y.length := by
        rw [divergeIndex_cons, hy] at h
        simp [hb] at h
        omega
      subst hk
      refine ⟨by rw [timeBit_cons_length]; exact fun hc => hb hc.symm, fun i hi => ?_⟩
      rw [timeBit_cons_of_lt b hi]
      exact (divergeIndex_eq_none_iff_timeBit z y).mp hy i hi

/-! ## Part B: divergence against every component, sorted by the private index -/

lemma zPath_apply_self (n : ℕ) : zPath n n = true := by
  simp [zPath]

lemma zPath_apply_ne {n i : ℕ} (h : i ≠ n) : zPath n i = false := by
  simp only [zPath, decide_eq_false_iff_not]; exact h

lemma yPath_apply_lt {n i : ℕ} (h : i < n) : yPath n i = false := by
  simp only [yPath, decide_eq_false_iff_not]; omega

lemma yPath_apply_self (n : ℕ) : yPath n n = true := by
  simp only [yPath, decide_eq_true_eq]; omega

/-- Bit-level content of `privateIdx x = some p`: the bit at time `p` is
`true` and every earlier bit is `false`. -/
lemma privateIdx_timeBit {x : List Bool} {p : ℕ} (hp : privateIdx x = some p) :
    timeBit x p = true ∧ ∀ i, i < p → timeBit x i = false := by
  obtain ⟨hne, hbelow⟩ := timeBit_of_divergeIndex_some (fun _ => false) x p hp
  refine ⟨?_, fun i hi => hbelow i hi⟩
  cases hbit : timeBit x p with
  | false => exact absurd hbit hne
  | true => rfl

/-- Bit-level content of `privateIdx x = none`: every bit is `false`. -/
lemma privateIdx_none_timeBit {x : List Bool} (hp : privateIdx x = none) :
    ∀ i, i < x.length → timeBit x i = false :=
  (divergeIndex_eq_none_iff_timeBit (fun _ => false) x).mp hp

/-- Below the private index the divergence from `zPath n` is at `n` itself:
`x` is still all-zero there, and `zPath n` wants its lone `1`. -/
lemma divergeIndex_zPath_of_lt_private {x : List Bool} {p : ℕ}
    (hp : privateIdx x = some p) {n : ℕ} (hn : n < p) :
    divergeIndex (zPath n) x = some n := by
  obtain ⟨_, hbelow⟩ := privateIdx_timeBit hp
  have hpL : p < x.length := divergeIndex_lt_length hp
  refine divergeIndex_eq_some_of_timeBit (zPath n) x n (by omega) ?_ ?_
  · rw [hbelow n hn, zPath_apply_self]; decide
  · intro i hi
    rw [hbelow i (by omega), zPath_apply_ne (by omega : i ≠ n)]

/-- Above the private index the divergence from `zPath n` is at `p` itself:
`x`'s `1` at time `p` meets `zPath n`'s `0` (its `1` sits later, at `n > p`). -/
lemma divergeIndex_zPath_of_gt_private {x : List Bool} {p : ℕ}
    (hp : privateIdx x = some p) {n : ℕ} (hn : p < n) :
    divergeIndex (zPath n) x = some p := by
  obtain ⟨htrue, hbelow⟩ := privateIdx_timeBit hp
  have hpL : p < x.length := divergeIndex_lt_length hp
  refine divergeIndex_eq_some_of_timeBit (zPath n) x p hpL ?_ ?_
  · rw [htrue, zPath_apply_ne (by omega : p ≠ n)]; decide
  · intro i hi
    rw [hbelow i hi, zPath_apply_ne (by omega : i ≠ n)]

/-- All-zero string, component visible inside it: divergence at `n`. -/
lemma divergeIndex_zPath_of_none_lt {x : List Bool} (hp : privateIdx x = none)
    {n : ℕ} (hn : n < x.length) : divergeIndex (zPath n) x = some n := by
  have hall := privateIdx_none_timeBit hp
  refine divergeIndex_eq_some_of_timeBit (zPath n) x n hn ?_ ?_
  · rw [hall n hn, zPath_apply_self]; decide
  · intro i hi
    rw [hall i (by omega), zPath_apply_ne (by omega : i ≠ n)]

/-- All-zero string, component beyond it: no divergence at all. -/
lemma divergeIndex_zPath_of_none_ge {x : List Bool} (hp : privateIdx x = none)
    {n : ℕ} (hn : x.length ≤ n) : divergeIndex (zPath n) x = none := by
  have hall := privateIdx_none_timeBit hp
  refine (divergeIndex_eq_none_iff_timeBit (zPath n) x).mpr fun i hi => ?_
  rw [hall i hi, zPath_apply_ne (by omega : i ≠ n)]

/-- The divergence of `x` from `zPath p` (its own private path) can only sit
strictly beyond `p`: `x` matches `zPath p` through time `p` by definition of
the private index. -/
lemma divergeIndex_zPath_private_beyond {x : List Bool} {p : ℕ}
    (hp : privateIdx x = some p) :
    ∀ k, divergeIndex (zPath p) x = some k → p + 1 ≤ k := by
  obtain ⟨htrue, hbelow⟩ := privateIdx_timeBit hp
  intro k hk
  obtain ⟨hkne, _⟩ := timeBit_of_divergeIndex_some (zPath p) x k hk
  by_contra hcon
  rcases Nat.lt_or_ge k p with hklt | hkge
  · exact hkne (by rw [hbelow k hklt, zPath_apply_ne (by omega : k ≠ p)])
  · have hkp : k = p := by omega
    subst hkp
    exact hkne (by rw [htrue, zPath_apply_self])

/-- Same for `yPath p`: agreement through time `p` is automatic. -/
lemma divergeIndex_yPath_private_beyond {x : List Bool} {p : ℕ}
    (hp : privateIdx x = some p) :
    ∀ k, divergeIndex (yPath p) x = some k → p + 1 ≤ k := by
  obtain ⟨htrue, hbelow⟩ := privateIdx_timeBit hp
  intro k hk
  obtain ⟨hkne, _⟩ := timeBit_of_divergeIndex_some (yPath p) x k hk
  by_contra hcon
  rcases Nat.lt_or_ge k p with hklt | hkge
  · exact hkne (by rw [hbelow k hklt, yPath_apply_lt hklt])
  · have hkp : k = p := by omega
    subst hkp
    exact hkne (by rw [htrue, yPath_apply_self])

/-! ## Part C: Lemma 6 — the excess tail sum is `≤ 2⁻¹ ^ |x|` -/

/-- `2⁻¹^(L+1) + 2⁻¹^(L+1) = 2⁻¹^L` in `ℝ≥0∞`. -/
lemma pow_half_succ_add_self (L : ℕ) :
    (2⁻¹ : ℝ≥0∞) ^ (L + 1) + 2⁻¹ ^ (L + 1) = 2⁻¹ ^ L := by
  rw [pow_succ, ← mul_add]
  have h2 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
  rw [h2, mul_one]

/-- **Lemma 6 (private-index case).**  The excess-weighted sticky mass away
from the private index is at most `2⁻¹ ^ |x|`: the head (components below
`p`) is dominated by the full geometric series `δ·Σ(1-δ)ⁿ·2^{-(L+1)}`, and
the tail (components above `p`) telescopes through `∑_{n>p} aₙ = a_p`, whose
`2^{-p}` exactly cancels the `2^{p}` growth of the common diverged value. -/
theorem tail_sum_le (δ : ℝ≥0∞) (hδ0 : δ ≠ 0) (hδ : δ ≤ 2⁻¹) (x : List Bool) (p : ℕ)
    (hp : privateIdx x = some p) :
    (∑' n, if n = p then 0
      else (stickyAWeight n - stickyEWeight n) * sticky δ hδ (zPath n) x)
      ≤ 2⁻¹ ^ x.length := by
  have hpL : p < x.length := divergeIndex_lt_length hp
  have hδ1 : δ ≤ 1 := hδ.trans half_le_one
  have hδtop : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hδ1
  set t : ℕ → ℝ≥0∞ := fun n =>
    if n = p then 0
    else (stickyAWeight n - stickyEWeight n) * sticky δ hδ (zPath n) x with ht
  rw [← Summable.sum_add_tsum_nat_add' (f := t) (k := p + 1) ENNReal.summable]
  have hhead : (∑ n ∈ Finset.range (p + 1), t n) ≤ 2⁻¹ ^ (x.length + 1) := by
    have hterm : ∀ n ∈ Finset.range (p + 1),
        t n ≤ δ * ((1 - δ) ^ n * 2⁻¹ ^ (x.length + 1)) := by
      intro n hn
      rw [Finset.mem_range] at hn
      by_cases hnp : n = p
      · simp [ht, hnp]
      · have hnlt : n < p := by omega
        have hdiv := divergeIndex_zPath_of_lt_private hp hnlt
        calc t n = (stickyAWeight n - stickyEWeight n) * sticky δ hδ (zPath n) x := by
              rw [ht]; simp [hnp]
          _ ≤ stickyAWeight n * sticky δ hδ (zPath n) x :=
              mul_le_mul_left tsub_le_self _
          _ = 2⁻¹ ^ (n + 2) * ((1 - δ) ^ n * δ * 2⁻¹ ^ (x.length - 1 - n)) := by
              rw [sticky_apply, stickyFun_of_some hdiv]; rfl
          _ = δ * ((1 - δ) ^ n * (2⁻¹ ^ (n + 2) * 2⁻¹ ^ (x.length - 1 - n))) := by ring
          _ = δ * ((1 - δ) ^ n * 2⁻¹ ^ (x.length + 1)) := by
              rw [← pow_add, show (n + 2) + (x.length - 1 - n) = x.length + 1 from by omega]
    calc (∑ n ∈ Finset.range (p + 1), t n)
        ≤ ∑ n ∈ Finset.range (p + 1), δ * ((1 - δ) ^ n * 2⁻¹ ^ (x.length + 1)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑' n, δ * ((1 - δ) ^ n * 2⁻¹ ^ (x.length + 1)) := ENNReal.sum_le_tsum _
      _ = δ * ((∑' n, (1 - δ) ^ n) * 2⁻¹ ^ (x.length + 1)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ = δ * (δ⁻¹ * 2⁻¹ ^ (x.length + 1)) := by rw [tsum_one_sub_pow δ hδ0 hδ1]
      _ = (δ * δ⁻¹) * 2⁻¹ ^ (x.length + 1) := by ring
      _ = 2⁻¹ ^ (x.length + 1) := by
          rw [ENNReal.mul_inv_cancel hδ0 hδtop, one_mul]
  have htail : (∑' n, t (n + (p + 1))) ≤ 2⁻¹ ^ (x.length + 1) := by
    have hterm : ∀ n, t (n + p + 1)
        ≤ stickyAWeight (n + p + 1) * ((1 - δ) ^ p * δ * 2⁻¹ ^ (x.length - 1 - p)) := by
      intro n
      have hgt : p < n + p + 1 := by omega
      have hdiv := divergeIndex_zPath_of_gt_private hp hgt
      calc t (n + p + 1)
          = (stickyAWeight (n + p + 1) - stickyEWeight (n + p + 1))
              * sticky δ hδ (zPath (n + p + 1)) x := by
            rw [ht]; simp only []; rw [if_neg (by omega : ¬ n + p + 1 = p)]
        _ ≤ stickyAWeight (n + p + 1) * sticky δ hδ (zPath (n + p + 1)) x :=
            mul_le_mul_left tsub_le_self _
        _ = stickyAWeight (n + p + 1) * ((1 - δ) ^ p * δ * 2⁻¹ ^ (x.length - 1 - p)) := by
            rw [sticky_apply, stickyFun_of_some hdiv]
    calc (∑' n, t (n + (p + 1)))
        ≤ ∑' n, stickyAWeight (n + p + 1) * ((1 - δ) ^ p * δ * 2⁻¹ ^ (x.length - 1 - p)) :=
          ENNReal.tsum_le_tsum hterm
      _ = (∑' n, stickyAWeight (n + p + 1)) * ((1 - δ) ^ p * δ * 2⁻¹ ^ (x.length - 1 - p)) :=
          ENNReal.tsum_mul_right
      _ = stickyAWeight p * ((1 - δ) ^ p * δ * 2⁻¹ ^ (x.length - 1 - p)) := by
          rw [tsum_stickyAWeight_tail p]
      _ ≤ 2⁻¹ ^ (p + 2) * (1 * 1 * 2⁻¹ ^ (x.length - 1 - p)) := by
          refine mul_le_mul' (le_of_eq rfl) ?_
          exact mul_le_mul' (mul_le_mul' (pow_le_one' tsub_le_self p) hδ1) le_rfl
      _ = 2⁻¹ ^ ((p + 2) + (x.length - 1 - p)) := by rw [one_mul, one_mul, ← pow_add]
      _ = 2⁻¹ ^ (x.length + 1) := by
          rw [show (p + 2) + (x.length - 1 - p) = x.length + 1 from by omega]
  calc (∑ n ∈ Finset.range (p + 1), t n) + ∑' n, t (n + (p + 1))
      ≤ 2⁻¹ ^ (x.length + 1) + 2⁻¹ ^ (x.length + 1) := add_le_add hhead htail
    _ = 2⁻¹ ^ x.length := pow_half_succ_add_self x.length

/-- **Lemma 6 (all-zero case).**  For an all-zero nonempty `x` the full
`zPath`-excess sum is at most `2⁻¹ ^ |x|`: components inside `x` contribute
the same geometric head, components beyond `x` are on-path with value
`(1-δ)^|x| ≤ 1` and their weights alone sum to `a_{|x|-1} = 2^{-(|x|+1)}`. -/
theorem stickySA_le_of_none (δ : ℝ≥0∞) (hδ0 : δ ≠ 0) (hδ : δ ≤ 2⁻¹) (x : List Bool)
    (hx : x ≠ []) (hp : privateIdx x = none) :
    stickySA δ hδ x ≤ 2⁻¹ ^ x.length := by
  have hL : 1 ≤ x.length := by
    cases x with
    | nil => exact absurd rfl hx
    | cons b y => simp
  have hδ1 : δ ≤ 1 := hδ.trans half_le_one
  have hδtop : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hδ1
  have hSA : stickySA δ hδ x
      = ∑' n, (stickyAWeight n - stickyEWeight n) * sticky δ hδ (zPath n) x := by
    unfold stickySA
    exact tsum_congr fun n => by rw [stickyFam_even]
  rw [hSA]
  set t : ℕ → ℝ≥0∞ := fun n =>
    (stickyAWeight n - stickyEWeight n) * sticky δ hδ (zPath n) x with ht
  rw [← Summable.sum_add_tsum_nat_add' (f := t) (k := x.length) ENNReal.summable]
  have hhead : (∑ n ∈ Finset.range x.length, t n) ≤ 2⁻¹ ^ (x.length + 1) := by
    have hterm : ∀ n ∈ Finset.range x.length,
        t n ≤ δ * ((1 - δ) ^ n * 2⁻¹ ^ (x.length + 1)) := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hdiv := divergeIndex_zPath_of_none_lt hp hn
      calc t n ≤ stickyAWeight n * sticky δ hδ (zPath n) x :=
            mul_le_mul_left tsub_le_self _
        _ = 2⁻¹ ^ (n + 2) * ((1 - δ) ^ n * δ * 2⁻¹ ^ (x.length - 1 - n)) := by
            rw [sticky_apply, stickyFun_of_some hdiv]; rfl
        _ = δ * ((1 - δ) ^ n * (2⁻¹ ^ (n + 2) * 2⁻¹ ^ (x.length - 1 - n))) := by ring
        _ = δ * ((1 - δ) ^ n * 2⁻¹ ^ (x.length + 1)) := by
            rw [← pow_add, show (n + 2) + (x.length - 1 - n) = x.length + 1 from by omega]
    calc (∑ n ∈ Finset.range x.length, t n)
        ≤ ∑ n ∈ Finset.range x.length, δ * ((1 - δ) ^ n * 2⁻¹ ^ (x.length + 1)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑' n, δ * ((1 - δ) ^ n * 2⁻¹ ^ (x.length + 1)) := ENNReal.sum_le_tsum _
      _ = δ * ((∑' n, (1 - δ) ^ n) * 2⁻¹ ^ (x.length + 1)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ = δ * (δ⁻¹ * 2⁻¹ ^ (x.length + 1)) := by rw [tsum_one_sub_pow δ hδ0 hδ1]
      _ = (δ * δ⁻¹) * 2⁻¹ ^ (x.length + 1) := by ring
      _ = 2⁻¹ ^ (x.length + 1) := by
          rw [ENNReal.mul_inv_cancel hδ0 hδtop, one_mul]
  have htail : (∑' n, t (n + x.length)) ≤ 2⁻¹ ^ (x.length + 1) := by
    have hterm : ∀ n, t (n + x.length) ≤ stickyAWeight (n + x.length) := by
      intro n
      have hge : x.length ≤ n + x.length := by omega
      have hdiv := divergeIndex_zPath_of_none_ge hp hge
      calc t (n + x.length)
          ≤ stickyAWeight (n + x.length) * sticky δ hδ (zPath (n + x.length)) x :=
            mul_le_mul_left tsub_le_self _
        _ ≤ stickyAWeight (n + x.length) * 1 := by
            refine mul_le_mul_right ?_ _
            rw [sticky_apply, stickyFun_of_none hdiv]
            exact pow_le_one' tsub_le_self _
        _ = stickyAWeight (n + x.length) := mul_one _
    calc (∑' n, t (n + x.length))
        ≤ ∑' n, stickyAWeight (n + x.length) := ENNReal.tsum_le_tsum hterm
      _ = ∑' n, stickyAWeight (n + (x.length - 1) + 1) := by
          exact tsum_congr fun n => by
            rw [show n + (x.length - 1) + 1 = n + x.length from by omega]
      _ = stickyAWeight (x.length - 1) := tsum_stickyAWeight_tail (x.length - 1)
      _ = 2⁻¹ ^ (x.length + 1) := by
          show (2 : ℝ≥0∞)⁻¹ ^ ((x.length - 1) + 2) = 2⁻¹ ^ (x.length + 1)
          rw [show (x.length - 1) + 2 = x.length + 1 from by omega]
  calc (∑ n ∈ Finset.range x.length, t n) + ∑' n, t (n + x.length)
      ≤ 2⁻¹ ^ (x.length + 1) + 2⁻¹ ^ (x.length + 1) := add_le_add hhead htail
    _ = 2⁻¹ ^ x.length := pow_half_succ_add_self x.length

/-! ## Part D: Lemma 7 — the private excess term is `≤ 2⁻¹ ^ |x|` -/

/-- Sticky values never exceed `1`. -/
lemma stickyFun_le_one (δ : ℝ≥0∞) (hδ1 : δ ≤ 1) (z : ℕ → Bool) (x : List Bool) :
    stickyFun δ z x ≤ 1 := by
  cases hx : divergeIndex z x with
  | none =>
    rw [stickyFun_of_none hx]
    exact pow_le_one' tsub_le_self _
  | some k =>
    rw [stickyFun_of_some hx]
    exact mul_le_one' (mul_le_one' (pow_le_one' tsub_le_self _) hδ1)
      (pow_le_one' half_le_one _)

/-- **Lemma 7.**  The excess-weighted `min` at the private index is at most
`2⁻¹ ^ |x|`: in the deep case the `min(A_p, B_p)` closed form
(`min_sticky_private`) carries a `2^{-(L-p-2)}` tail whose product with
`a_p = 2^{-(p+2)}` is exactly `2^{-L}`; at the boundary `|x| = p + 1` the
weight alone is `2^{-(|x|+1)}`. -/
theorem private_term_le (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (x : List Bool) (p : ℕ)
    (hp : privateIdx x = some p) :
    (stickyAWeight p - stickyEWeight p)
        * (sticky δ hδ (zPath p) x ⊓ sticky δ hδ (yPath p) x)
      ≤ 2⁻¹ ^ x.length := by
  have hδ1 : δ ≤ 1 := hδ.trans half_le_one
  have hpL : p < x.length := divergeIndex_lt_length hp
  rcases Nat.lt_or_ge (p + 1) x.length with hdeep | hshallow
  · have hmin : sticky δ hδ (zPath p) x ⊓ sticky δ hδ (yPath p) x
        = (1 - δ) ^ (p + 1) * δ * 2⁻¹ ^ (x.length - p - 2) := by
      simp only [sticky_apply]
      exact min_sticky_private δ hδ p x hdeep
        (divergeIndex_zPath_private_beyond hp) (divergeIndex_yPath_private_beyond hp)
    rw [hmin]
    calc (stickyAWeight p - stickyEWeight p)
          * ((1 - δ) ^ (p + 1) * δ * 2⁻¹ ^ (x.length - p - 2))
        ≤ stickyAWeight p * ((1 - δ) ^ (p + 1) * δ * 2⁻¹ ^ (x.length - p - 2)) :=
          mul_le_mul_left tsub_le_self _
      _ ≤ 2⁻¹ ^ (p + 2) * (1 * 1 * 2⁻¹ ^ (x.length - p - 2)) := by
          refine mul_le_mul' (le_of_eq rfl) ?_
          exact mul_le_mul' (mul_le_mul' (pow_le_one' tsub_le_self _) hδ1) le_rfl
      _ = 2⁻¹ ^ ((p + 2) + (x.length - p - 2)) := by rw [one_mul, one_mul, ← pow_add]
      _ = 2⁻¹ ^ x.length := by
          rw [show (p + 2) + (x.length - p - 2) = x.length from by omega]
  · calc (stickyAWeight p - stickyEWeight p)
          * (sticky δ hδ (zPath p) x ⊓ sticky δ hδ (yPath p) x)
        ≤ stickyAWeight p * sticky δ hδ (zPath p) x :=
          mul_le_mul' tsub_le_self inf_le_left
      _ ≤ stickyAWeight p * 1 := by
          refine mul_le_mul_right ?_ _
          rw [sticky_apply]
          exact stickyFun_le_one δ hδ1 _ x
      _ = 2⁻¹ ^ (p + 2) := mul_one _
      _ ≤ 2⁻¹ ^ x.length :=
          pow_le_pow_right_of_le_one' half_le_one (by omega)

/-! ## Part E: the excess `min` bound, and the lower bound on `m` -/

/-- **Lemma 8 (combined bound).**  For every nonempty `x`,
`stickySA x ⊓ stickySB x ≤ 2·2⁻¹^|x|` (written as the two-term sum). -/
theorem excess_min_le (δ : ℝ≥0∞) (hδ0 : δ ≠ 0) (hδ : δ ≤ 2⁻¹) (x : List Bool)
    (hx : x ≠ []) :
    stickySA δ hδ x ⊓ stickySB δ hδ x ≤ 2⁻¹ ^ x.length + 2⁻¹ ^ x.length := by
  cases hp : privateIdx x with
  | none =>
    exact le_trans (le_trans inf_le_left (stickySA_le_of_none δ hδ0 hδ x hx hp))
      le_self_add
  | some p =>
    rw [min_excess_split δ hδ x p hp]
    exact add_le_add (tail_sum_le δ hδ0 hδ x p hp) (private_term_le δ hδ x p hp)

/-- **Lemma 2 analog (lower bound on the plain mixture).**  A single component
(`n = 0`, weight `e₀ = 2⁻¹^2`) plus uniform positivity (`sticky_ge`) bounds
`m` below by `δ·2^{-(|x|+2)}`.  This is the only place `δ ≠ 0` does real work
— at `δ = 0` the bound is vacuous, matching the Dirac escape. -/
theorem mixM_ge (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (hM : ∑' i, stickyM i ≤ 1)
    (x : List Bool) (hx : x ≠ []) :
    δ * 2⁻¹ ^ (x.length + 2) ≤ mix stickyM (stickyFam δ hδ) hM x := by
  have hfam : stickyFam δ hδ 0 x = sticky δ hδ (zPath 0) x := stickyFam_even δ hδ 0 x
  have hM0 : stickyM 0 = (2 : ℝ≥0∞)⁻¹ ^ 2 := rfl
  calc δ * 2⁻¹ ^ (x.length + 2)
      = 2⁻¹ ^ 2 * (δ * 2⁻¹ ^ x.length) := by rw [pow_add]; ring
    _ ≤ 2⁻¹ ^ 2 * sticky δ hδ (zPath 0) x :=
        mul_le_mul_right (sticky_ge δ hδ (zPath 0) x hx) _
    _ = stickyM 0 * stickyFam δ hδ 0 x := by rw [hM0, hfam]
    _ ≤ mix stickyM (stickyFam δ hδ) hM x := le_mix stickyM (stickyFam δ hδ) hM 0 x

/-- Root-mass lower bound on the plain mixture: `m([]) ≥ e₀ = 2⁻¹^2`. -/
theorem mixM_root_ge (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (hM : ∑' i, stickyM i ≤ 1) :
    (2 : ℝ≥0∞)⁻¹ ^ 2 ≤ mix stickyM (stickyFam δ hδ) hM [] := by
  have hfam : stickyFam δ hδ 0 [] = sticky δ hδ (zPath 0) [] := stickyFam_even δ hδ 0 []
  have hroot : sticky δ hδ (zPath 0) [] = 1 := sticky_root_eq_one δ hδ (zPath 0)
  have hM0 : stickyM 0 = (2 : ℝ≥0∞)⁻¹ ^ 2 := rfl
  calc (2 : ℝ≥0∞)⁻¹ ^ 2 = stickyM 0 * stickyFam δ hδ 0 [] := by
        rw [hM0, hfam, hroot, mul_one]
    _ ≤ mix stickyM (stickyFam δ hδ) hM [] := le_mix stickyM (stickyFam δ hδ) hM 0 []

/-! ## Part F: the trivial direction and the main assembly -/

lemma stickyM_le_stickyW (i : ℕ) : stickyM i ≤ stickyW i := by
  unfold stickyM stickyW
  by_cases h : i % 2 = 0
  · rw [if_pos h]; exact stickyEWeight_le_stickyAWeight _
  · rw [if_neg h]

lemma stickyM_le_stickyV (i : ℕ) : stickyM i ≤ stickyV i := by
  unfold stickyM stickyV
  by_cases h : i % 2 = 0
  · rw [if_pos h]
  · rw [if_neg h]; exact stickyEWeight_le_stickyAWeight _

/-- The plain mixture is pointwise below the `W`-crossed mixture. -/
lemma mixM_le_mixW (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (hW : ∑' i, stickyW i ≤ 1)
    (hM : ∑' i, stickyM i ≤ 1) (x : List Bool) :
    mix stickyM (stickyFam δ hδ) hM x ≤ mix stickyW (stickyFam δ hδ) hW x := by
  show (∑' i, stickyM i * stickyFam δ hδ i x) ≤ ∑' i, stickyW i * stickyFam δ hδ i x
  exact ENNReal.tsum_le_tsum fun i => mul_le_mul_left (stickyM_le_stickyW i) _

/-- The plain mixture is pointwise below the `V`-crossed mixture. -/
lemma mixM_le_mixV (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (hV : ∑' i, stickyV i ≤ 1)
    (hM : ∑' i, stickyM i ≤ 1) (x : List Bool) :
    mix stickyM (stickyFam δ hδ) hM x ≤ mix stickyV (stickyFam δ hδ) hV x := by
  show (∑' i, stickyM i * stickyFam δ hδ i x) ≤ ∑' i, stickyV i * stickyFam δ hδ i x
  exact ENNReal.tsum_le_tsum fun i => mul_le_mul_left (stickyM_le_stickyV i) _

/-- **Q5, sticky instance: absorption holds at every fixed `δ ∈ (0, 2⁻¹]`**
(machine-checked form of the `Q5_STICKY_PROOF.md` theorem).  The meet of the
two crossed-weight mixtures is dominance-equivalent to the plain mixture,
with witnesses `c₁ = 1` and `c₂ = (1 + 8δ⁻¹)⁻¹ = Θ(δ)`.  Together with
`MixtureEscape.not_infAbsorption` (the `δ = 0` boundary, via
`sticky_zero_eq_diracPath`) this machine-checks the support-geometry
dichotomy: the Dirac family escapes, its everywhere-positive sticky
softenings absorb, uniformly in depth, at every fixed `δ > 0`. -/
theorem stickyAbsorption_holds : StickyAbsorption := by
  intro δ hδ0 hδ hW hV hM
  have hδ1 : δ ≤ 1 := hδ.trans half_le_one
  have hδtop : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hδ1
  set K : ℝ≥0∞ := 1 + 8 * δ⁻¹ with hK
  have hKtop : K ≠ ∞ := by
    rw [hK]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr hδ0)⟩
  have hK0 : K ≠ 0 := by
    intro h
    have h1 : (1 : ℝ≥0∞) ≤ K := by rw [hK]; exact le_self_add
    rw [h] at h1
    exact absurd h1 (by simp)
  constructor
  · -- `mix M ≼ ξ` with constant 1: `m` is below both crossed mixtures.
    refine ⟨1, one_ne_zero, fun x => ?_⟩
    rw [one_mul, inf_apply]
    exact le_min (mixM_le_mixW δ hδ hW.1 hM x) (mixM_le_mixV δ hδ hV.1 hM x)
  · -- `ξ ≼ mix M` with constant `K⁻¹`.
    refine ⟨K⁻¹, ENNReal.inv_ne_zero.mpr hKtop, fun x => ?_⟩
    have hle : (mix stickyW (stickyFam δ hδ) hW.1 ⊓ mix stickyV (stickyFam δ hδ) hV.1) x
        ≤ K * mix stickyM (stickyFam δ hδ) hM x := by
      rcases eq_or_ne x [] with rfl | hx
      · -- Root: `ξ([]) ≤ 1 = 4·4⁻¹ ≤ K·m([])` since `4 ≤ K` and `m([]) ≥ 2⁻¹^2`.
        have hxi1 : (mix stickyW (stickyFam δ hδ) hW.1
            ⊓ mix stickyV (stickyFam δ hδ) hV.1) [] ≤ 1 := by
          rw [inf_apply]
          exact le_trans (min_le_left _ _) (mix stickyW (stickyFam δ hδ) hW.1).root_le_one
        have hinv1 : (1 : ℝ≥0∞) ≤ δ⁻¹ := by
          rw [← inv_one]
          exact ENNReal.inv_le_inv.mpr hδ1
        have h4K : (4 : ℝ≥0∞) ≤ K := by
          rw [hK]
          calc (4 : ℝ≥0∞) ≤ 8 := by norm_num
            _ = 8 * 1 := (mul_one _).symm
            _ ≤ 8 * δ⁻¹ := mul_le_mul_right hinv1 _
            _ ≤ 1 + 8 * δ⁻¹ := le_add_self
        have h441 : (4 : ℝ≥0∞) * 2⁻¹ ^ 2 = 1 := by
          rw [show ((2 : ℝ≥0∞)⁻¹) ^ 2 = (4 : ℝ≥0∞)⁻¹ from by
            rw [← ENNReal.inv_pow]; norm_num]
          exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
        calc (mix stickyW (stickyFam δ hδ) hW.1 ⊓ mix stickyV (stickyFam δ hδ) hV.1) []
            ≤ 1 := hxi1
          _ = 4 * 2⁻¹ ^ 2 := h441.symm
          _ ≤ K * mix stickyM (stickyFam δ hδ) hM [] :=
              mul_le_mul' h4K (mixM_root_ge δ hδ hM)
      · -- Nonempty strings: the ξ − m identity plus Lemmas 6–8 and Lemma 2.
        have hxi := xi_eq_m_add_min δ hδ hW.1 hV.1 hM x
        have hexc := excess_min_le δ hδ0 hδ x hx
        have hm := mixM_ge δ hδ hM x hx
        have hpow : (2⁻¹ : ℝ≥0∞) ^ x.length
            ≤ 4 * δ⁻¹ * mix stickyM (stickyFam δ hδ) hM x := by
          have hid : (2⁻¹ : ℝ≥0∞) ^ x.length = 4 * δ⁻¹ * (δ * 2⁻¹ ^ (x.length + 2)) := by
            have h1 : (4 : ℝ≥0∞) * δ⁻¹ * (δ * 2⁻¹ ^ (x.length + 2))
                = (δ⁻¹ * δ) * (4 * 2⁻¹ ^ 2) * 2⁻¹ ^ x.length := by
              rw [pow_add]; ring
            have h2 : ((2 : ℝ≥0∞)⁻¹) ^ 2 = (4 : ℝ≥0∞)⁻¹ := by
              rw [← ENNReal.inv_pow]; norm_num
            rw [h1, ENNReal.inv_mul_cancel hδ0 hδtop, h2,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_mul]
          rw [hid]
          exact mul_le_mul_right hm _
        calc (mix stickyW (stickyFam δ hδ) hW.1 ⊓ mix stickyV (stickyFam δ hδ) hV.1) x
            = mix stickyM (stickyFam δ hδ) hM x + (stickySA δ hδ x ⊓ stickySB δ hδ x) :=
              hxi
          _ ≤ mix stickyM (stickyFam δ hδ) hM x + (2⁻¹ ^ x.length + 2⁻¹ ^ x.length) :=
              add_le_add le_rfl hexc
          _ ≤ mix stickyM (stickyFam δ hδ) hM x
              + (4 * δ⁻¹ * mix stickyM (stickyFam δ hδ) hM x
                + 4 * δ⁻¹ * mix stickyM (stickyFam δ hδ) hM x) :=
              add_le_add le_rfl (add_le_add hpow hpow)
          _ = K * mix stickyM (stickyFam δ hδ) hM x := by rw [hK]; ring
    calc K⁻¹ * (mix stickyW (stickyFam δ hδ) hW.1 ⊓ mix stickyV (stickyFam δ hδ) hV.1) x
        ≤ K⁻¹ * (K * mix stickyM (stickyFam δ hδ) hM x) := mul_le_mul_right hle _
      _ = (K⁻¹ * K) * mix stickyM (stickyFam δ hδ) hM x := (mul_assoc _ _ _).symm
      _ = mix stickyM (stickyFam δ hδ) hM x := by
          rw [ENNReal.inv_mul_cancel hK0 hKtop, one_mul]

end Semimeasure
