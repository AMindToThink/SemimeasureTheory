/-
# The sticky family: full-support softenings of the Dirac-path escape family

This file defines the objects of the **Q5** investigation
(`docs/Q5_STICKY_PROOF.md` in the `semimeasure-research` repo): a one-parameter
family of *everywhere-positive* semimeasures interpolating between the
Dirac-path escape counterexample (`MixtureEscape.lean`, `δ = 0`) and a regime
where absorption is restored by a hand-written (paper) proof (`δ > 0`).

For a fixed infinite path `z : ℕ → Bool` and "stickiness" parameter
`δ ∈ [0, 2⁻¹]`, the *sticky-path measure* `sticky δ hδ z` follows `z`: at any
history that is still exactly a prefix of `z` ("on-track"), the next bit
matches `z`'s next bit with probability `1 - δ` and deviates with probability
`δ`; once a single deviation has occurred ("off-track"), every subsequent bit
is an independent fair coin, forever. This is exactly Lemma 0 of
`Q5_STICKY_PROOF.md`: writing `L = x.length` and `k` for the position of the
first disagreement between `x` and `z` (`none` if `x` is a prefix of `z`),

  `stickyFun δ z x = (1 - δ) ^ L`                              (no divergence)
  `stickyFun δ z x = (1 - δ) ^ k * δ * 2⁻¹ ^ (L - 1 - k)`       (diverges at `k`)

`δ = 0` collapses this exactly to `diracPath z` (`sticky_zero_eq_diracPath`):
the escape counterexample sits inside this family as the degenerate boundary
case. `δ > 0` is the paper-proved regime (`Q5_STICKY_PROOF.md`, referee
verdict CORRECT): the crossed-weight mixture family built from `sticky δ hδ`
along the same `zPath`/`yPath` pairs as `MixtureEscape.lean` is
dominance-equivalent to the *plain* (uncrossed) mixture, with explicit
constant `C(δ) = 1 + 9/(2δ)` — in sharp contrast to the `δ = 0` case, where
`MixtureEscape.not_infAbsorption` shows the analogous statement is false.
Formalizing that theorem (`StickyAbsorption` below) is future work; only the
*statement* is recorded here, in `OpenProblems`-file style.

Main results:
* `divergeIndex` and its two characterizations
  (`divergeIndex_eq_none_iff`, `divergeIndex_lt_length`).
* `stickyFun`, and the one-step recursion that makes superadditivity (in fact
  additivity) easy: `stickyFun_cons_of_prefix_agree`,
  `stickyFun_cons_of_prefix_disagree`, `stickyFun_cons_of_diverged`.
* `sticky δ hδ z : Semimeasure`, and `sticky_isMeasure`: it is a genuine
  probability measure.
* `sticky_pos`: everywhere positive for `δ ≠ 0` (Lemma 1 of the proof doc,
  qualitative form); `sticky_ge`: the quantitative form,
  `sticky δ hδ z x ≥ δ · 2⁻¹ ^ x.length`.
* `sticky_zero_eq_diracPath`: the `δ = 0` limit is exactly `diracPath z`.
* `divergeIndex_eq_none_of_agree`, `divergeIndex_eq_some_of_agree`: transfer
  lemmas — if two paths agree wherever `divergeIndex` inspects them, its
  verdict (and hence `stickyFun`) is unchanged; the engine behind Lemma 3.
* `stickyFun_z_eq_y_of_diverge_le`: Lemma 3 (collapse identity) off the
  private index — `zPath n`- and `yPath n`-sticky values coincide on any `x`
  whose first divergence from `zPath n` occurs at or before time `n`.
* `StickyAbsorption`: the (unproved) formal target of `Q5_STICKY_PROOF.md`.
-/

import SemimeasureTheory.OpenProblems
import SemimeasureTheory.CountableBarrier

open scoped ENNReal

namespace Semimeasure

/-! ## Part 1: the first divergence index -/

/-- `divergeIndex z x` is the first (smallest) time index at which the string
`x` (head-newest: the head bit of `b :: y` is `z`'s bit at time `y.length`,
mirroring `IsPrefixOf`'s recursion) disagrees with the path `z`; `none` if `x`
is a prefix of `z`. Since `y`'s own divergence (if any) sits at a time
strictly less than `y.length`, it is *earlier* than a fresh disagreement
introduced by the head bit, so `orElse` (which favors the first argument)
correctly selects the first-in-time divergence. -/
def divergeIndex (z : ℕ → Bool) : List Bool → Option ℕ
  | [] => none
  | b :: y => divergeIndex z y <|> (if z y.length = b then none else some y.length)

@[simp] lemma divergeIndex_nil (z : ℕ → Bool) : divergeIndex z [] = none := rfl

lemma divergeIndex_cons (z : ℕ → Bool) (b : Bool) (y : List Bool) :
    divergeIndex z (b :: y)
      = (divergeIndex z y <|> (if z y.length = b then none else some y.length)) := rfl

/-- `divergeIndex z x = none` iff `x` is a prefix of `z`. -/
theorem divergeIndex_eq_none_iff (z : ℕ → Bool) (x : List Bool) :
    divergeIndex z x = none ↔ IsPrefixOf z x := by
  induction x with
  | nil => simp [IsPrefixOf]
  | cons b y ih =>
    simp only [IsPrefixOf]
    cases hxy : divergeIndex z y with
    | none =>
      have hpre : IsPrefixOf z y := ih.mp hxy
      by_cases hb : z y.length = b
      · have hstep : divergeIndex z (b :: y) = none := by
          rw [divergeIndex_cons, hxy]; simp [hb]
        rw [hstep]; simp [hpre, hb]
      · have hstep : divergeIndex z (b :: y) = some y.length := by
          rw [divergeIndex_cons, hxy]; simp [hb]
        rw [hstep]; simp [hb]
    | some k =>
      have hnpre : ¬ IsPrefixOf z y := by
        intro hcon
        have h0 := ih.mpr hcon
        rw [hxy] at h0
        exact absurd h0 (by simp)
      have hstep : divergeIndex z (b :: y) = some k := by
        rw [divergeIndex_cons, hxy]; rfl
      rw [hstep]; simp [hnpre]

/-- The first divergence index (if it exists) is a valid position within `x`. -/
theorem divergeIndex_lt_length {z : ℕ → Bool} :
    ∀ {x : List Bool} {k : ℕ}, divergeIndex z x = some k → k < x.length := by
  intro x
  induction x with
  | nil => intro k h; simp at h
  | cons b y ih =>
    intro k h
    cases hxy : divergeIndex z y with
    | none =>
      by_cases hb : z y.length = b
      · have hstep : divergeIndex z (b :: y) = none := by
          rw [divergeIndex_cons, hxy]; simp [hb]
        rw [hstep] at h; simp at h
      · have hstep : divergeIndex z (b :: y) = some y.length := by
          rw [divergeIndex_cons, hxy]; simp [hb]
        rw [hstep] at h
        injection h with hky
        rw [List.length_cons]; omega
    | some k' =>
      have hstep : divergeIndex z (b :: y) = some k' := by
        rw [divergeIndex_cons, hxy]; rfl
      rw [hstep] at h
      have hk' : k' < y.length := ih hxy
      injection h with hkk'
      rw [List.length_cons]; omega

/-! ## Part 1b: transferring `divergeIndex` across agreeing paths

The engine behind Lemma 3 (`Q5_STICKY_PROOF.md`): if two paths `z`, `z'` agree
on all the positions `divergeIndex` actually inspects, the first-divergence
data of any string against them is identical. `divergeIndex z x`'s "no
divergence" verdict only inspects positions `< x.length`; its "diverges at
`k`" verdict only inspects positions `≤ k` (agreement below `k`, disagreement
at `k`), so a coarser hypothesis (`k` and below) suffices there. -/

/-- If `x` does not diverge from `z`, and `z`, `z'` agree on every position
`x` inspects (`< x.length`), then `x` does not diverge from `z'` either. -/
lemma divergeIndex_eq_none_of_agree (z z' : ℕ → Bool) :
    ∀ (x : List Bool), (∀ i, i < x.length → z i = z' i) →
      divergeIndex z x = none → divergeIndex z' x = none := by
  intro x
  induction x with
  | nil => intro _ _; rfl
  | cons b y ih =>
    intro h hz
    have hy : ∀ i, i < y.length → z i = z' i := fun i hi => h i (by simp; omega)
    have heq : z y.length = z' y.length := h y.length (by simp)
    have hzy : divergeIndex z y = none := by
      cases hy' : divergeIndex z y with
      | none => rfl
      | some k' =>
        exfalso
        have hstep : divergeIndex z (b :: y) = some k' := by
          rw [divergeIndex_cons, hy']; rfl
        rw [hstep] at hz; exact absurd hz (by simp)
    have hzy' : divergeIndex z' y = none := ih hy hzy
    have hstep : divergeIndex z (b :: y) = if z y.length = b then none else some y.length := by
      rw [divergeIndex_cons, hzy]; simp
    rw [hstep] at hz
    have hb : z y.length = b := by
      by_contra hb'
      simp [hb'] at hz
    rw [divergeIndex_cons, hzy']
    simp [← heq, hb]

/-- If `x` first diverges from `z` at `k`, and `z`, `z'` agree on every
position `≤ k`, then `x` first diverges from `z'` at the *same* `k`: the
divergence position only depends on agreement/disagreement at positions up
to and including the divergence itself, never on later bits. -/
lemma divergeIndex_eq_some_of_agree (z z' : ℕ → Bool) :
    ∀ (x : List Bool) (k : ℕ), (∀ i, i ≤ k → z i = z' i) →
      divergeIndex z x = some k → divergeIndex z' x = some k := by
  intro x
  induction x with
  | nil => intro k _ hz; simp at hz
  | cons b y ih =>
    intro k h hz
    cases hxy : divergeIndex z y with
    | none =>
      by_cases hb : z y.length = b
      · exfalso
        have hstep : divergeIndex z (b :: y) = none := by
          rw [divergeIndex_cons, hxy]; simp [hb]
        rw [hstep] at hz; simp at hz
      · have hstep : divergeIndex z (b :: y) = some y.length := by
          rw [divergeIndex_cons, hxy]; simp [hb]
        rw [hstep] at hz
        injection hz with hky
        have hylt : ∀ i, i < y.length → z i = z' i := fun i hi => h i (by omega)
        have hzy'_none : divergeIndex z' y = none :=
          divergeIndex_eq_none_of_agree z z' y hylt hxy
        have heq : z y.length = z' y.length := h y.length (by omega)
        have hstep' :
            divergeIndex z' (b :: y) = if z' y.length = b then none else some y.length := by
          rw [divergeIndex_cons, hzy'_none]; simp
        rw [hstep', ← heq, if_neg hb, hky]
    | some k' =>
      have hstep : divergeIndex z (b :: y) = some k' := by
        rw [divergeIndex_cons, hxy]; rfl
      rw [hstep] at hz
      injection hz with hkk'
      subst hkk'
      have hzy' : divergeIndex z' y = some k' := ih k' h hxy
      have hstep' : divergeIndex z' (b :: y) = some k' := by
        rw [divergeIndex_cons, hzy']; rfl
      exact hstep'

/-! ## Part 2: the sticky-path value function -/

/-- The sticky-path measure of `z` at stickiness `δ`, Lemma 0 of
`Q5_STICKY_PROOF.md`: on-track mass `(1 - δ) ^ x.length`, or, writing `k` for
the first divergence, `(1 - δ) ^ k * δ * 2⁻¹ ^ (x.length - 1 - k)`. -/
noncomputable def stickyFun (δ : ℝ≥0∞) (z : ℕ → Bool) (x : List Bool) : ℝ≥0∞ :=
  match divergeIndex z x with
  | none => (1 - δ) ^ x.length
  | some k => (1 - δ) ^ k * δ * 2⁻¹ ^ (x.length - 1 - k)

lemma stickyFun_of_none {δ : ℝ≥0∞} {z : ℕ → Bool} {x : List Bool}
    (h : divergeIndex z x = none) : stickyFun δ z x = (1 - δ) ^ x.length := by
  unfold stickyFun; rw [h]

lemma stickyFun_of_some {δ : ℝ≥0∞} {z : ℕ → Bool} {x : List Bool} {k : ℕ}
    (h : divergeIndex z x = some k) :
    stickyFun δ z x = (1 - δ) ^ k * δ * 2⁻¹ ^ (x.length - 1 - k) := by
  unfold stickyFun; rw [h]

/-! ## Part 3: the one-step recursion (the crux) -/

/-- On-track, agreeing continuation: probability `1 - δ`. -/
lemma stickyFun_cons_of_prefix_agree (δ : ℝ≥0∞) (z : ℕ → Bool) (x : List Bool) (b : Bool)
    (h : divergeIndex z x = none) (hb : z x.length = b) :
    stickyFun δ z (b :: x) = stickyFun δ z x * (1 - δ) := by
  have hdiv : divergeIndex z (b :: x) = none := by
    rw [divergeIndex_cons, h]; simp [hb]
  rw [stickyFun_of_none hdiv, stickyFun_of_none h, List.length_cons, pow_succ]

/-- On-track, disagreeing continuation (a *fresh* divergence): probability
`δ`. -/
lemma stickyFun_cons_of_prefix_disagree (δ : ℝ≥0∞) (z : ℕ → Bool) (x : List Bool) (b : Bool)
    (h : divergeIndex z x = none) (hb : z x.length ≠ b) :
    stickyFun δ z (b :: x) = stickyFun δ z x * δ := by
  have hdiv : divergeIndex z (b :: x) = some x.length := by
    rw [divergeIndex_cons, h]; simp [hb]
  rw [stickyFun_of_some hdiv, stickyFun_of_none h]
  have hexp : (b :: x).length - 1 - x.length = 0 := by simp
  rw [hexp, pow_zero, mul_one]

/-- Off-track continuation (already diverged): a fair coin, probability
`2⁻¹`, regardless of `b`. -/
lemma stickyFun_cons_of_diverged (δ : ℝ≥0∞) (z : ℕ → Bool) (x : List Bool) (b : Bool) (k : ℕ)
    (h : divergeIndex z x = some k) :
    stickyFun δ z (b :: x) = stickyFun δ z x * 2⁻¹ := by
  have hk : k < x.length := divergeIndex_lt_length h
  have hdiv : divergeIndex z (b :: x) = some k := by
    rw [divergeIndex_cons, h]; simp
  rw [stickyFun_of_some hdiv, stickyFun_of_some h]
  have hexp : (b :: x).length - 1 - k = (x.length - 1 - k) + 1 := by
    simp only [List.length_cons]; omega
  rw [hexp, pow_succ]
  ring

/-- **Additivity of the sticky step** (the crux, and the exact statement that
makes `sticky` a genuine measure, not merely a semimeasure): the two
one-bit extensions of `x` split its mass exactly, whichever regime `x` is in.
On-track, the two step weights are `1 - δ` and `δ`, summing to `1`
(`tsub_add_cancel_of_le`, using `δ ≤ 1`); off-track, both step weights are
`2⁻¹`, summing to `1`. -/
theorem stickyFun_cons_add (δ : ℝ≥0∞) (hδ : δ ≤ 1) (z : ℕ → Bool) (x : List Bool) :
    stickyFun δ z (false :: x) + stickyFun δ z (true :: x) = stickyFun δ z x := by
  cases hx : divergeIndex z x with
  | none =>
    by_cases hb : z x.length = true
    · have hfalse : stickyFun δ z (false :: x) = stickyFun δ z x * δ :=
        stickyFun_cons_of_prefix_disagree δ z x false hx (by simp [hb])
      have htrue : stickyFun δ z (true :: x) = stickyFun δ z x * (1 - δ) :=
        stickyFun_cons_of_prefix_agree δ z x true hx hb
      rw [hfalse, htrue, ← mul_add, add_comm δ (1 - δ), tsub_add_cancel_of_le hδ, mul_one]
    · have hbfalse : z x.length = false := by
        cases hzx : z x.length with
        | false => rfl
        | true => exact absurd hzx hb
      have htrue : stickyFun δ z (true :: x) = stickyFun δ z x * δ :=
        stickyFun_cons_of_prefix_disagree δ z x true hx (by simp [hbfalse])
      have hfalse : stickyFun δ z (false :: x) = stickyFun δ z x * (1 - δ) :=
        stickyFun_cons_of_prefix_agree δ z x false hx hbfalse
      rw [hfalse, htrue, ← mul_add, tsub_add_cancel_of_le hδ, mul_one]
  | some k =>
    rw [stickyFun_cons_of_diverged δ z x false k hx, stickyFun_cons_of_diverged δ z x true k hx,
      ← mul_add]
    have h2 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
      rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
    rw [h2, mul_one]

/-! ## Part 4: the sticky semimeasure -/

/-- `2⁻¹ ≤ 1` in `ℝ≥0∞`, used repeatedly to descend from `δ ≤ 2⁻¹` to `δ ≤ 1`. -/
lemma half_le_one : (2 : ℝ≥0∞)⁻¹ ≤ 1 := by rw [ENNReal.inv_le_one]; norm_num

/-- The sticky-path semimeasure at stickiness `δ ≤ 2⁻¹` following path `z`. -/
noncomputable def sticky (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (z : ℕ → Bool) : Semimeasure where
  toFun := stickyFun δ z
  root_le_one' := by
    show stickyFun δ z [] ≤ 1
    rw [stickyFun_of_none (divergeIndex_nil z)]
    simp
  superadditive' := fun x =>
    le_of_eq (stickyFun_cons_add δ (hδ.trans half_le_one) z x)

@[simp] lemma sticky_apply (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (z : ℕ → Bool) (x : List Bool) :
    sticky δ hδ z x = stickyFun δ z x := rfl

/-- The root mass of a sticky-path measure is exactly `1`. -/
theorem sticky_root_eq_one (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (z : ℕ → Bool) :
    sticky δ hδ z [] = 1 := by
  rw [sticky_apply, stickyFun_of_none (divergeIndex_nil z)]
  simp

/-- **`sticky` is a genuine probability measure**: no mass ever halts. -/
theorem sticky_isMeasure (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (z : ℕ → Bool) :
    IsMeasure (sticky δ hδ z) := by
  intro x
  simp only [sticky_apply]
  exact stickyFun_cons_add δ (hδ.trans half_le_one) z x

/-! ## Part 5: positivity -/

/-- **Everywhere positive** (qualitative form of Lemma 1 of the proof doc):
for `δ ≠ 0`, every string carries strictly positive sticky mass. Each factor
is nonzero: `1 - δ ≠ 0` since `δ ≤ 2⁻¹ < 1`, and `δ ≠ 0`, `2⁻¹ ≠ 0` by
hypothesis / directly. -/
theorem sticky_pos (δ : ℝ≥0∞) (hδ0 : δ ≠ 0) (hδ : δ ≤ 2⁻¹) (z : ℕ → Bool) :
    ∀ x : List Bool, sticky δ hδ z x ≠ 0 := by
  intro x
  rw [sticky_apply]
  have hδlt1 : δ < 1 := lt_of_le_of_lt hδ (by rw [ENNReal.inv_lt_one]; norm_num)
  have h1sub : (1 : ℝ≥0∞) - δ ≠ 0 := by
    intro hc
    exact absurd (tsub_eq_zero_iff_le.mp hc) (not_le.mpr hδlt1)
  cases hx : divergeIndex z x with
  | none => rw [stickyFun_of_none hx]; exact pow_ne_zero _ h1sub
  | some k =>
    rw [stickyFun_of_some hx]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1sub) hδ0) (pow_ne_zero _ (by simp))

/-! ## Part 5b: quantitative positivity (Lemma 1 of the proof doc) -/

/-- **Lemma 1 (uniform positivity), quantitative form.** For any nonempty `x`,
`sticky δ hδ z x ≥ δ · 2⁻¹ ^ x.length`. On-track: `(1-δ)^L ≥ 2⁻¹^L ≥ δ·2⁻¹^L`,
using `2⁻¹ ≤ 1 - δ` (from `δ ≤ 2⁻¹`) and `δ ≤ 1`. Diverged at `k < L`:
`(1-δ)^k·δ·2⁻¹^(L-1-k) ≥ 2⁻¹^k·δ·2⁻¹^(L-1-k) = δ·2⁻¹^(L-1) ≥ δ·2⁻¹^L`. -/
theorem sticky_ge (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (z : ℕ → Bool) (x : List Bool) (hx : x ≠ []) :
    δ * 2⁻¹ ^ x.length ≤ sticky δ hδ z x := by
  rw [sticky_apply]
  have hδ1 : δ ≤ 1 := hδ.trans half_le_one
  have hδtop : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hδ1
  have hhalf_le : (2 : ℝ≥0∞)⁻¹ ≤ 1 - δ := by
    refine ENNReal.le_sub_of_add_le_left hδtop ?_
    calc δ + 2⁻¹ ≤ 2⁻¹ + 2⁻¹ := add_le_add_left hδ _
      _ = 1 := by rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
  cases hxdiv : divergeIndex z x with
  | none =>
    rw [stickyFun_of_none hxdiv]
    calc δ * 2⁻¹ ^ x.length
        ≤ 1 * 2⁻¹ ^ x.length := mul_le_mul_left hδ1 _
      _ = 2⁻¹ ^ x.length := one_mul _
      _ ≤ (1 - δ) ^ x.length := pow_le_pow_left' hhalf_le x.length
  | some k =>
    rw [stickyFun_of_some hxdiv]
    have hk : k < x.length := divergeIndex_lt_length hxdiv
    have hexp : k + (x.length - 1 - k) = x.length - 1 := by omega
    calc δ * 2⁻¹ ^ x.length
        ≤ δ * 2⁻¹ ^ (x.length - 1) :=
          mul_le_mul_right (pow_le_pow_right_of_le_one' half_le_one (by omega)) δ
      _ = δ * (2⁻¹ ^ k * 2⁻¹ ^ (x.length - 1 - k)) := by rw [← pow_add, hexp]
      _ = (2⁻¹ ^ k * δ) * 2⁻¹ ^ (x.length - 1 - k) := by ring
      _ ≤ ((1 - δ) ^ k * δ) * 2⁻¹ ^ (x.length - 1 - k) :=
          mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hhalf_le k) δ) _

/-! ## Part 6: the `δ = 0` limit is exactly the Dirac path measure -/

/-- **The `δ = 0` limit of the sticky family is exactly `diracPath z`**: this
is the formal bridge from the (proven) `δ > 0` absorption regime back to the
(machine-checked) `δ = 0` escape counterexample of `MixtureEscape.lean`. -/
theorem sticky_zero_eq_diracPath (z : ℕ → Bool) :
    sticky 0 zero_le z = diracPath z := by
  apply DFunLike.coe_injective
  funext x
  show stickyFun 0 z x = diracPath z x
  rw [diracPath_apply]
  cases hx : divergeIndex z x with
  | none =>
    rw [stickyFun_of_none hx, if_pos ((divergeIndex_eq_none_iff z x).mp hx)]
    simp
  | some k =>
    have hnpre : ¬ IsPrefixOf z x := by
      intro hcon
      have h0 := (divergeIndex_eq_none_iff z x).mpr hcon
      rw [hx] at h0
      exact absurd h0 (by simp)
    rw [stickyFun_of_some hx, if_neg hnpre]
    simp

/-! ## Part 7: the open target — sticky absorption -/

/-- Local analogue of `MixtureEscape.zPath`: the path `0ⁿ 1 0^ω` (time order),
i.e. `true` at time `n`, `false` elsewhere. -/
def zPath (n : ℕ) : ℕ → Bool := fun i => decide (i = n)

/-- Local analogue of `MixtureEscape.yPath`: the path `0ⁿ 1^ω` (time order),
i.e. `false` before time `n`, `true` from time `n` onward. -/
def yPath (n : ℕ) : ℕ → Bool := fun i => decide (n ≤ i)

/-- `zPath n` and `yPath n` agree at every time `i ≤ n`: both are `true` iff
`i = n` (for `yPath`, `n ≤ i` together with `i ≤ n` forces `i = n`). They
differ only strictly after time `n`. This is the "shared prefix" fact behind
Lemma 3's collapse identity. -/
lemma zPath_eq_yPath_of_le (n i : ℕ) (hi : i ≤ n) : zPath n i = yPath n i := by
  simp only [zPath, yPath]
  by_cases h : i = n
  · simp [h]
  · have hni : ¬ n ≤ i := by omega
    simp [h, hni]

/-- **Lemma 3 (collapse identity), the private-index-`k ≤ n` case.** If `x`
first diverges from `zPath n` at some `k ≤ n`, then (since `zPath n` and
`yPath n` agree on all positions `≤ n ⊇ {0,…,k}`, `divergeIndex_eq_some_of_agree`)
`x` first diverges from `yPath n` at the *same* `k`, so `stickyFun` — which
depends only on `divergeIndex` and `x.length` — agrees for the two paths.
This is exactly the "`n ≠ p`" branch of Lemma 3 in `Q5_STICKY_PROOF.md`: off
the private index, the two components of the sticky family coincide
pointwise, not just up to a bound. -/
theorem stickyFun_z_eq_y_of_diverge_le (δ : ℝ≥0∞) (n : ℕ) (x : List Bool)
    (hz : ∃ k, divergeIndex (zPath n) x = some k ∧ k ≤ n) :
    stickyFun δ (zPath n) x = stickyFun δ (yPath n) x := by
  obtain ⟨k, hk, hkn⟩ := hz
  have hagree : ∀ i, i ≤ k → zPath n i = yPath n i :=
    fun i hi => zPath_eq_yPath_of_le n i (hi.trans hkn)
  have hy : divergeIndex (yPath n) x = some k :=
    divergeIndex_eq_some_of_agree (zPath n) (yPath n) x k hagree hk
  rw [stickyFun_of_some hk, stickyFun_of_some hy]

/-- The "private" weight `a_n = 2^{-(n+2)}`, exactly as in `MixtureEscape.wa`. -/
noncomputable def stickyAWeight (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (n + 2)

/-- The "shared" weight `e_n = 4^{-(n+1)} = 2^{-(2n+2)}`, exactly as in
`MixtureEscape.we`. -/
noncomputable def stickyEWeight (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (2 * n + 2)

/-- The interleaved sticky family at stickiness `δ`: even indices follow
`zPath n = 0ⁿ1 0^ω`, odd indices follow `yPath n = 0ⁿ1^ω` (same paths as
`MixtureEscape.zPath`/`MixtureEscape.yPath`), each softened by `sticky δ hδ`.
`δ = 0` recovers `MixtureEscape.Fam` exactly (`sticky_zero_eq_diracPath`). -/
noncomputable def stickyFam (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) : ℕ → Semimeasure := fun i =>
  if i % 2 = 0 then sticky δ hδ (zPath (i / 2)) else sticky δ hδ (yPath (i / 2))

/-- Crossed weight `W`: "private" weight `a_n` on the even (`zPath`) slot,
"shared" weight `e_n` on the odd (`yPath`) slot. -/
noncomputable def stickyW (i : ℕ) : ℝ≥0∞ :=
  if i % 2 = 0 then stickyAWeight (i / 2) else stickyEWeight (i / 2)

/-- Crossed weight `V`: the roles of `stickyAWeight`/`stickyEWeight` swapped
relative to `stickyW`. -/
noncomputable def stickyV (i : ℕ) : ℝ≥0∞ :=
  if i % 2 = 0 then stickyEWeight (i / 2) else stickyAWeight (i / 2)

/-- The uncrossed candidate weight `m`: the "shared" weight `e_n` on *both*
the even and odd slots. -/
noncomputable def stickyM (i : ℕ) : ℝ≥0∞ := stickyEWeight (i / 2)

/-- **Q5 sticky instance — sticky absorption (OPEN as a formal statement;
paper-proved in `Q5_STICKY_PROOF.md`, referee verdict CORRECT).** For every
fixed stickiness `δ ∈ (0, 2⁻¹]`, the meet of the two crossed-weight mixtures
`mix stickyW stickyFam` and `mix stickyV stickyFam` is dominance-equivalent to
the *plain* mixture `mix stickyM stickyFam` — i.e. `DomEquiv` holds with
explicit witness constants `c₁ = 1` and `c₂ = 2δ / (2δ + 9)`, giving overall
constant `C(δ) = 1 + 9/(2δ) = Θ(1/δ)` as `δ → 0`.

This is the positive counterpoint to `MixtureEscape.not_domEquiv_meet_mix`
(the analogous statement at the degenerate boundary `δ = 0`, where it is
FALSE): `sticky_zero_eq_diracPath` identifies that `δ = 0` boundary case
exactly with `MixtureEscape.Fam`/`W`/`V`, so this single `Prop` interpolates
continuously between the machine-checked escape (`δ = 0`) and the
paper-proved (not yet machine-checked) absorption (`δ > 0`).
Machine-checking this theorem is the open task; only its statement is
recorded here. -/
def StickyAbsorption : Prop :=
  ∀ (δ : ℝ≥0∞) (_hδ0 : δ ≠ 0) (hδ : δ ≤ 2⁻¹)
    (hW : OpenProblems.PosWeights stickyW) (hV : OpenProblems.PosWeights stickyV)
    (hM : (∑' i, stickyM i) ≤ 1),
    DomEquiv
      (mix stickyW (stickyFam δ hδ) hW.1 ⊓ mix stickyV (stickyFam δ hδ) hV.1)
      (mix stickyM (stickyFam δ hδ) hM)

end Semimeasure
