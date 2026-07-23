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
That theorem is now MACHINE-CHECKED: `StickyAbsorption` (statement, below)
is proved in `StickyAbsorption.lean` (`stickyAbsorption_holds`, with
constant `1 + 8/δ`).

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
* `stickyFun_diverged_le`, `stickyFun_diverged_le_prefix`: monotonicity of
  diverged sticky values (later divergence / on-path dominates), the engine
  behind Lemma 4.
* `divergeIndex_some_le_of_disagree`, `min_sticky_private`: Lemma 4 — the
  closed form of `min(A_p, B_p)` at the private index `p`, for strings deep
  enough (`p + 1 < x.length`) that both components' divergence (if any) is
  confined to time `≥ p + 1`.
* `privateIdx`, `privateIdx_eq_some_of_zPath_beyond`,
  `stickyFun_z_eq_y_off_private`: Lemma 5 recipe item (iii) — the collapse
  identity holds off *every* non-private index `n` (not just `n` at or below
  the divergence), completing `stickyFun_z_eq_y_of_diverge_le`.
* `stickyW_eq_m_add`, `stickyV_eq_m_add`, `xi_eq_m_add_min`: the `ξ − m`
  identity (Lemma 5) — `mix stickyW`/`mix stickyV` are the plain mixture
  `mix stickyM` plus an excess (`stickySA`/`stickySB`) living on the even/odd
  slots respectively, so the meet `ξ` is `mix stickyM` plus the meet of the
  two excesses. Stops short of the further `Σ`/`Δ` tsum-split at the private
  index (future work).
* `StickyAbsorption`: the formal target of `Q5_STICKY_PROOF.md` — proved in
  `StickyAbsorption.lean` (`stickyAbsorption_holds`).
-/

import SemimeasureTheory.OpenProblems
import SemimeasureTheory.CountableBarrier
import SemimeasureTheory.MixtureEscape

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

/-- `2⁻¹ ≤ 1 - δ` whenever `δ ≤ 2⁻¹`: the on-track "follow" weight `1 - δ`
never falls below the off-track fair-coin weight `2⁻¹`. Used throughout the
quantitative comparisons (Lemma 1, Lemma 4). -/
lemma half_le_one_sub (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) : (2 : ℝ≥0∞)⁻¹ ≤ 1 - δ := by
  have hδ1 : δ ≤ 1 := hδ.trans half_le_one
  have hδtop : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hδ1
  refine ENNReal.le_sub_of_add_le_left hδtop ?_
  calc δ + 2⁻¹ ≤ 2⁻¹ + 2⁻¹ := add_le_add_left hδ _
    _ = 1 := by rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]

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

/-! ## Part 5c: monotonicity of diverged sticky values (Lemma 4 engine)

The two comparisons that make Lemma 4's closed form for `min(A_p, B_p)`
provable: among diverged values at the *same* string, a *later* divergence
means *more* mass (the fair-coin tail is shorter and the on-track run is
longer, both of which help since `1 - δ ≥ 2⁻¹`); and a diverged value is
always dominated by the corresponding on-path value. -/

/-- **Step A (i).** Among diverged sticky values of the *same* string `x`,
later divergence dominates earlier divergence: `k ≤ k'` gives
`stickyFun δ z x ≤ stickyFun δ z' x`. -/
lemma stickyFun_diverged_le (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (z : ℕ → Bool) (x : List Bool)
    {k : ℕ} (hk : divergeIndex z x = some k) (z' : ℕ → Bool) {k' : ℕ}
    (hk' : divergeIndex z' x = some k') (hkk : k ≤ k') :
    stickyFun δ z x ≤ stickyFun δ z' x := by
  have hL : k' < x.length := divergeIndex_lt_length hk'
  have hhalf_le : (2 : ℝ≥0∞)⁻¹ ≤ 1 - δ := half_le_one_sub δ hδ
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkk
  subst hd
  have hexp : x.length - 1 - k = (x.length - 1 - (k + d)) + d := by omega
  rw [stickyFun_of_some hk, stickyFun_of_some hk', hexp, pow_add]
  calc (1 - δ) ^ k * δ * (2⁻¹ ^ (x.length - 1 - (k + d)) * 2⁻¹ ^ d)
      = ((1 - δ) ^ k * δ * 2⁻¹ ^ (x.length - 1 - (k + d))) * 2⁻¹ ^ d := by ring
    _ ≤ ((1 - δ) ^ k * δ * 2⁻¹ ^ (x.length - 1 - (k + d))) * (1 - δ) ^ d :=
        mul_le_mul_right (pow_le_pow_left' hhalf_le d) _
    _ = (1 - δ) ^ (k + d) * δ * 2⁻¹ ^ (x.length - 1 - (k + d)) := by ring

/-- **Step A (ii).** A diverged sticky value is always dominated by the
on-path value of any other path (of the same string `x`): the on-path run
`(1-δ)^L` beats the diverged value `(1-δ)^k·δ·2⁻¹^(L-1-k)` for every `k < L`. -/
lemma stickyFun_diverged_le_prefix (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (z : ℕ → Bool) (x : List Bool)
    {k : ℕ} (hk : divergeIndex z x = some k) (z' : ℕ → Bool) (hk' : divergeIndex z' x = none) :
    stickyFun δ z x ≤ stickyFun δ z' x := by
  have hkL : k < x.length := divergeIndex_lt_length hk
  have hhalf_le : (2 : ℝ≥0∞)⁻¹ ≤ 1 - δ := half_le_one_sub δ hδ
  have hδle : δ ≤ 1 - δ := hδ.trans hhalf_le
  obtain ⟨m, hm⟩ : ∃ m, x.length = k + 1 + m := ⟨x.length - k - 1, by omega⟩
  rw [stickyFun_of_some hk, stickyFun_of_none hk', hm]
  have hexp : k + 1 + m - 1 - k = m := by omega
  rw [hexp, pow_add, pow_add, pow_one]
  have hmono : δ * 2⁻¹ ^ m ≤ (1 - δ) * (1 - δ) ^ m :=
    mul_le_mul' hδle (pow_le_pow_left' hhalf_le _)
  calc (1 - δ) ^ k * δ * 2⁻¹ ^ m
      = (1 - δ) ^ k * (δ * 2⁻¹ ^ m) := by ring
    _ ≤ (1 - δ) ^ k * ((1 - δ) * (1 - δ) ^ m) := mul_le_mul_right hmono _
    _ = (1 - δ) ^ k * (1 - δ) * (1 - δ) ^ m := by ring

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

/- The paths `zPath n = 0ⁿ 1 0^ω` and `yPath n = 0ⁿ 1^ω` are shared with
`MixtureEscape.lean` (imported above) — the sticky family softens exactly
the escape family's paths. -/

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

/-- If two paths `z`, `z'` actually disagree at some inspected time `j`, then
*at least one* of them has a divergence at position `≤ j`: a fixed head bit
`b` can match at most one of two disagreeing values, so whichever of `z j`,
`z' j` it fails to match already witnesses (or is dominated by an earlier
witness of) a divergence `≤ j`. The engine behind Lemma 3's "private index"
bookkeeping. -/
lemma divergeIndex_some_le_of_disagree (z z' : ℕ → Bool) :
    ∀ (x : List Bool) (j : ℕ), j < x.length → z j ≠ z' j →
      (∃ k, k ≤ j ∧ divergeIndex z x = some k) ∨ (∃ k, k ≤ j ∧ divergeIndex z' x = some k) := by
  intro x
  induction x with
  | nil => intro j hj _; simp at hj
  | cons b y ih =>
    intro j hj hne
    rw [List.length_cons] at hj
    by_cases hjy : j < y.length
    · obtain ⟨k, hk, hzk⟩ | ⟨k, hk, hzk⟩ := ih j hjy hne
      · exact Or.inl ⟨k, hk, by rw [divergeIndex_cons, hzk]; rfl⟩
      · exact Or.inr ⟨k, hk, by rw [divergeIndex_cons, hzk]; rfl⟩
    · have hjeq : j = y.length := by omega
      subst hjeq
      by_cases hb : z y.length = b
      · have hb' : z' y.length ≠ b := fun hcon => hne (hb.trans hcon.symm)
        refine Or.inr ?_
        cases hzy' : divergeIndex z' y with
        | none => exact ⟨y.length, le_refl _, by rw [divergeIndex_cons, hzy']; simp [hb']⟩
        | some k' =>
          exact ⟨k', (divergeIndex_lt_length hzy').le, by rw [divergeIndex_cons, hzy']; rfl⟩
      · refine Or.inl ?_
        cases hzy : divergeIndex z y with
        | none => exact ⟨y.length, le_refl _, by rw [divergeIndex_cons, hzy]; simp [hb]⟩
        | some k' =>
          exact ⟨k', (divergeIndex_lt_length hzy).le, by rw [divergeIndex_cons, hzy]; rfl⟩

/-- `zPath p` and `yPath p` disagree at time `p + 1`: `zPath p` wants `false`
there (its unique `1`-bit was already spent at time `p`), `yPath p` wants
`true` (its permanent switch-over already happened). -/
lemma zPath_ne_yPath_succ (p : ℕ) : zPath p (p + 1) ≠ yPath p (p + 1) := by
  have h1 : zPath p (p + 1) = false := by
    simp only [zPath, decide_eq_false_iff_not]; omega
  have h2 : yPath p (p + 1) = true := by
    simp only [yPath, decide_eq_true_eq]; omega
  rw [h1, h2]; decide

/-- **Lemma 4 (private-index min closed form).** For a string `x` deep enough
(`p + 1 < x.length`) whose divergence from *both* `zPath p` and `yPath p`
(if any) is confined to time `≥ p + 1`, the meet of the two sticky values is
*exactly* the diverged-at-`p+1` closed form. Proof: `zPath p`, `yPath p`
disagree at time `p + 1 < x.length` (`zPath_ne_yPath_succ`), so by
`divergeIndex_some_le_of_disagree` at least one of them has a divergence
`≤ p + 1`; combined with the hypotheses forcing `≥ p + 1`, that one's
divergence is *exactly* `p + 1`, giving its `stickyFun` value exactly the
claimed closed form. The other value dominates it (Step A), so the meet is
this common lower value. -/
theorem min_sticky_private (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (p : ℕ) (x : List Bool)
    (hdeep : p + 1 < x.length)
    (hz : ∀ k, divergeIndex (zPath p) x = some k → p + 1 ≤ k)
    (hy : ∀ k, divergeIndex (yPath p) x = some k → p + 1 ≤ k) :
    stickyFun δ (zPath p) x ⊓ stickyFun δ (yPath p) x
      = (1 - δ) ^ (p + 1) * δ * 2⁻¹ ^ (x.length - p - 2) := by
  have hne : zPath p (p + 1) ≠ yPath p (p + 1) := zPath_ne_yPath_succ p
  rcases divergeIndex_some_le_of_disagree (zPath p) (yPath p) x (p + 1) hdeep hne with
    ⟨k, hk_le, hk_eq⟩ | ⟨k, hk_le, hk_eq⟩
  · have hkeq : k = p + 1 := le_antisymm hk_le (hz k hk_eq)
    subst hkeq
    have hexp : x.length - 1 - (p + 1) = x.length - p - 2 := by omega
    have hzval :
        stickyFun δ (zPath p) x = (1 - δ) ^ (p + 1) * δ * 2⁻¹ ^ (x.length - p - 2) := by
      rw [stickyFun_of_some hk_eq, hexp]
    have hyge :
        (1 - δ) ^ (p + 1) * δ * 2⁻¹ ^ (x.length - p - 2) ≤ stickyFun δ (yPath p) x := by
      rw [← hzval]
      cases hyv : divergeIndex (yPath p) x with
      | none => exact stickyFun_diverged_le_prefix δ hδ (zPath p) x hk_eq (yPath p) hyv
      | some k' => exact stickyFun_diverged_le δ hδ (zPath p) x hk_eq (yPath p) hyv (hy k' hyv)
    rw [hzval]
    exact inf_eq_left.mpr hyge
  · have hkeq : k = p + 1 := le_antisymm hk_le (hy k hk_eq)
    subst hkeq
    have hexp : x.length - 1 - (p + 1) = x.length - p - 2 := by omega
    have hyval :
        stickyFun δ (yPath p) x = (1 - δ) ^ (p + 1) * δ * 2⁻¹ ^ (x.length - p - 2) := by
      rw [stickyFun_of_some hk_eq, hexp]
    have hzge :
        (1 - δ) ^ (p + 1) * δ * 2⁻¹ ^ (x.length - p - 2) ≤ stickyFun δ (zPath p) x := by
      rw [← hyval]
      cases hzv : divergeIndex (zPath p) x with
      | none => exact stickyFun_diverged_le_prefix δ hδ (yPath p) x hk_eq (zPath p) hzv
      | some k' => exact stickyFun_diverged_le δ hδ (yPath p) x hk_eq (zPath p) hzv (hz k' hzv)
    rw [hyval]
    exact inf_eq_right.mpr hzge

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

/-- **Q5 sticky instance — sticky absorption (PROVED: see
`StickyAbsorption.lean`, `stickyAbsorption_holds`; paper proof in
`Q5_STICKY_PROOF.md`, referee verdict CORRECT).** For every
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
The proof is `stickyAbsorption_holds` in `StickyAbsorption.lean`. -/
def StickyAbsorption : Prop :=
  ∀ (δ : ℝ≥0∞) (_hδ0 : δ ≠ 0) (hδ : δ ≤ 2⁻¹)
    (hW : OpenProblems.PosWeights stickyW) (hV : OpenProblems.PosWeights stickyV)
    (hM : (∑' i, stickyM i) ≤ 1),
    DomEquiv
      (mix stickyW (stickyFam δ hδ) hW.1 ⊓ mix stickyV (stickyFam δ hδ) hV.1)
      (mix stickyM (stickyFam δ hδ) hM)

/-! ## Part 8: the collapse identity off *every* non-private index (Lemma 5 recipe, item (iii)) -/

/-- The private index of a string: the first time-position holding a `true`
bit — implemented as the first divergence from the all-`false` path. -/
def privateIdx (x : List Bool) : Option ℕ := divergeIndex (fun _ => false) x

/-- If `x` agrees with `zPath n` at every position through `n` (its
divergence from `zPath n`, if any, is strictly beyond `n`) and `n < x.length`,
then `x`'s private index is exactly `n`: below `n`, `zPath n` (and hence `x`)
matches the all-`false` pattern; at `n`, `x` matches `zPath n`'s `true` bit,
which is the all-`false` path's first disagreement. -/
lemma privateIdx_eq_some_of_zPath_beyond :
    ∀ (x : List Bool) (n : ℕ), n < x.length →
      (∀ k, divergeIndex (zPath n) x = some k → n < k) →
      privateIdx x = some n := by
  intro x
  induction x with
  | nil => intro n hn _; simp at hn
  | cons b y ih =>
    intro n hn hbeyond
    rw [List.length_cons] at hn
    by_cases hlt : n < y.length
    · have hy_hbeyond : ∀ k, divergeIndex (zPath n) y = some k → n < k := by
        intro k hyk
        refine hbeyond k ?_
        rw [divergeIndex_cons, hyk]; rfl
      have hpy : divergeIndex (fun _ => false) y = some n := ih n hlt hy_hbeyond
      show divergeIndex (fun _ => false) (b :: y) = some n
      rw [divergeIndex_cons, hpy]; rfl
    · have hnone : divergeIndex (zPath n) (b :: y) = none := by
        cases hzc : divergeIndex (zPath n) (b :: y) with
        | none => rfl
        | some k =>
          exfalso
          have hkb : k < (b :: y).length := divergeIndex_lt_length hzc
          rw [List.length_cons] at hkb
          have := hbeyond k hzc
          omega
      have hzy_none : divergeIndex (zPath n) y = none := by
        cases hzy : divergeIndex (zPath n) y with
        | none => rfl
        | some k' =>
          exfalso
          have heq2 : divergeIndex (zPath n) (b :: y) = some k' := by
            rw [divergeIndex_cons, hzy]; rfl
          rw [hnone] at heq2; simp at heq2
      have hb : zPath n y.length = b := by
        by_contra hb'
        have heq2 : divergeIndex (zPath n) (b :: y) = some y.length := by
          rw [divergeIndex_cons, hzy_none]; simp [hb']
        rw [hnone] at heq2; simp at heq2
      have hallfalse_y : divergeIndex (fun _ => false) y = none :=
        divergeIndex_eq_none_of_agree (zPath n) (fun _ => false) y
          (fun i _ => by simp only [zPath, decide_eq_false_iff_not]; omega) hzy_none
      have hbtrue : b = true := by
        have hzn : zPath n y.length = true := by
          simp only [zPath, decide_eq_true_eq]; omega
        rw [hzn] at hb; exact hb.symm
      have hnyeq : n = y.length := by omega
      show divergeIndex (fun _ => false) (b :: y) = some n
      rw [hnyeq, divergeIndex_cons, hallfalse_y]
      simp [hbtrue]

/-- **Lemma 5 recipe, item (iii) — the collapse identity off every
non-private index.** For any `n` that is not `x`'s private index, the sticky
values of `zPath n` and `yPath n` at `x` coincide: either the divergence from
`zPath n` (if any) occurs at or before `n` (`stickyFun_z_eq_y_of_diverge_le`),
or `x` cannot see past `n` at all (`x.length ≤ n`, so it agrees with both
paths vacuously), or `x`'s divergence from `zPath n` would sit strictly
beyond `n` — but then `privateIdx_eq_some_of_zPath_beyond` forces
`privateIdx x = some n`, contradicting `hnp`. -/
theorem stickyFun_z_eq_y_off_private (δ : ℝ≥0∞) (n : ℕ) (x : List Bool)
    (hnp : privateIdx x ≠ some n) :
    stickyFun δ (zPath n) x = stickyFun δ (yPath n) x := by
  cases hzn : divergeIndex (zPath n) x with
  | some k =>
    by_cases hk : k ≤ n
    · exact stickyFun_z_eq_y_of_diverge_le δ n x ⟨k, hzn, hk⟩
    · have hk' : n < k := by omega
      exact absurd (privateIdx_eq_some_of_zPath_beyond x n
        (lt_trans hk' (divergeIndex_lt_length hzn)) (fun k' hk'' => by
          rw [hzn] at hk''; injection hk'' with hk3; omega)) hnp
  | none =>
    by_cases hL : x.length ≤ n
    · have hagree : ∀ i, i < x.length → zPath n i = yPath n i :=
        fun i hi => zPath_eq_yPath_of_le n i (by omega)
      have hyn : divergeIndex (yPath n) x = none :=
        divergeIndex_eq_none_of_agree (zPath n) (yPath n) x hagree hzn
      rw [stickyFun_of_none hzn, stickyFun_of_none hyn]
    · exact absurd (privateIdx_eq_some_of_zPath_beyond x n (by omega) (fun k' hk' => by
        rw [hzn] at hk'; simp at hk')) hnp

/-! ## Part 9: the `ξ − m` identity (Lemma 5 recipe) -/

/-- `stickyEWeight n ≤ stickyAWeight n`: same exponent-monotonicity fact as
`MixtureEscape.we_le_wa`. -/
lemma stickyEWeight_le_stickyAWeight (n : ℕ) : stickyEWeight n ≤ stickyAWeight n := by
  unfold stickyEWeight stickyAWeight
  exact pow_le_pow_right_of_le_one' (by rw [ENNReal.inv_le_one]; norm_num) (by omega)

lemma stickyW_even (n : ℕ) : stickyW (2 * n) = stickyAWeight n := by
  have h1 : (2 * n) % 2 = 0 := by omega
  have h2 : (2 * n) / 2 = n := by omega
  show (if (2 * n) % 2 = 0 then stickyAWeight ((2 * n) / 2) else stickyEWeight ((2 * n) / 2))
      = stickyAWeight n
  rw [if_pos h1, h2]

lemma stickyW_odd (n : ℕ) : stickyW (2 * n + 1) = stickyEWeight n := by
  have h2 : (2 * n + 1) / 2 = n := by omega
  show (if (2 * n + 1) % 2 = 0 then stickyAWeight ((2 * n + 1) / 2)
        else stickyEWeight ((2 * n + 1) / 2)) = stickyEWeight n
  rw [if_neg (by omega), h2]

lemma stickyV_even (n : ℕ) : stickyV (2 * n) = stickyEWeight n := by
  have h1 : (2 * n) % 2 = 0 := by omega
  have h2 : (2 * n) / 2 = n := by omega
  show (if (2 * n) % 2 = 0 then stickyEWeight ((2 * n) / 2) else stickyAWeight ((2 * n) / 2))
      = stickyEWeight n
  rw [if_pos h1, h2]

lemma stickyV_odd (n : ℕ) : stickyV (2 * n + 1) = stickyAWeight n := by
  have h2 : (2 * n + 1) / 2 = n := by omega
  show (if (2 * n + 1) % 2 = 0 then stickyEWeight ((2 * n + 1) / 2)
        else stickyAWeight ((2 * n + 1) / 2)) = stickyAWeight n
  rw [if_neg (by omega), h2]

lemma stickyM_even (n : ℕ) : stickyM (2 * n) = stickyEWeight n := by
  have h2 : (2 * n) / 2 = n := by omega
  show stickyEWeight ((2 * n) / 2) = stickyEWeight n
  rw [h2]

lemma stickyM_odd (n : ℕ) : stickyM (2 * n + 1) = stickyEWeight n := by
  have h2 : (2 * n + 1) / 2 = n := by omega
  show stickyEWeight ((2 * n + 1) / 2) = stickyEWeight n
  rw [h2]

/-- The excess of `stickyW` over `stickyM` on the even (`zPath`) slots. -/
noncomputable def stickySA (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (x : List Bool) : ℝ≥0∞ :=
  ∑' n, (stickyAWeight n - stickyEWeight n) * stickyFam δ hδ (2 * n) x

/-- The excess of `stickyV` over `stickyM` on the odd (`yPath`) slots. -/
noncomputable def stickySB (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (x : List Bool) : ℝ≥0∞ :=
  ∑' n, (stickyAWeight n - stickyEWeight n) * stickyFam δ hδ (2 * n + 1) x

/-- **Stage 2 (`W` side).** `mix stickyW stickyFam` is the plain mixture
`mix stickyM stickyFam` plus the excess `stickySA` living on the even
(`zPath`) slots: even/odd split (`tsum_even_add_odd`), `stickyW`/`stickyM`
agree on the odd slots (both `stickyEWeight`), and on the even slots
`stickyAWeight n = stickyEWeight n + (stickyAWeight n - stickyEWeight n)`. -/
theorem stickyW_eq_m_add (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (hW : ∑' i, stickyW i ≤ 1)
    (hM : ∑' i, stickyM i ≤ 1) (x : List Bool) :
    mix stickyW (stickyFam δ hδ) hW x
      = mix stickyM (stickyFam δ hδ) hM x + stickySA δ hδ x := by
  show (∑' i, stickyW i * stickyFam δ hδ i x)
      = (∑' i, stickyM i * stickyFam δ hδ i x) + stickySA δ hδ x
  have hWsplit : (∑' n, stickyW (2 * n) * stickyFam δ hδ (2 * n) x)
      + ∑' n, stickyW (2 * n + 1) * stickyFam δ hδ (2 * n + 1) x
      = ∑' i, stickyW i * stickyFam δ hδ i x :=
    tsum_even_add_odd (f := fun i => stickyW i * stickyFam δ hδ i x) ENNReal.summable ENNReal.summable
  have hMsplit : (∑' n, stickyM (2 * n) * stickyFam δ hδ (2 * n) x)
      + ∑' n, stickyM (2 * n + 1) * stickyFam δ hδ (2 * n + 1) x
      = ∑' i, stickyM i * stickyFam δ hδ i x :=
    tsum_even_add_odd (f := fun i => stickyM i * stickyFam δ hδ i x) ENNReal.summable ENNReal.summable
  rw [← hWsplit, ← hMsplit]
  simp only [stickyW_even, stickyW_odd, stickyM_even, stickyM_odd]
  unfold stickySA
  have hCD : (∑' n, stickyEWeight n * stickyFam δ hδ (2 * n) x)
      + ∑' n, (stickyAWeight n - stickyEWeight n) * stickyFam δ hδ (2 * n) x
      = ∑' n, stickyAWeight n * stickyFam δ hδ (2 * n) x := by
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun n => ?_
    rw [← add_mul, add_comm (stickyEWeight n), tsub_add_cancel_of_le (stickyEWeight_le_stickyAWeight n)]
  calc (∑' n, stickyAWeight n * stickyFam δ hδ (2 * n) x)
        + ∑' n, stickyEWeight n * stickyFam δ hδ (2 * n + 1) x
      = ((∑' n, stickyEWeight n * stickyFam δ hδ (2 * n) x)
          + ∑' n, (stickyAWeight n - stickyEWeight n) * stickyFam δ hδ (2 * n) x)
        + ∑' n, stickyEWeight n * stickyFam δ hδ (2 * n + 1) x := by rw [hCD]
    _ = ((∑' n, stickyEWeight n * stickyFam δ hδ (2 * n) x)
          + ∑' n, stickyEWeight n * stickyFam δ hδ (2 * n + 1) x)
        + ∑' n, (stickyAWeight n - stickyEWeight n) * stickyFam δ hδ (2 * n) x := by ring

/-- **Stage 2 (`V` side).** Symmetric to `stickyW_eq_m_add`, with the excess
`stickySB` living on the odd (`yPath`) slots instead. -/
theorem stickyV_eq_m_add (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (hV : ∑' i, stickyV i ≤ 1)
    (hM : ∑' i, stickyM i ≤ 1) (x : List Bool) :
    mix stickyV (stickyFam δ hδ) hV x
      = mix stickyM (stickyFam δ hδ) hM x + stickySB δ hδ x := by
  show (∑' i, stickyV i * stickyFam δ hδ i x)
      = (∑' i, stickyM i * stickyFam δ hδ i x) + stickySB δ hδ x
  have hVsplit : (∑' n, stickyV (2 * n) * stickyFam δ hδ (2 * n) x)
      + ∑' n, stickyV (2 * n + 1) * stickyFam δ hδ (2 * n + 1) x
      = ∑' i, stickyV i * stickyFam δ hδ i x :=
    tsum_even_add_odd (f := fun i => stickyV i * stickyFam δ hδ i x) ENNReal.summable ENNReal.summable
  have hMsplit : (∑' n, stickyM (2 * n) * stickyFam δ hδ (2 * n) x)
      + ∑' n, stickyM (2 * n + 1) * stickyFam δ hδ (2 * n + 1) x
      = ∑' i, stickyM i * stickyFam δ hδ i x :=
    tsum_even_add_odd (f := fun i => stickyM i * stickyFam δ hδ i x) ENNReal.summable ENNReal.summable
  rw [← hVsplit, ← hMsplit]
  simp only [stickyV_even, stickyV_odd, stickyM_even, stickyM_odd]
  unfold stickySB
  have hCD : (∑' n, stickyEWeight n * stickyFam δ hδ (2 * n + 1) x)
      + ∑' n, (stickyAWeight n - stickyEWeight n) * stickyFam δ hδ (2 * n + 1) x
      = ∑' n, stickyAWeight n * stickyFam δ hδ (2 * n + 1) x := by
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun n => ?_
    rw [← add_mul, add_comm (stickyEWeight n), tsub_add_cancel_of_le (stickyEWeight_le_stickyAWeight n)]
  calc (∑' n, stickyEWeight n * stickyFam δ hδ (2 * n) x)
        + ∑' n, stickyAWeight n * stickyFam δ hδ (2 * n + 1) x
      = (∑' n, stickyEWeight n * stickyFam δ hδ (2 * n) x)
        + ((∑' n, stickyEWeight n * stickyFam δ hδ (2 * n + 1) x)
            + ∑' n, (stickyAWeight n - stickyEWeight n) * stickyFam δ hδ (2 * n + 1) x) := by
          rw [hCD]
    _ = ((∑' n, stickyEWeight n * stickyFam δ hδ (2 * n) x)
          + ∑' n, stickyEWeight n * stickyFam δ hδ (2 * n + 1) x)
        + ∑' n, (stickyAWeight n - stickyEWeight n) * stickyFam δ hδ (2 * n + 1) x := by ring

/-- **Stage 3 (assembly): the `ξ − m` identity.** The meet of the two
crossed mixtures is the plain mixture `m` plus the meet of the two excesses
`stickySA`, `stickySB` — `min_add_add_left` (a common-summand pulls out of a
`min`) applied to Stage 2's two decompositions. This is Lemma 5 of
`Q5_STICKY_PROOF.md`, stopping short of the further `Σ`/`Δ` tsum-split at the
private index (future work). -/
theorem xi_eq_m_add_min (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (hW : ∑' i, stickyW i ≤ 1)
    (hV : ∑' i, stickyV i ≤ 1) (hM : ∑' i, stickyM i ≤ 1) (x : List Bool) :
    (mix stickyW (stickyFam δ hδ) hW ⊓ mix stickyV (stickyFam δ hδ) hV) x
      = mix stickyM (stickyFam δ hδ) hM x + (stickySA δ hδ x ⊓ stickySB δ hδ x) := by
  rw [inf_apply, stickyW_eq_m_add δ hδ hW hM x, stickyV_eq_m_add δ hδ hV hM x,
    min_add_add_left]

/-- `stickyFam`'s even slots are the `zPath` sticky measures. -/
lemma stickyFam_even (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (n : ℕ) (x : List Bool) :
    stickyFam δ hδ (2 * n) x = sticky δ hδ (zPath n) x := by
  have h1 : (2 * n) % 2 = 0 := by omega
  have h2 : (2 * n) / 2 = n := by omega
  show (if (2 * n) % 2 = 0 then sticky δ hδ (zPath ((2 * n) / 2))
        else sticky δ hδ (yPath ((2 * n) / 2))) x = sticky δ hδ (zPath n) x
  rw [if_pos h1, h2]

/-- `stickyFam`'s odd slots are the `yPath` sticky measures. -/
lemma stickyFam_odd (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (n : ℕ) (x : List Bool) :
    stickyFam δ hδ (2 * n + 1) x = sticky δ hδ (yPath n) x := by
  have h2 : (2 * n + 1) / 2 = n := by omega
  show (if (2 * n + 1) % 2 = 0 then sticky δ hδ (zPath ((2 * n + 1) / 2))
        else sticky δ hδ (yPath ((2 * n + 1) / 2))) x = sticky δ hδ (yPath n) x
  rw [if_neg (by omega), h2]

/-- `(c * a) ⊓ (c * b) = c * (a ⊓ b)`: scalar multiplication distributes over
`⊓` in `ℝ≥0∞` (proved directly by cases on which of `a`, `b` is smaller). -/
lemma mul_inf_eq (c a b : ℝ≥0∞) : c * a ⊓ c * b = c * (a ⊓ b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_left' h c)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_left' h c)]

/-- **Lemma 5, final step: splitting the excess `min` at the private index.**
`stickySA ⊓ stickySB` is the common tail `T` (the excess-weighted sticky mass
away from the private index `p`, where `zPath`/`yPath` already agree by
`stickyFun_z_eq_y_off_private`) plus the excess weight at `p` times the *min*
of the two `p`-components — the one place `zPath p`, `yPath p` can genuinely
differ. -/
theorem min_excess_split (δ : ℝ≥0∞) (hδ : δ ≤ 2⁻¹) (x : List Bool) (p : ℕ)
    (hp : privateIdx x = some p) :
    stickySA δ hδ x ⊓ stickySB δ hδ x
      = (∑' n, if n = p then 0 else (stickyAWeight n - stickyEWeight n) * sticky δ hδ (zPath n) x)
        + (stickyAWeight p - stickyEWeight p)
            * (sticky δ hδ (zPath p) x ⊓ sticky δ hδ (yPath p) x) := by
  have hTeq : ∀ n, n ≠ p →
      (stickyAWeight n - stickyEWeight n) * sticky δ hδ (zPath n) x
        = (stickyAWeight n - stickyEWeight n) * sticky δ hδ (yPath n) x := by
    intro n hn
    have hnp : privateIdx x ≠ some n := by
      rw [hp]; intro hcon; exact hn (Option.some_inj.mp hcon).symm
    have hz := stickyFun_z_eq_y_off_private δ n x hnp
    rw [sticky_apply, sticky_apply, hz]
  have hSA : stickySA δ hδ x
      = (stickyAWeight p - stickyEWeight p) * sticky δ hδ (zPath p) x
        + ∑' n, if n = p then 0 else (stickyAWeight n - stickyEWeight n) * sticky δ hδ (zPath n) x := by
    show (∑' n, (stickyAWeight n - stickyEWeight n) * stickyFam δ hδ (2 * n) x) = _
    simp only [stickyFam_even]
    simpa using ENNReal.tsum_eq_add_tsum_ite
      (f := fun n => (stickyAWeight n - stickyEWeight n) * sticky δ hδ (zPath n) x) p
  have hSB : stickySB δ hδ x
      = (stickyAWeight p - stickyEWeight p) * sticky δ hδ (yPath p) x
        + ∑' n, if n = p then 0 else (stickyAWeight n - stickyEWeight n) * sticky δ hδ (zPath n) x := by
    have hSB0 : stickySB δ hδ x
        = (stickyAWeight p - stickyEWeight p) * sticky δ hδ (yPath p) x
          + ∑' n, if n = p then 0 else (stickyAWeight n - stickyEWeight n) * sticky δ hδ (yPath n) x := by
      show (∑' n, (stickyAWeight n - stickyEWeight n) * stickyFam δ hδ (2 * n + 1) x) = _
      simp only [stickyFam_odd]
      simpa using ENNReal.tsum_eq_add_tsum_ite
        (f := fun n => (stickyAWeight n - stickyEWeight n) * sticky δ hδ (yPath n) x) p
    rw [hSB0]
    congr 1
    refine tsum_congr fun n => ?_
    by_cases hn : n = p
    · simp [hn]
    · simp only [hn, if_neg, if_false]
      exact (hTeq n hn).symm
  rw [hSA, hSB, add_comm ((stickyAWeight p - stickyEWeight p) * sticky δ hδ (zPath p) x),
    add_comm ((stickyAWeight p - stickyEWeight p) * sticky δ hδ (yPath p) x), min_add_add_left,
    mul_inf_eq]

/-! ## Part 10: series bounds feeding Lemmas 6-8 -/

/-- `∑' n, (1-δ)^n = δ⁻¹` for `δ ∈ (0,1]`: the geometric series with ratio
`1 - δ`, using `1 - (1 - δ) = δ`. -/
theorem tsum_one_sub_pow (δ : ℝ≥0∞) (hδ0 : δ ≠ 0) (hδ : δ ≤ 1) :
    ∑' n, (1 - δ) ^ n = δ⁻¹ := by
  rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top hδ]

/-- The geometric tail of `stickyAWeight`: `∑_{n} a_{n+j+1} = a_j`. -/
lemma tsum_stickyAWeight_tail (j : ℕ) :
    ∑' n, stickyAWeight (n + j + 1) = stickyAWeight j := by
  have h : ∑' n : ℕ, stickyAWeight (n + j + 1)
      = (2⁻¹ : ℝ≥0∞) ^ (j + 3) * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    unfold stickyAWeight
    rw [show n + j + 1 + 2 = (j + 3) + n from by omega, pow_add]
  rw [h, ENNReal.tsum_geometric_two]
  unfold stickyAWeight
  rw [show j + 3 = (j + 2) + 1 from by omega, pow_succ, mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

end Semimeasure
