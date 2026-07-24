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
import SemimeasureTheory.CountableBarrier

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

/-! ## The Problem-2.7 lower-bound layer (`docs/P27_NOTE.md`)

Hutter's Problem 2.7 asks for a *lower* bound on the prediction error of
the normalized universal predictor `M_norm`, "similar to the one given for
`M`" (`M(x̄_t|x_{<t}) ≥ 2^{-K(t)}`).  The computability-free core of the
resolution proposed in `docs/P27_NOTE.md` is machine-checked here:

* **Lemma N** (`cond_normalize_ge`, `normalize_cond_cross`,
  `cond_le_normalize_cond`): Solomonoff normalization can only *raise*
  one-step posteriors — same numerator, smaller denominator, by the
  defining semimeasure inequality `succMass ν x ≤ ν x`.  Consequently any
  lower bound on `M`'s one-step posterior transfers to `M_norm` verbatim,
  with the same witnesses and the same constant.
* **The relativized floor** (`flip_floor`, `cond_floor`,
  `cond_floor_normalize`, `mix_cond_floor`): the inequality chain of the
  note's Theorem S, Step 3, with the effective ingredients replaced by
  hypotheses — the weight `c₁` of a "coin-flip" component stands in for
  `2^{-K(ν_t)}`, and the bounded-ratio hypothesis `ρ x ≤ c₂ * μ x` stands
  in for Martin-Löf randomness of the history (Levin's characterization).
  What remains outside the formalization is exactly the computability
  layer: `K(t)`, enumerability of the coin-flip family, and the
  Martin-Löf test of the note's Step 2. -/

/-- **Lemma N (division form).**  The normalized one-step posterior
`ν(xb)/succMass` dominates the raw posterior `ν(xb)/ν(x)`: same numerator,
smaller denominator (`succMass_le`).  Unconditional — `ℝ≥0∞` division
conventions handle the degenerate denominators. -/
theorem cond_normalize_ge (ν : Semimeasure) (b : Bool) (x : List Bool) :
    ν (b :: x) / ν x ≤ ν (b :: x) / succMass ν x :=
  ENNReal.div_le_div_left (ν.succMass_le x) _

/-- **Lemma N (cross-multiplied form)**, division-free. -/
theorem normalize_cond_cross (ν : Semimeasure) (b : Bool) (x : List Bool) :
    normalize ν x * ν (b :: x) ≤ normalize ν (b :: x) * ν x := by
  rw [normalize_cons]
  by_cases hS : succMass ν x = 0
  · have hb : ν (b :: x) = 0 :=
      le_zero_iff.1 (hS ▸ ν.apply_le_succMass b x)
    simp [hb]
  · have hstep : ν (b :: x) ≤ ν (b :: x) / succMass ν x * ν x := by
      calc ν (b :: x)
          = ν (b :: x) / succMass ν x * succMass ν x :=
            (ENNReal.div_mul_cancel hS (ν.succMass_ne_top x)).symm
        _ ≤ ν (b :: x) / succMass ν x * ν x :=
            mul_le_mul_right (ν.succMass_le x) _
    calc normalize ν x * ν (b :: x)
        ≤ normalize ν x * (ν (b :: x) / succMass ν x * ν x) :=
          mul_le_mul_right hstep _
      _ = normalize ν x * (ν (b :: x) / succMass ν x) * ν x := by ring

/-- The one-step posterior of `normalize ν` is exactly the
survival-conditioned ratio `ν(xb)/succMass ν x` (whenever the history has
positive normalized mass). -/
theorem normalize_cond_eq (ν : Semimeasure) (b : Bool) (x : List Bool)
    (hx : normalize ν x ≠ 0) :
    normalize ν (b :: x) / normalize ν x = ν (b :: x) / succMass ν x := by
  rw [normalize_cons, mul_comm, div_eq_mul_inv, mul_assoc,
    ENNReal.mul_inv_cancel hx ((normalize ν).ne_top x), mul_one]

/-- **Lemma N (posterior-ratio form).**  The one-step posterior of
`normalize ν` dominates that of `ν` at every history and both bits: any
lower bound on `ν`'s posterior transfers to `normalize ν` verbatim. -/
theorem cond_le_normalize_cond (ν : Semimeasure) (b : Bool) (x : List Bool)
    (hx : normalize ν x ≠ 0) :
    ν (b :: x) / ν x ≤ normalize ν (b :: x) / normalize ν x := by
  rw [normalize_cond_eq ν b x hx]
  exact cond_normalize_ge ν b x

/-- **Relativized Problem-2.7 floor, dominance step.**  If `ρ` dominates a
component `ν` with weight `c₁` (the stand-in for `2^{-K(ν_t)}`) and `ν`
places at least `μ(x)/2` on the continuation `x·b` (the coin-flip
property — true for *both* bits, in particular the wrong one), then
`ρ(x·b) ≥ c₁·μ(x)/2`. -/
theorem flip_floor (ρ ν μ : Semimeasure) (c₁ : ℝ≥0∞)
    (hdom : ∀ y, c₁ * ν y ≤ ρ y) (x : List Bool) (b : Bool)
    (hflip : 2⁻¹ * μ x ≤ ν (b :: x)) :
    c₁ * 2⁻¹ * μ x ≤ ρ (b :: x) :=
  calc c₁ * 2⁻¹ * μ x = c₁ * (2⁻¹ * μ x) := by ring
    _ ≤ c₁ * ν (b :: x) := mul_le_mul_right hflip _
    _ ≤ ρ (b :: x) := hdom _

/-- **Relativized Problem-2.7 floor, conditional form.**  Adding the
bounded-ratio hypothesis `ρ x ≤ c₂·μ x` — the dominance-order surrogate
for "`x` is a μ-random history" (Levin: `sup_n M(ω_{<n})/μ(ω_{<n}) < ∞`
iff `ω` is μ-ML-random) — yields the one-step posterior floor
`ρ(b|x) ≥ c₁/(2c₂)`, the exact inequality chain of Theorem S, Step 3 in
`docs/P27_NOTE.md`. -/
theorem cond_floor (ρ ν μ : Semimeasure) (c₁ c₂ : ℝ≥0∞)
    (hdom : ∀ y, c₁ * ν y ≤ ρ y) (x : List Bool) (b : Bool)
    (hμx : μ x ≠ 0)
    (hflip : 2⁻¹ * μ x ≤ ν (b :: x)) (hratio : ρ x ≤ c₂ * μ x) :
    c₁ * 2⁻¹ / c₂ ≤ ρ (b :: x) / ρ x := by
  have hμt : μ x ≠ ∞ := μ.ne_top x
  calc c₁ * 2⁻¹ / c₂
      = c₁ * 2⁻¹ * μ x / (c₂ * μ x) := by
        rw [ENNReal.mul_div_mul_right _ _ hμx hμt]
    _ ≤ ρ (b :: x) / (c₂ * μ x) :=
        ENNReal.div_le_div_right (flip_floor ρ ν μ c₁ hdom x b hflip) _
    _ ≤ ρ (b :: x) / ρ x :=
        ENNReal.div_le_div_left hratio _

/-- **Relativized Problem-2.7 floor for the normalized predictor.**  The
same floor holds for the *normalized* one-step posterior — this is Lemma N
composed with `cond_floor`, i.e. the machine-checked skeleton of the
note's main claim: the `2^{-K(t)}`-type lower bound survives Solomonoff
normalization with the identical constant. -/
theorem cond_floor_normalize (ρ ν μ : Semimeasure) (c₁ c₂ : ℝ≥0∞)
    (hdom : ∀ y, c₁ * ν y ≤ ρ y) (x : List Bool) (b : Bool)
    (hμx : μ x ≠ 0)
    (hflip : 2⁻¹ * μ x ≤ ν (b :: x)) (hratio : ρ x ≤ c₂ * μ x)
    (hx : normalize ρ x ≠ 0) :
    c₁ * 2⁻¹ / c₂ ≤ normalize ρ (b :: x) / normalize ρ x :=
  le_trans (cond_floor ρ ν μ c₁ c₂ hdom x b hμx hflip hratio)
    (cond_le_normalize_cond ρ b x hx)

/-- **The floor for mixtures**, weights made explicit: if the `j`-th
component of a mixture is a coin-flip component at `(x, b)`, the mixture's
(raw and normalized) posterior at `(x, b)` is at least `w j/(2c₂)` — the
weight `w j` playing exactly the role of `2^{-K(t)}` in the effective
instantiation. -/
theorem mix_cond_floor (w : ℕ → ℝ≥0∞) (F : ℕ → Semimeasure)
    (hw : ∑' i, w i ≤ 1) (μ : Semimeasure) (c₂ : ℝ≥0∞)
    (j : ℕ) (x : List Bool) (b : Bool)
    (hμx : μ x ≠ 0)
    (hflip : 2⁻¹ * μ x ≤ F j (b :: x))
    (hratio : mix w F hw x ≤ c₂ * μ x) :
    w j * 2⁻¹ / c₂ ≤ mix w F hw (b :: x) / mix w F hw x :=
  cond_floor (mix w F hw) (F j) μ (w j) c₂
    (fun y => le_mix w F hw j y) x b hμx hflip hratio

/-! ### A fully concrete instance: single-bit corruptions of a path

The note's Theorem D, dominance-relativized and machine-checked end to end:
take any path `z` (the "computable sequence"), the family of its
*single-bit corruptions* `flipSeq z j` (the `λ_t` of the note — determinism
makes the coin-flip property hold with mass `1 ≥ 2⁻¹`), and any subconvex
weights `w` (the `2^{-K(t)}` surrogate).  Then after every correct history
`z_{<t}`, the mixture's posterior — raw *and* normalized — on the *wrong*
bit `!(z t)` is at least `w t / 2`.  No hypotheses remain: the
bounded-ratio condition is free because the reference `diracPath z` has
mass `1` on its own prefixes. -/

/-- If `z'` agrees with `z` at every time `< n`, then the length-`n` prefix
of `z` is also a prefix of `z'`. -/
lemma isPrefixOf_prefixList_of_agree {z z' : ℕ → Bool} :
    ∀ n : ℕ, (∀ i, i < n → z' i = z i) → IsPrefixOf z' (prefixList z n)
  | 0, _ => trivial
  | n + 1, h => by
    simp only [prefixList, IsPrefixOf, prefixList_length]
    exact ⟨isPrefixOf_prefixList_of_agree n fun i hi => h i (by omega),
      h n (by omega)⟩

/-- The single-bit corruption of the path `z` at time `t`. -/
def flipSeq (z : ℕ → Bool) (t : ℕ) : ℕ → Bool := fun i =>
  if i = t then !(z i) else z i

lemma isPrefixOf_flipSeq_prefixList (z : ℕ → Bool) (t : ℕ) :
    IsPrefixOf (flipSeq z t) (prefixList z t) :=
  isPrefixOf_prefixList_of_agree t fun i hi => if_neg (by omega)

lemma isPrefixOf_flipSeq_cons (z : ℕ → Bool) (t : ℕ) :
    IsPrefixOf (flipSeq z t) ((!(z t)) :: prefixList z t) := by
  simp only [IsPrefixOf, prefixList_length]
  exact ⟨isPrefixOf_flipSeq_prefixList z t, if_pos rfl⟩

/-- **Concrete Theorem-D instance, raw posterior.**  For the mixture over
all single-bit corruptions of `z`, the posterior of the wrong bit after
the correct length-`t` history is at least `w t / 2`. -/
theorem flip_mix_cond_floor (z : ℕ → Bool) (w : ℕ → ℝ≥0∞)
    (hw : ∑' i, w i ≤ 1) (t : ℕ) :
    w t * 2⁻¹
      ≤ mix w (fun j => diracPath (flipSeq z j)) hw ((!(z t)) :: prefixList z t)
        / mix w (fun j => diracPath (flipSeq z j)) hw (prefixList z t) := by
  have hμx : diracPath z (prefixList z t) ≠ 0 := by
    rw [diracPath_prefixList]; exact one_ne_zero
  have hflip : 2⁻¹ * diracPath z (prefixList z t)
      ≤ diracPath (flipSeq z t) ((!(z t)) :: prefixList z t) := by
    rw [diracPath_prefixList, mul_one, diracPath_apply,
      if_pos (isPrefixOf_flipSeq_cons z t)]
    exact ENNReal.inv_le_one.mpr one_le_two
  have hratio : mix w (fun j => diracPath (flipSeq z j)) hw (prefixList z t)
      ≤ 1 * diracPath z (prefixList z t) := by
    rw [diracPath_prefixList, mul_one]
    exact (mix w (fun j => diracPath (flipSeq z j)) hw).le_one _
  have h := mix_cond_floor w (fun j => diracPath (flipSeq z j)) hw
    (diracPath z) 1 t (prefixList z t) (!(z t)) hμx hflip hratio
  rwa [div_one] at h

/-- **Concrete Theorem-D instance, normalized posterior** — the
machine-checked shape of the note's answer to Problem 2.7: the wrong-bit
floor survives Solomonoff normalization with the identical constant
`w t / 2`, the weight of the time-`t` corruption component standing in for
`2^{-K(t)}`. -/
theorem flip_mix_cond_floor_normalize (z : ℕ → Bool) (w : ℕ → ℝ≥0∞)
    (hw : ∑' i, w i ≤ 1) (t : ℕ) (hwt : w t ≠ 0) :
    w t * 2⁻¹
      ≤ normalize (mix w (fun j => diracPath (flipSeq z j)) hw)
          ((!(z t)) :: prefixList z t)
        / normalize (mix w (fun j => diracPath (flipSeq z j)) hw)
            (prefixList z t) := by
  have hρx : mix w (fun j => diracPath (flipSeq z j)) hw (prefixList z t) ≠ 0 := by
    have hcomp := le_mix w (fun j => diracPath (flipSeq z j)) hw t (prefixList z t)
    rw [diracPath_apply, if_pos (isPrefixOf_flipSeq_prefixList z t), mul_one] at hcomp
    exact fun h0 => hwt (le_zero_iff.1 (h0 ▸ hcomp))
  have hx : normalize (mix w (fun j => diracPath (flipSeq z j)) hw)
      (prefixList z t) ≠ 0 :=
    fun h0 => hρx (le_zero_iff.1
      (h0 ▸ le_normalize (mix w (fun j => diracPath (flipSeq z j)) hw) (prefixList z t)))
  exact le_trans (flip_mix_cond_floor z w hw t)
    (cond_le_normalize_cond _ (!(z t)) (prefixList z t) hx)

/-! ### Theorem U's core: the coin-splice of a semimeasure

`docs/P27_NOTE.md` §2b: the strongest form of the Problem-2.7 lower bound
takes the reference to be `M` *itself* — dominate the "coin-splice"
component `T_n` = (`M` up to level `n`, fair coin afterwards).  Here the
splice is constructed for an arbitrary semimeasure and the resulting
posterior floor — valid at **every** history of length `n`, raw and
normalized — is proved.  In the effective instantiation `c₁` is
`2^{-K(n)-O(1)}`, the weight universality grants the splice (an enumerable
semimeasure of complexity `K(n) + O(1)`). -/

/-- The value function of the coin-splice: `ρ` on strings of length `≤ n`,
a fair coin afterwards (the surviving mass of the level-`n` truncation is
spread evenly over all extensions). -/
noncomputable def coinSpliceFun (ρ : Semimeasure) (n : ℕ) (x : List Bool) : ℝ≥0∞ :=
  if x.length ≤ n then ρ x else ρ (x.drop (x.length - n)) * 2⁻¹ ^ (x.length - n)

lemma coinSpliceFun_of_le (ρ : Semimeasure) (n : ℕ) {x : List Bool}
    (h : x.length ≤ n) : coinSpliceFun ρ n x = ρ x := by
  unfold coinSpliceFun
  rw [if_pos h]

/-- One-step recursion past the splice level: each bit halves the mass. -/
lemma coinSpliceFun_cons_of_ge (ρ : Semimeasure) (n : ℕ) (x : List Bool)
    (h : n ≤ x.length) (b : Bool) :
    coinSpliceFun ρ n (b :: x) = coinSpliceFun ρ n x * 2⁻¹ := by
  unfold coinSpliceFun
  rw [if_neg (by rw [List.length_cons]; omega)]
  by_cases hx : x.length ≤ n
  · have hxn : x.length = n := le_antisymm hx h
    rw [if_pos hx, show (b :: x).length - n = 1 by rw [List.length_cons]; omega]
    rw [List.drop_succ_cons, List.drop_zero, pow_one]
  · rw [if_neg hx,
      show (b :: x).length - n = (x.length - n) + 1 by rw [List.length_cons]; omega,
      List.drop_succ_cons, pow_succ]
    ring

/-- The coin-splice of `ρ` at level `n`, as a semimeasure. -/
noncomputable def coinSplice (ρ : Semimeasure) (n : ℕ) : Semimeasure where
  toFun := coinSpliceFun ρ n
  root_le_one' := by
    show coinSpliceFun ρ n [] ≤ 1
    rw [coinSpliceFun_of_le ρ n (by simp : ([] : List Bool).length ≤ n)]
    exact ρ.root_le_one
  superadditive' := by
    intro x
    show coinSpliceFun ρ n (false :: x) + coinSpliceFun ρ n (true :: x)
      ≤ coinSpliceFun ρ n x
    by_cases h : n ≤ x.length
    · rw [coinSpliceFun_cons_of_ge ρ n x h false, coinSpliceFun_cons_of_ge ρ n x h true,
        ← mul_add]
      have h2 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
        rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
      rw [h2, mul_one]
    · rw [not_le] at h
      rw [coinSpliceFun_of_le ρ n (by rw [List.length_cons]; omega),
        coinSpliceFun_of_le ρ n (by rw [List.length_cons]; omega),
        coinSpliceFun_of_le ρ n (by omega)]
      exact ρ.superadditive x

@[simp] lemma coinSplice_apply (ρ : Semimeasure) (n : ℕ) (x : List Bool) :
    coinSplice ρ n x = coinSpliceFun ρ n x := rfl

/-- At a history of exactly the splice length, the splice puts mass
`ρ(x)/2` on **both** continuations — the coin-flip property with the
reference equal to `ρ` itself. -/
lemma coinSplice_cons_flip (ρ : Semimeasure) (n : ℕ) (x : List Bool)
    (hx : x.length = n) (b : Bool) :
    coinSplice ρ n (b :: x) = ρ x * 2⁻¹ := by
  rw [coinSplice_apply, coinSpliceFun_cons_of_ge ρ n x (le_of_eq hx.symm) b,
    coinSpliceFun_of_le ρ n (le_of_eq hx)]

/-- **Theorem U, relativized core (`docs/P27_NOTE.md` §2b).**  If `ρ`
dominates its own coin-splice at `n` with weight `c₁` — which universality
grants every sense-(a) universal semimeasure with `c₁ = 2^{-K(n)-O(1)}`,
the splice being enumerable of complexity `K(n)+O(1)` — then at **every**
history of length `n`, both one-step posteriors of both bits, raw and
Solomonoff-normalized, are at least `c₁/2`.  No randomness, reference
measure, or bounded-ratio hypothesis remains: the reference is `ρ`
itself. -/
theorem coinSplice_cond_floor (ρ : Semimeasure) (n : ℕ) (c₁ : ℝ≥0∞)
    (hdom : ∀ y, c₁ * coinSplice ρ n y ≤ ρ y)
    (x : List Bool) (hx : x.length = n) (hρx : ρ x ≠ 0) (b : Bool) :
    c₁ * 2⁻¹ ≤ ρ (b :: x) / ρ x ∧
      c₁ * 2⁻¹ ≤ normalize ρ (b :: x) / normalize ρ x := by
  have hflip : 2⁻¹ * ρ x ≤ coinSplice ρ n (b :: x) := by
    rw [coinSplice_cons_flip ρ n x hx b, mul_comm]
  have hratio : ρ x ≤ 1 * ρ x := by rw [one_mul]
  have h1 := cond_floor ρ (coinSplice ρ n) ρ c₁ 1 hdom x b hρx hflip hratio
  rw [div_one] at h1
  have hnx : normalize ρ x ≠ 0 :=
    fun h0 => hρx (le_zero_iff.1 (h0 ▸ le_normalize ρ x))
  exact ⟨h1, le_trans h1 (cond_le_normalize_cond ρ b x hnx)⟩

end Semimeasure
