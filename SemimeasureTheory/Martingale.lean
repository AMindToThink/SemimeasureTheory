/-
# The martingale correspondence

The third face of a semimeasure: `d x = 2^|x| · ν x` is a nonnegative
supermartingale for the uniform ("fair coin") process, with initial capital
`≤ 1`, and this is an order-isomorphism.  Under this correspondence:

* the superadditivity defect becomes the supermartingale's expected loss —
  betting strategies that may burn capital;
* Levin–Schnorr / algorithmic randomness tests translate into dominance
  statements about semimeasures;
* Solomonoff's `M` becomes the universal betting strategy against the
  uniform environment.

Main result: `Semimeasure.martingaleEquiv` — the order isomorphism between
semimeasures and supermartingales with unit initial capital.
-/

import SemimeasureTheory.Defs

open scoped ENNReal

/-- A nonnegative supermartingale over the fair-coin filtration on binary
strings, with initial capital at most one: the average of the two successor
values is at most the current value.  (String convention as in
`Semimeasure`: newest bit at the head.) -/
structure Supermartingale where
  toFun : List Bool → ℝ≥0∞
  root_le_one' : toFun [] ≤ 1
  supermartingale' : ∀ x : List Bool,
    toFun (false :: x) + toFun (true :: x) ≤ 2 * toFun x

namespace Supermartingale

instance : FunLike Supermartingale (List Bool) ℝ≥0∞ where
  coe := toFun
  coe_injective := by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h
    simpa using h

lemma root_le_one (d : Supermartingale) : d [] ≤ 1 := d.root_le_one'

lemma supermartingale (d : Supermartingale) (x : List Bool) :
    d (false :: x) + d (true :: x) ≤ 2 * d x := d.supermartingale' x

instance : PartialOrder Supermartingale where
  le d e := ∀ x, d x ≤ e x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := le_trans (h₁ x) (h₂ x)
  le_antisymm d e h₁ h₂ := DFunLike.coe_injective <| funext fun x =>
    le_antisymm (h₁ x) (h₂ x)

lemma le_def {d e : Supermartingale} : d ≤ e ↔ ∀ x, d x ≤ e x := Iff.rfl

/-- A supermartingale's capital is bounded by `2^|x|` (starting from unit
capital, fair-coin betting can at most double per step). -/
lemma le_two_pow (d : Supermartingale) (x : List Bool) :
    d x ≤ 2 ^ x.length := by
  induction x with
  | nil => simpa using d.root_le_one
  | cons b x ih =>
    have h : d (b :: x) ≤ 2 * d x := by
      refine le_trans ?_ (d.supermartingale x)
      cases b
      · exact le_add_right le_rfl
      · exact le_add_left le_rfl
    calc d (b :: x) ≤ 2 * d x := h
      _ ≤ 2 * 2 ^ x.length := mul_le_mul_left' ih 2
      _ = 2 ^ (b :: x).length := by
          rw [List.length_cons, pow_succ, mul_comm]

end Supermartingale

namespace Semimeasure

lemma ennreal_two_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num

lemma ennreal_two_ne_top : (2 : ℝ≥0∞) ≠ ∞ := by
  simp

lemma inv_two_mul_two : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
  ENNReal.inv_mul_cancel ennreal_two_ne_zero ennreal_two_ne_top

/-- The betting strategy associated to a semimeasure:
`d x = 2^|x| · ν x`. -/
noncomputable def toSupermartingale (ν : Semimeasure) : Supermartingale where
  toFun x := 2 ^ x.length * ν x
  root_le_one' := by simpa using ν.root_le_one
  supermartingale' := by
    intro x
    simp only [List.length_cons, pow_succ]
    calc 2 ^ x.length * 2 * ν (false :: x) + 2 ^ x.length * 2 * ν (true :: x)
        = 2 * 2 ^ x.length * (ν (false :: x) + ν (true :: x)) := by ring
      _ ≤ 2 * 2 ^ x.length * ν x := mul_le_mul_left' (ν.superadditive x) _
      _ = 2 * (2 ^ x.length * ν x) := by ring

/-- The semimeasure associated to a supermartingale:
`ν x = 2^{-|x|} · d x`. -/
noncomputable def ofSupermartingale (d : Supermartingale) : Semimeasure where
  toFun x := 2⁻¹ ^ x.length * d x
  root_le_one' := by simpa using d.root_le_one
  superadditive' := by
    intro x
    simp only [List.length_cons, pow_succ]
    calc 2⁻¹ ^ x.length * 2⁻¹ * d (false :: x) + 2⁻¹ ^ x.length * 2⁻¹ * d (true :: x)
        = 2⁻¹ ^ x.length * 2⁻¹ * (d (false :: x) + d (true :: x)) := by ring
      _ ≤ 2⁻¹ ^ x.length * 2⁻¹ * (2 * d x) := mul_le_mul_left' (d.supermartingale x) _
      _ = 2⁻¹ ^ x.length * (2⁻¹ * 2) * d x := by ring
      _ = 2⁻¹ ^ x.length * d x := by rw [inv_two_mul_two, mul_one]

@[simp] lemma toSupermartingale_apply (ν : Semimeasure) (x : List Bool) :
    toSupermartingale ν x = 2 ^ x.length * ν x := rfl

@[simp] lemma ofSupermartingale_apply (d : Supermartingale) (x : List Bool) :
    ofSupermartingale d x = 2⁻¹ ^ x.length * d x := rfl

lemma inv_two_pow_mul_two_pow (n : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ n * 2 ^ n = 1 := by
  rw [← mul_pow, inv_two_mul_two, one_pow]

lemma two_pow_length_ne_top (x : List Bool) : (2 : ℝ≥0∞) ^ x.length ≠ ∞ :=
  ENNReal.pow_ne_top ennreal_two_ne_top

lemma two_pow_length_ne_zero (x : List Bool) : (2 : ℝ≥0∞) ^ x.length ≠ 0 :=
  pow_ne_zero _ ennreal_two_ne_zero

/-- **The martingale correspondence**: semimeasures and fair-coin
supermartingales with unit initial capital are order-isomorphic. -/
noncomputable def martingaleEquiv : Semimeasure ≃o Supermartingale where
  toFun := toSupermartingale
  invFun := ofSupermartingale
  left_inv ν := by
    apply DFunLike.coe_injective
    funext x
    show 2⁻¹ ^ x.length * (2 ^ x.length * ν x) = ν x
    rw [← mul_assoc, inv_two_pow_mul_two_pow, one_mul]
  right_inv d := by
    apply DFunLike.coe_injective
    funext x
    show 2 ^ x.length * (2⁻¹ ^ x.length * d x) = d x
    rw [← mul_assoc, mul_comm ((2 : ℝ≥0∞) ^ x.length), inv_two_pow_mul_two_pow, one_mul]
  map_rel_iff' := by
    intro ν ρ
    constructor
    · intro h x
      have hx : 2 ^ x.length * ν x ≤ 2 ^ x.length * ρ x := h x
      exact (ENNReal.mul_le_mul_iff_right (two_pow_length_ne_zero x)
        (two_pow_length_ne_top x)).1 hx
    · intro h x
      show 2 ^ x.length * ν x ≤ 2 ^ x.length * ρ x
      exact mul_le_mul_left' (h x) _

end Semimeasure
