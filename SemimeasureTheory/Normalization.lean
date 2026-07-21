/-
# Solomonoff normalization

Solomonoff's normalization turns a semimeasure `ν` into the sequence
predictor with conditionals `ν (xa) / (ν (x0) + ν (x1))` — under the
measure-on-`2^≤ω` reading, this is *conditioning on immortality*: the
probability of the next bit given that the process does not halt.

Main results:
* `Semimeasure.normalize` — the normalization is again a semimeasure
  (with root mass `1`).
* `Semimeasure.le_normalize` — `ν ≤ normalize ν`: normalization dominates
  with multiplicative constant `1`.  (So normalization never *loses*
  predictive power in the dominance sense — relevant to the
  Lattimore–Hutter–Gavane phenomenon that `M_norm` predicts selected bits
  that `M` misses.)
* `Semimeasure.normalize_isMeasure` — for everywhere-positive `ν` (e.g.
  Solomonoff's `M`), `normalize ν` is a genuine measure.
* `Semimeasure.normalize_eq_self` — measures with unit root mass are
  exactly the fixed points reachable by normalization.
-/

import SemimeasureTheory.Defs

open scoped ENNReal

namespace Semimeasure

/-- Successor mass: `succMass ν x = ν (x0) + ν (x1)`, the probability of
surviving past `x` (in the `2^≤ω` picture). -/
def succMass (ν : Semimeasure) (x : List Bool) : ℝ≥0∞ :=
  ν (false :: x) + ν (true :: x)

lemma succMass_le (ν : Semimeasure) (x : List Bool) : succMass ν x ≤ ν x :=
  ν.superadditive x

lemma succMass_ne_top (ν : Semimeasure) (x : List Bool) : succMass ν x ≠ ∞ :=
  ne_top_of_le_ne_top (ν.ne_top x) (ν.succMass_le x)

lemma succMass_def (ν : Semimeasure) (x : List Bool) :
    succMass ν x = ν (false :: x) + ν (true :: x) := rfl

lemma apply_le_succMass (ν : Semimeasure) (b : Bool) (x : List Bool) :
    ν (b :: x) ≤ succMass ν x := by
  cases b
  · exact le_add_right le_rfl
  · exact le_add_left le_rfl

/-- The normalized string function: product of survival-conditioned
one-step probabilities along the string. -/
noncomputable def normalizeFun (ν : Semimeasure) : List Bool → ℝ≥0∞
  | [] => 1
  | (b :: x) => normalizeFun ν x * (ν (b :: x) / succMass ν x)

/-- **Solomonoff normalization** of a semimeasure. -/
noncomputable def normalize (ν : Semimeasure) : Semimeasure where
  toFun := normalizeFun ν
  root_le_one' := le_rfl
  superadditive' := by
    intro x
    show normalizeFun ν x * _ + normalizeFun ν x * _ ≤ normalizeFun ν x
    rw [← mul_add, ENNReal.div_add_div_same]
    calc normalizeFun ν x * (succMass ν x / succMass ν x)
        ≤ normalizeFun ν x * 1 :=
          mul_le_mul_left' ENNReal.div_self_le_one _
      _ = normalizeFun ν x := mul_one _

@[simp] lemma normalize_nil (ν : Semimeasure) : normalize ν [] = 1 := rfl

lemma normalize_cons (ν : Semimeasure) (b : Bool) (x : List Bool) :
    normalize ν (b :: x) = normalize ν x * (ν (b :: x) / succMass ν x) := rfl

/-- Normalization dominates the original semimeasure with constant `1`. -/
theorem le_normalize (ν : Semimeasure) : ν ≤ normalize ν := by
  intro x
  induction x with
  | nil => exact ν.root_le_one
  | cons b x ih =>
    rw [normalize_cons]
    by_cases hS : succMass ν x = 0
    · have hb : ν (b :: x) = 0 :=
        le_zero_iff.1 (hS ▸ ν.apply_le_succMass b x)
      simp [hb]
    · have hSν : succMass ν x ≤ ν x := ν.succMass_le x
      calc ν (b :: x)
          = ν (b :: x) * (succMass ν x / succMass ν x) := by
            rw [ENNReal.div_self hS (ν.succMass_ne_top x), mul_one]
        _ ≤ ν (b :: x) * (ν x / succMass ν x) :=
            mul_le_mul_left' (ENNReal.div_le_div_right hSν _) _
        _ = ν x * (ν (b :: x) / succMass ν x) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ ≤ normalize ν x * (ν (b :: x) / succMass ν x) :=
            mul_le_mul_right' ih _

/-- For an everywhere-positive semimeasure (such as Solomonoff's `M`),
normalization produces a genuine measure: conditioning on immortality
repairs exactly the halting defect. -/
theorem normalize_isMeasure (ν : Semimeasure) (hpos : ∀ x, ν x ≠ 0) :
    IsMeasure (normalize ν) := by
  intro x
  have hS : succMass ν x ≠ 0 := fun h =>
    hpos (false :: x) (le_zero_iff.1 (h ▸ ν.apply_le_succMass false x))
  rw [normalize_cons, normalize_cons, ← mul_add, ENNReal.div_add_div_same,
    ← succMass_def, ENNReal.div_self hS (ν.succMass_ne_top x), mul_one]

/-- Measures with unit root mass are fixed by normalization. -/
theorem normalize_eq_self (ν : Semimeasure) (hm : IsMeasure ν)
    (hroot : ν [] = 1) : normalize ν = ν := by
  apply DFunLike.coe_injective
  funext x
  induction x with
  | nil => simpa using hroot.symm
  | cons b x ih =>
    show normalize ν (b :: x) = ν (b :: x)
    rw [normalize_cons, ih]
    have hSx : succMass ν x = ν x := hm x
    by_cases hx : ν x = 0
    · have hb : ν (b :: x) = 0 := by
        have hle := ν.apply_le_succMass b x
        rw [hSx, hx] at hle
        exact le_zero_iff.1 hle
      simp [hb, hx]
    · rw [hSx, ENNReal.mul_div_cancel hx (ν.ne_top x)]

/-- Root-normalization identity: the total mass of `normalize ν` is `1`
even when `ν` leaks mass everywhere — normalization is conditioning, not
rescaling by a constant. -/
lemma normalize_root_eq_one (ν : Semimeasure) : normalize ν [] = 1 := rfl

end Semimeasure
