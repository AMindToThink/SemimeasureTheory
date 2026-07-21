/-
# Semimeasures: basic theory

A *(continuous) semimeasure* is the fundamental object of Solomonoff
induction / universal AI (Hutter).  Classically it is presented as a
"defective" probability measure on binary strings:

  `ν ε ≤ 1`  and  `ν x ≥ ν x0 + ν x1`.

The conceptual stance of this development: a semimeasure is an *exact*
(sub-)probability measure on the completed space `2^≤ω` of finite-or-infinite
binary sequences; the superadditivity defect `ν x - ν x0 - ν x1` is the
probability of *halting exactly at `x`*.

Representation convention: strings are `List Bool` with the MOST RECENT bit at
the head, so `b :: x` is a one-bit extension of `x` and structural induction
matches temporal extension.

Main results in this file:
* `Semimeasure.le_one`, `Semimeasure.cons_le` — basic monotonicity.
* `Semimeasure.levelSum_succ_le` — total mass at depth `n` is antitone.
* `Semimeasure.mix` — countable mixtures of semimeasures are semimeasures,
  and dominate their components (`Semimeasure.le_mix`): the abstract core of
  the existence of *universal* semimeasures (Zvonkin–Levin), separated from
  computability.
* `SemilatticeInf Semimeasure` — pointwise `min` of semimeasures is a
  semimeasure (the dominance order is a meet-semilattice).
* `Semimeasure.mass_decomposition` — σ-additive accounting:
  `ν [] = (total halting mass) + (mass surviving to infinity)`.
-/

import Mathlib

open scoped ENNReal NNReal

/-- A (continuous) semimeasure on binary strings.  Strings are `List Bool`
with the most recent bit at the head: `b :: x` extends `x`. -/
structure Semimeasure where
  /-- The underlying string function. -/
  toFun : List Bool → ℝ≥0∞
  root_le_one' : toFun [] ≤ 1
  superadditive' : ∀ x : List Bool, toFun (false :: x) + toFun (true :: x) ≤ toFun x

namespace Semimeasure

instance : FunLike Semimeasure (List Bool) ℝ≥0∞ where
  coe := toFun
  coe_injective := by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h
    simpa using h

@[simp] lemma coe_mk (f : List Bool → ℝ≥0∞) (h1 h2) :
    (⟨f, h1, h2⟩ : Semimeasure) = f := rfl

lemma root_le_one (ν : Semimeasure) : ν [] ≤ 1 := ν.root_le_one'

lemma superadditive (ν : Semimeasure) (x : List Bool) :
    ν (false :: x) + ν (true :: x) ≤ ν x := ν.superadditive' x

/-- One-step monotonicity: extending a string cannot increase its mass. -/
lemma cons_le (ν : Semimeasure) (b : Bool) (x : List Bool) :
    ν (b :: x) ≤ ν x := by
  refine le_trans ?_ (ν.superadditive x)
  cases b
  · exact le_add_right le_rfl
  · exact le_add_left le_rfl

/-- Every value of a semimeasure is at most `1`. -/
lemma le_one (ν : Semimeasure) (x : List Bool) : ν x ≤ 1 := by
  induction x with
  | nil => exact ν.root_le_one
  | cons b x ih => exact le_trans (ν.cons_le b x) ih

lemma ne_top (ν : Semimeasure) (x : List Bool) : ν x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (ν.le_one x)

/-- Suffix monotonicity: if `y` extends `x` (as a temporal continuation,
i.e. `x` is a suffix of `y` in list terms) then `ν y ≤ ν x`. -/
lemma le_of_suffix (ν : Semimeasure) {x y : List Bool} (h : x <:+ y) :
    ν y ≤ ν x := by
  obtain ⟨z, rfl⟩ := h
  induction z with
  | nil => simp
  | cons b z ih => exact le_trans (ν.cons_le b (z ++ x)) ih

/-! ## Level sums

`levelSum n f` is `∑_{|x| = n} f x`, defined by the recursion that makes
induction on the horizon painless. -/

/-- Sum of `f` over all strings of length `n`. -/
def levelSum : ℕ → (List Bool → ℝ≥0∞) → ℝ≥0∞
  | 0, f => f []
  | n + 1, f => levelSum n fun x => f (false :: x) + f (true :: x)

@[simp] lemma levelSum_zero (f : List Bool → ℝ≥0∞) : levelSum 0 f = f [] := rfl

lemma levelSum_succ (n : ℕ) (f : List Bool → ℝ≥0∞) :
    levelSum (n + 1) f = levelSum n fun x => f (false :: x) + f (true :: x) := rfl

lemma levelSum_mono (n : ℕ) {f g : List Bool → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    levelSum n f ≤ levelSum n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih => exact ih fun x => add_le_add (h _) (h _)

lemma levelSum_const_zero (n : ℕ) : levelSum n (fun _ => (0 : ℝ≥0∞)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [levelSum_succ] using ih

lemma levelSum_add (n : ℕ) (f g : List Bool → ℝ≥0∞) :
    levelSum n (fun x => f x + g x) = levelSum n f + levelSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [levelSum_succ]
    rw [← ih]
    congr 1
    funext x
    ring

/-- The mass at depth `n + 1` is at most the mass at depth `n`. -/
lemma levelSum_succ_le (ν : Semimeasure) (n : ℕ) :
    levelSum (n + 1) ν ≤ levelSum n ν :=
  levelSum_mono n fun x => ν.superadditive x

/-- The depth-`n` mass is antitone in `n`. -/
lemma levelSum_antitone (ν : Semimeasure) : Antitone fun n => levelSum n (⇑ν) :=
  antitone_nat_of_succ_le fun n => ν.levelSum_succ_le n

lemma levelSum_le_one (ν : Semimeasure) (n : ℕ) : levelSum n ν ≤ 1 := by
  induction n with
  | zero => exact ν.root_le_one
  | succ n ih => exact le_trans (ν.levelSum_succ_le n) ih

/-! ## Mixtures and dominance

The abstract, computability-free core of *universality*: a countable convex
mixture of semimeasures is a semimeasure and multiplicatively dominates every
component.  Zvonkin–Levin universality is this plus an effective enumeration. -/

/-- Countable mixture `∑ᵢ wᵢ · νᵢ` of semimeasures, for subconvex weights. -/
noncomputable def mix (w : ℕ → ℝ≥0∞) (ν : ℕ → Semimeasure) (hw : ∑' i, w i ≤ 1) :
    Semimeasure where
  toFun x := ∑' i, w i * ν i x
  root_le_one' := by
    refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) hw
    calc w i * ν i [] ≤ w i * 1 := by
          exact mul_le_mul_left' ((ν i).root_le_one) _
      _ = w i := mul_one _
  superadditive' := by
    intro x
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← mul_add]
    exact mul_le_mul_left' ((ν i).superadditive x) _

/-- **Dominance**: a mixture multiplicatively dominates each component with
constant its weight.  (With an effective enumeration of all lower
semicomputable semimeasures, this is exactly universality of Levin's `M`.) -/
lemma le_mix (w : ℕ → ℝ≥0∞) (ν : ℕ → Semimeasure) (hw : ∑' i, w i ≤ 1)
    (i : ℕ) (x : List Bool) : w i * ν i x ≤ mix w ν hw x :=
  ENNReal.le_tsum i

/-! ## Order structure

The pointwise order on semimeasures.  `min` of two semimeasures is again a
semimeasure, so semimeasures form a meet-semilattice; general (non-directed)
`max` fails, which is precisely why universality needs mixtures. -/

instance : PartialOrder Semimeasure where
  le ν ρ := ∀ x, ν x ≤ ρ x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := le_trans (h₁ x) (h₂ x)
  le_antisymm ν ρ h₁ h₂ := DFunLike.coe_injective <| funext fun x =>
    le_antisymm (h₁ x) (h₂ x)

lemma le_def {ν ρ : Semimeasure} : ν ≤ ρ ↔ ∀ x, ν x ≤ ρ x := Iff.rfl

noncomputable instance : SemilatticeInf Semimeasure where
  inf ν ρ :=
    { toFun := fun x => ν x ⊓ ρ x
      root_le_one' := le_trans inf_le_left ν.root_le_one
      superadditive' := by
        intro x
        refine le_inf ?_ ?_
        · exact le_trans (add_le_add inf_le_left inf_le_left) (ν.superadditive x)
        · exact le_trans (add_le_add inf_le_right inf_le_right) (ρ.superadditive x) }
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ x := le_inf (h₁ x) (h₂ x)

@[simp] lemma inf_apply (ν ρ : Semimeasure) (x : List Bool) :
    (ν ⊓ ρ) x = ν x ⊓ ρ x := rfl

/-- The zero semimeasure. -/
instance : OrderBot Semimeasure where
  bot :=
    { toFun := fun _ => 0
      root_le_one' := zero_le_one
      superadditive' := fun _ => by simp }
  bot_le _ _ := zero_le'

@[simp] lemma bot_apply (x : List Bool) : (⊥ : Semimeasure) x = 0 := rfl

/-! ## The halting defect and mass decomposition

`defect ν x = ν x - ν (x0) - ν (x1)` is, under the measure-on-`2^≤ω` reading,
the probability of halting *exactly at* `x`.  The mass decomposition theorem
makes the accounting σ-additive: the root mass splits into total halting mass
plus the mass surviving to infinity.  This is the quantitative core of the
representation of semimeasures as measures on `2* ∪ 2^ω`. -/

/-- The halting defect: mass lost when extending `x` by one bit. -/
def defect (ν : Semimeasure) (x : List Bool) : ℝ≥0∞ :=
  ν x - (ν (false :: x) + ν (true :: x))

lemma defect_add_cancel (ν : Semimeasure) (x : List Bool) :
    defect ν x + (ν (false :: x) + ν (true :: x)) = ν x :=
  tsub_add_cancel_of_le (ν.superadditive x)

/-- Mass surviving to depth `∞`: the (existing, by antitonicity) limit of the
level masses.  Under the measure picture this is `ν (2^ω)`. -/
noncomputable def tailMass (ν : Semimeasure) : ℝ≥0∞ := ⨅ n, levelSum n ν

lemma tailMass_le_levelSum (ν : Semimeasure) (n : ℕ) :
    tailMass ν ≤ levelSum n ν := iInf_le _ n

/-- Finite-horizon mass accounting:
`ν [] = ∑_{t < n} (halting mass at depth t) + (mass at depth n)`. -/
lemma levelSum_defect_sum (ν : Semimeasure) (n : ℕ) :
    ν [] = (∑ t ∈ Finset.range n, levelSum t (defect ν)) + levelSum n ν := by
  induction n with
  | zero => simp [levelSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    rw [levelSum_succ, ← levelSum_add]
    congr 1
    funext x
    exact (ν.defect_add_cancel x).symm

/-- **Mass decomposition** (σ-additivity of the halting accounting):
the root mass is the total halting mass plus the mass surviving to infinity.
Under the representation of semimeasures as sub-probability measures on
`2^≤ω = 2* ∪ 2^ω`, this says `ν(2^≤ω) = ν(2*) + ν(2^ω)`. -/
theorem mass_decomposition (ν : Semimeasure) :
    ν [] = (∑' t : ℕ, levelSum t (defect ν)) + tailMass ν := by
  have key : ∀ n, ν [] = (∑ t ∈ Finset.range n, levelSum t (defect ν)) + levelSum n ν :=
    ν.levelSum_defect_sum
  -- The partial sums increase to the tsum; the level masses decrease to `tailMass`.
  have hsum : (∑' t : ℕ, levelSum t (defect ν)) =
      ⨆ n, ∑ t ∈ Finset.range n, levelSum t (defect ν) := ENNReal.tsum_eq_iSup_sum' _ (by
    intro s
    exact ⟨s.sup id + 1, fun t ht => Finset.mem_range.2 (Nat.lt_succ_of_le (s.le_sup (f := id) ht))⟩)
  -- `a_n + b_n = C` with `a_n` monotone, `b_n` antitone gives `sup a + inf b = C`.
  rw [hsum]
  refine le_antisymm ?_ ?_
  · -- `C ≤ sup_n a_n + inf_n b_n`: show `C - sup ≤ b m` for every `m`.
    rw [← tsub_le_iff_left]
    refine le_iInf fun m => ?_
    rw [tsub_le_iff_left]
    calc ν [] = (∑ t ∈ Finset.range m, levelSum t (defect ν)) + levelSum m ν := key m
      _ ≤ (⨆ n, ∑ t ∈ Finset.range n, levelSum t (defect ν)) + levelSum m ν :=
          add_le_add (le_iSup (fun n => ∑ t ∈ Finset.range n, levelSum t (defect ν)) m) le_rfl
  · -- `sup a + inf b ≤ C`
    rw [ENNReal.iSup_add]
    refine iSup_le fun n => ?_
    calc (∑ t ∈ Finset.range n, levelSum t (defect ν)) + tailMass ν
        ≤ (∑ t ∈ Finset.range n, levelSum t (defect ν)) + levelSum n ν :=
          add_le_add le_rfl (ν.tailMass_le_levelSum n)
      _ = ν [] := (key n).symm

/-- Total halting mass is at most the root mass. -/
lemma tsum_defect_le (ν : Semimeasure) :
    (∑' t : ℕ, levelSum t (defect ν)) ≤ ν [] := by
  rw [ν.mass_decomposition]; exact le_add_right le_rfl

/-- A semimeasure is a *measure* if no mass ever halts. -/
def IsMeasure (ν : Semimeasure) : Prop :=
  ∀ x : List Bool, ν (false :: x) + ν (true :: x) = ν x

lemma IsMeasure.defect_eq_zero {ν : Semimeasure} (h : IsMeasure ν) (x : List Bool) :
    defect ν x = 0 := by
  rw [defect, h x, tsub_self]

/-- For a measure, all the mass survives to infinity. -/
lemma IsMeasure.tailMass_eq {ν : Semimeasure} (h : IsMeasure ν) :
    tailMass ν = ν [] := by
  have := ν.mass_decomposition
  have hz : (∑' t : ℕ, levelSum t (defect ν)) = 0 := by
    simp only [ENNReal.tsum_eq_zero]
    intro t
    have : levelSum t (defect ν) ≤ levelSum t (fun _ => 0) :=
      levelSum_mono t fun x => by simp [h.defect_eq_zero]
    simpa [levelSum_const_zero] using this
  rw [hz, zero_add] at this
  exact this.symm

end Semimeasure
