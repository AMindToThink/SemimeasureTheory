/-
# Multiplicative dominance and abstract universality

The order that matters for universal induction is not the pointwise order
but *multiplicative dominance*: `ρ ≽ ν` iff `c·ν ≤ ρ` for some constant
`c > 0`.  Zvonkin–Levin universality says: among lower semicomputable
semimeasures there is a `≽`-greatest element.  This file develops the
computability-free structure underneath:

* `Dominates` is a preorder, compatible with mixtures.
* `mixture_dominates`: a positively-weighted countable mixture dominates
  every component — so every countable family has a `≽`-upper bound
  (abstract universality; effectivity is the only extra ingredient in
  Zvonkin–Levin).
* `geometricWeights`: canonical weights `2^{-(i+1)}` summing to `1`.
* `universal_unique`: any two universal elements of a family that belong
  to the family are dominance-equivalent — universal semimeasures are
  unique up to a multiplicative constant, which is exactly why `K`,
  `M`-based notions are machine-independent up to `O(1)`.
* `DominanceSetoid`: the quotient in which "the" universal element lives.
-/

import SemimeasureTheory.Defs

open scoped ENNReal

namespace Semimeasure

/-- Multiplicative dominance: `Dominates ρ ν` (`ρ ≽ ν`) iff `ρ` bounds `ν`
below up to a positive multiplicative constant. -/
def Dominates (ρ ν : Semimeasure) : Prop :=
  ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ x, c * ν x ≤ ρ x

@[refl] lemma Dominates.refl (ν : Semimeasure) : Dominates ν ν :=
  ⟨1, one_ne_zero, fun x => by simp⟩

lemma Dominates.rfl {ν : Semimeasure} : Dominates ν ν := Dominates.refl ν

lemma Dominates.trans {ρ σ ν : Semimeasure}
    (h₁ : Dominates ρ σ) (h₂ : Dominates σ ν) : Dominates ρ ν := by
  obtain ⟨c₁, hc₁, h₁⟩ := h₁
  obtain ⟨c₂, hc₂, h₂⟩ := h₂
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, fun x => ?_⟩
  calc c₁ * c₂ * ν x = c₁ * (c₂ * ν x) := by ring
    _ ≤ c₁ * σ x := mul_le_mul_left' (h₂ x) _
    _ ≤ ρ x := h₁ x

lemma Dominates.of_le {ρ ν : Semimeasure} (h : ν ≤ ρ) : Dominates ρ ν :=
  ⟨1, one_ne_zero, fun x => by simpa using h x⟩

lemma Dominates.bot (ν : Semimeasure) : Dominates ν ⊥ :=
  ⟨1, one_ne_zero, fun x => by simp⟩

/-- Dominance-equivalence: equal up to multiplicative constants both ways.
Universal semimeasures form a single equivalence class. -/
def DomEquiv (ν ρ : Semimeasure) : Prop := Dominates ν ρ ∧ Dominates ρ ν

lemma DomEquiv.refl (ν : Semimeasure) : DomEquiv ν ν := ⟨.rfl, .rfl⟩

lemma DomEquiv.symm {ν ρ : Semimeasure} (h : DomEquiv ν ρ) : DomEquiv ρ ν :=
  ⟨h.2, h.1⟩

lemma DomEquiv.trans {ν ρ σ : Semimeasure}
    (h₁ : DomEquiv ν ρ) (h₂ : DomEquiv ρ σ) : DomEquiv ν σ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- The setoid of semimeasures under dominance-equivalence.  "The"
universal semimeasure is a point of the quotient. -/
def dominanceSetoid : Setoid Semimeasure where
  r := DomEquiv
  iseqv := ⟨DomEquiv.refl, DomEquiv.symm, DomEquiv.trans⟩

/-- A semimeasure is universal for a countable family if it dominates
every member. -/
def IsUniversalFor (F : ℕ → Semimeasure) (ξ : Semimeasure) : Prop :=
  ∀ i, Dominates ξ (F i)

/-- **Abstract universality**: a positively-weighted mixture dominates
every component of the family. -/
theorem mixture_isUniversal (w : ℕ → ℝ≥0∞) (F : ℕ → Semimeasure)
    (hw : ∑' i, w i ≤ 1) (hpos : ∀ i, w i ≠ 0) :
    IsUniversalFor F (mix w F hw) :=
  fun i => ⟨w i, hpos i, fun x => le_mix w F hw i x⟩

/-- **Uniqueness of universal elements**: two universal elements that both
belong to the family are dominance-equivalent.  (For the family of all
lower semicomputable semimeasures this is machine-invariance of `M` up to
`O(1)`.) -/
theorem universal_unique (F : ℕ → Semimeasure) {ξ₁ ξ₂ : Semimeasure}
    (h₁ : IsUniversalFor F ξ₁) (h₂ : IsUniversalFor F ξ₂)
    (m₁ : ∃ i, F i = ξ₁) (m₂ : ∃ i, F i = ξ₂) : DomEquiv ξ₁ ξ₂ := by
  obtain ⟨i₁, hi₁⟩ := m₁
  obtain ⟨i₂, hi₂⟩ := m₂
  exact ⟨hi₂ ▸ h₁ i₂, hi₁ ▸ h₂ i₁⟩

/-- Dominance is preserved by `⊓`: if `ρ₁` and `ρ₂` both dominate `ν`,
so does `ρ₁ ⊓ ρ₂`. -/
lemma Dominates.inf {ρ₁ ρ₂ ν : Semimeasure}
    (h₁ : Dominates ρ₁ ν) (h₂ : Dominates ρ₂ ν) : Dominates (ρ₁ ⊓ ρ₂) ν := by
  obtain ⟨c₁, hc₁, h₁⟩ := h₁
  obtain ⟨c₂, hc₂, h₂⟩ := h₂
  refine ⟨c₁ ⊓ c₂, by simp [hc₁, hc₂], fun x => ?_⟩
  rw [inf_apply]
  exact le_inf (le_trans (mul_le_mul_right' inf_le_left _) (h₁ x))
    (le_trans (mul_le_mul_right' inf_le_right _) (h₂ x))

/-- **The universal class is closed under `⊓`.**  Relevant to Hutter's
open Problem 2.3(a): every universal *mixture* fails to converge on some
Martin-Löf random sequence (Lattimore–Hutter 2013), but the class of
dominant semimeasures is strictly larger than the mixtures
(Wood–Sunehag–Hutter 2011); infima of universal mixtures are dominant
without being mixtures in any obvious way, so they are candidates in the
open gap. -/
theorem IsUniversalFor.inf {F : ℕ → Semimeasure} {ξ₁ ξ₂ : Semimeasure}
    (h₁ : IsUniversalFor F ξ₁) (h₂ : IsUniversalFor F ξ₂) :
    IsUniversalFor F (ξ₁ ⊓ ξ₂) :=
  fun i => (h₁ i).inf (h₂ i)

/-! ## Canonical weights -/

/-- The canonical geometric weights `w i = 2^{-(i+1)}`. -/
noncomputable def geometricWeights (i : ℕ) : ℝ≥0∞ := 2⁻¹ ^ (i + 1)

lemma geometricWeights_ne_zero (i : ℕ) : geometricWeights i ≠ 0 :=
  pow_ne_zero _ (by simp)

lemma tsum_geometricWeights : ∑' i, geometricWeights i = 1 := by
  have h : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) = 2⁻¹ * ∑' i : ℕ, 2⁻¹ ^ i := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun i => by rw [pow_succ, mul_comm]
  show ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) = 1
  rw [h, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

lemma tsum_geometricWeights_le_one : ∑' i, geometricWeights i ≤ 1 :=
  le_of_eq tsum_geometricWeights

/-- Every countable family of semimeasures has a `≽`-upper bound: the
canonical mixture.  This is Zvonkin–Levin universality minus effectivity. -/
theorem exists_universal (F : ℕ → Semimeasure) :
    ∃ ξ : Semimeasure, IsUniversalFor F ξ :=
  ⟨mix geometricWeights F tsum_geometricWeights_le_one,
    mixture_isUniversal _ _ _ geometricWeights_ne_zero⟩

end Semimeasure
