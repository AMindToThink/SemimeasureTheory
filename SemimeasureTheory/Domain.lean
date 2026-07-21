/-
# The domain structure of semimeasures

Semimeasures form an ω-complete partial order under the pointwise
(dominance) order: suprema of countable chains are computed pointwise.
Together with the meet-semilattice structure from `Defs.lean`, this is the
order-theoretic skeleton of the *probabilistic powerdomain* of the binary
tree domain — the stance that a lower semicomputable semimeasure is exactly
a Scott-computable point of this domain.

Main results:
* `Semimeasure.instOmegaCompletePartialOrder` — chains have pointwise sups.
* `Semimeasure.truncate` — depth-`n` truncation; a finitely supported
  semimeasure below `ν`.
* `Semimeasure.ωSup_truncateChain` — every semimeasure is the ω-sup of its
  finite truncations: the domain is "algebraic in spirit", and enumerability
  of the finite rational elements is what makes Levin-style universal
  enumeration possible.
-/

import SemimeasureTheory.Defs

open scoped ENNReal

namespace Semimeasure

/-! ## ω-complete partial order -/

/-- Pointwise supremum of a countable chain of semimeasures. -/
noncomputable def chainSup (c : OmegaCompletePartialOrder.Chain Semimeasure) :
    Semimeasure where
  toFun x := ⨆ i, c i x
  root_le_one' := iSup_le fun i => (c i).root_le_one
  superadditive' := by
    intro x
    have hmono : ∀ y : List Bool, Monotone fun i => c i y := fun y _ _ h => c.mono h y
    rw [ENNReal.iSup_add_iSup_of_monotone (hmono _) (hmono _)]
    exact iSup_le fun i => le_trans ((c i).superadditive x) (le_iSup (fun i => c i x) i)

noncomputable instance : OmegaCompletePartialOrder Semimeasure where
  ωSup := chainSup
  le_ωSup c i x := le_iSup (fun j => c j x) i
  ωSup_le c ν h x := iSup_le fun i => h i x

@[simp] lemma ωSup_apply (c : OmegaCompletePartialOrder.Chain Semimeasure)
    (x : List Bool) : OmegaCompletePartialOrder.ωSup c x = ⨆ i, c i x := rfl

/-! ## Finite approximation from below -/

/-- Depth-`n` truncation of a semimeasure: keep mass on strings of length
`≤ n`, kill everything deeper.  (All the surviving mass "halts" by depth
`n`, in the measure-on-`2^≤ω` picture.) -/
def truncate (ν : Semimeasure) (n : ℕ) : Semimeasure where
  toFun x := if x.length ≤ n then ν x else 0
  root_le_one' := by simpa using ν.root_le_one
  superadditive' := by
    intro x
    by_cases h : x.length + 1 ≤ n
    · have hx : x.length ≤ n := Nat.le_of_succ_le h
      simp only [List.length_cons, if_pos h, if_pos hx]
      exact ν.superadditive x
    · simp only [List.length_cons, if_neg h]
      simp

@[simp] lemma truncate_apply (ν : Semimeasure) (n : ℕ) (x : List Bool) :
    truncate ν n x = if x.length ≤ n then ν x else 0 := rfl

lemma truncate_le (ν : Semimeasure) (n : ℕ) : truncate ν n ≤ ν := by
  intro x
  by_cases h : x.length ≤ n <;> simp [h]

lemma truncate_mono (ν : Semimeasure) : Monotone (truncate ν) := by
  intro m n hmn x
  by_cases h : x.length ≤ m
  · simp [h, le_trans h hmn]
  · simp [h]

/-- The chain of truncations of `ν`. -/
def truncateChain (ν : Semimeasure) :
    OmegaCompletePartialOrder.Chain Semimeasure :=
  ⟨truncate ν, truncate_mono ν⟩

/-- **Finite approximation**: every semimeasure is the ω-supremum of its
depth-`n` truncations.  Semimeasures are determined by their finite stages;
effectivizing the finite stages (rational values, computable enumeration)
yields exactly the lower semicomputable semimeasures. -/
theorem ωSup_truncateChain (ν : Semimeasure) :
    OmegaCompletePartialOrder.ωSup (truncateChain ν) = ν := by
  refine le_antisymm ?_ ?_
  · intro x
    exact iSup_le fun n => truncate_le ν n x
  · intro x
    calc ν x = truncate ν x.length x := by simp
      _ ≤ ⨆ n, truncate ν n x := le_iSup (fun n => truncate ν n x) x.length

end Semimeasure
