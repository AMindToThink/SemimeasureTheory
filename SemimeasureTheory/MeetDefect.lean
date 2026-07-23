/-
# The meet defect: Q3 resolved, and sharpened to an exact TV identity

`Semimeasure.OpenProblems.InfDefectBound` (Q3) asks whether the total halting
mass of `μ₁ ⊓ μ₂` is controlled by the root masses of `μ₁` and `μ₂` together
with the tail mass of the meet.  This file proves two things.

**B1.**  `tsum_defect_inf_le` shows the *stated* bound holds for **every**
pair of semimeasures, with no `IsMeasure` hypothesis at all: writing
`ν := ν₁ ⊓ ν₂`, `D := ∑' t, levelSum t (defect ν)`, `T := tailMass ν`,
`mass_decomposition` gives `ν [] = D + T`, and `D + 2T ≤ (D + T) + T = ν [] + T
≤ ν₁ [] + ν₂ []` (using `ν [] ≤ ν₁ []` and `T ≤ ν₂ []`).  Hence
`infDefectBound_holds` answers Q3 in the affirmative — but the bound is weak,
since it never uses that `μ₁, μ₂` are measures.

**B2.**  The sharp content Q3 was fishing for is an *exact identity*, not
just a bound, for probability measures: twice the total halting mass of
`μ₁ ⊓ μ₂` equals the supremum over depths `n` of the level-`n` total
variation `∑_{|x|=n} |μ₁ x - μ₂ x|` (an increasing quantity, converging to the
L¹ total variation distance between `μ₁` and `μ₂` on the cylinder algebra).
Equivalently: **the mass the meet leaks is exactly the standard total
variation distance between `μ₁` and `μ₂`.**  This makes the `⊓`-operation's
departure from the measure class exactly measurable, as Q3 requested.

The proof pattern for B2 mirrors `mass_decomposition`: a pointwise identity
`2 * min a b + (|a - b|₊) = a + b` (in ENNReal's truncated subtraction, with
`|a-b|₊ := (a-b)+(b-a)`) is summed over each level to get
`2 * levelSum n (μ₁ ⊓ μ₂) + levelSum n (absDiff μ₁ μ₂) = 2` for every `n`
(using that measures preserve level sums), and then the same
antitone/monotone sup–inf exchange used in `mass_decomposition` converts this
into the exact identity, after which `mass_decomposition` on the meet itself
finishes the computation.
-/

import SemimeasureTheory.OpenProblems

open scoped ENNReal

namespace Semimeasure

/-! ## Part B1: the stated Q3 bound, for all semimeasures -/

/-- **B1.**  The total halting mass of `ν₁ ⊓ ν₂` is at most `(ν₁ [] + ν₂ [])
- 2 * tailMass (ν₁ ⊓ ν₂)`, for *arbitrary* semimeasures `ν₁, ν₂` (no
`IsMeasure` hypothesis needed). This is the statement of Q3
(`OpenProblems.InfDefectBound`), generalized. -/
theorem tsum_defect_inf_le (ν₁ ν₂ : Semimeasure) :
    (∑' t : ℕ, levelSum t (defect (ν₁ ⊓ ν₂)))
      ≤ (ν₁ [] + ν₂ []) - 2 * tailMass (ν₁ ⊓ ν₂) := by
  have hdecomp : (ν₁ ⊓ ν₂) [] =
      (∑' t : ℕ, levelSum t (defect (ν₁ ⊓ ν₂))) + tailMass (ν₁ ⊓ ν₂) :=
    (ν₁ ⊓ ν₂).mass_decomposition
  have hle1 : (ν₁ ⊓ ν₂) [] ≤ ν₁ [] := by rw [inf_apply]; exact inf_le_left
  have hle2 : tailMass (ν₁ ⊓ ν₂) ≤ ν₂ [] :=
    le_trans (tailMass_le_levelSum (ν₁ ⊓ ν₂) 0)
      (by rw [levelSum_zero, inf_apply]; exact inf_le_right)
  have h2T_ne_top : (2 : ℝ≥0∞) * tailMass (ν₁ ⊓ ν₂) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top (ν₂.ne_top []) hle2)
  refine ENNReal.le_sub_of_add_le_right h2T_ne_top ?_
  have htwoT : (2 : ℝ≥0∞) * tailMass (ν₁ ⊓ ν₂)
      = tailMass (ν₁ ⊓ ν₂) + tailMass (ν₁ ⊓ ν₂) := two_mul _
  calc (∑' t : ℕ, levelSum t (defect (ν₁ ⊓ ν₂))) + 2 * tailMass (ν₁ ⊓ ν₂)
      = ((∑' t : ℕ, levelSum t (defect (ν₁ ⊓ ν₂))) + tailMass (ν₁ ⊓ ν₂))
          + tailMass (ν₁ ⊓ ν₂) := by rw [htwoT, add_assoc]
    _ = (ν₁ ⊓ ν₂) [] + tailMass (ν₁ ⊓ ν₂) := by rw [← hdecomp]
    _ ≤ ν₁ [] + ν₂ [] := add_le_add hle1 hle2

/-- Q3 (`OpenProblems.InfDefectBound`) holds, for all semimeasures — the
`IsMeasure` hypotheses in its statement are simply not needed. -/
theorem infDefectBound_holds : OpenProblems.InfDefectBound :=
  fun μ₁ μ₂ _ _ => tsum_defect_inf_le μ₁ μ₂

/-! ## Part B2: the sharp identity — the meet leaks exactly the TV distance -/

/-- Symmetric difference (= `|ν₁ x - ν₂ x|` since both values are finite). -/
noncomputable def absDiff (ν₁ ν₂ : Semimeasure) (x : List Bool) : ℝ≥0∞ :=
  (ν₁ x - ν₂ x) + (ν₂ x - ν₁ x)

/-- A measure's level sums are all equal to the root mass: no mass ever
halts, so nothing is lost by summing over any finite horizon. -/
lemma IsMeasure.levelSum_eq_root {μ : Semimeasure} (h : IsMeasure μ) (n : ℕ) :
    levelSum n μ = μ [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : (fun x => μ (false :: x) + μ (true :: x)) = (fun x => μ x) := funext h
    rw [levelSum_succ, heq]
    exact ih

/-- Pointwise ENNReal identity: `2 * min a b + |a - b|₊ = a + b`. -/
lemma two_mul_inf_add_absDiff (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) :
    2 * (a ⊓ b) + ((a - b) + (b - a)) = a + b := by
  rcases le_total a b with h | h
  · rw [inf_eq_left.2 h, tsub_eq_zero_of_le h, zero_add, two_mul]
    calc a + a + (b - a) = a + (a + (b - a)) := add_assoc a a (b - a)
      _ = a + b := by rw [add_tsub_cancel_of_le h]
  · rw [inf_eq_right.2 h, tsub_eq_zero_of_le h, add_zero, two_mul]
    calc b + b + (a - b) = b + (b + (a - b)) := add_assoc b b (a - b)
      _ = b + a := by rw [add_tsub_cancel_of_le h]
      _ = a + b := add_comm b a

/-- Helper: `levelSum` commutes with scaling by a constant. -/
private lemma levelSum_two_smul (n : ℕ) (f : List Bool → ℝ≥0∞) :
    levelSum n (fun x => 2 * f x) = 2 * levelSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [levelSum_succ, ← mul_add]
    exact ih _

/-- Helper: `levelSum` only depends on `f` through its values. -/
private lemma levelSum_congr (n : ℕ) {f g : List Bool → ℝ≥0∞} (h : ∀ x, f x = g x) :
    levelSum n f = levelSum n g :=
  le_antisymm (levelSum_mono n fun x => (h x).le) (levelSum_mono n fun x => (h x).ge)

/-- Summing the pointwise identity `two_mul_inf_add_absDiff` over a level:
`2 * levelSum n (ν₁ ⊓ ν₂) + levelSum n (absDiff ν₁ ν₂) = levelSum n ν₁ +
levelSum n ν₂`. -/
lemma levelSum_two_mul_inf_add_absDiff (ν₁ ν₂ : Semimeasure) (n : ℕ) :
    2 * levelSum n (ν₁ ⊓ ν₂) + levelSum n (absDiff ν₁ ν₂)
      = levelSum n ν₁ + levelSum n ν₂ := by
  have h1 : levelSum n (ν₁ ⊓ ν₂) = levelSum n (fun x => ν₁ x ⊓ ν₂ x) :=
    levelSum_congr n (fun x => inf_apply ν₁ ν₂ x)
  have h2 : levelSum n (fun x => 2 * (ν₁ x ⊓ ν₂ x)) = 2 * levelSum n (fun x => ν₁ x ⊓ ν₂ x) :=
    levelSum_two_smul n (fun x => ν₁ x ⊓ ν₂ x)
  have h3 : levelSum n (fun x => 2 * (ν₁ x ⊓ ν₂ x) + absDiff ν₁ ν₂ x)
      = levelSum n (fun x => 2 * (ν₁ x ⊓ ν₂ x)) + levelSum n (absDiff ν₁ ν₂) :=
    levelSum_add n _ _
  have h4 : levelSum n (fun x => 2 * (ν₁ x ⊓ ν₂ x) + absDiff ν₁ ν₂ x)
      = levelSum n (fun x => ν₁ x + ν₂ x) :=
    levelSum_congr n
      (fun x => two_mul_inf_add_absDiff (ν₁ x) (ν₂ x) (ν₁.ne_top x) (ν₂.ne_top x))
  have h5 : levelSum n (fun x => ν₁ x + ν₂ x) = levelSum n ν₁ + levelSum n ν₂ :=
    levelSum_add n ν₁ ν₂
  calc 2 * levelSum n (ν₁ ⊓ ν₂) + levelSum n (absDiff ν₁ ν₂)
      = 2 * levelSum n (fun x => ν₁ x ⊓ ν₂ x) + levelSum n (absDiff ν₁ ν₂) := by rw [h1]
    _ = levelSum n (fun x => 2 * (ν₁ x ⊓ ν₂ x)) + levelSum n (absDiff ν₁ ν₂) := by rw [h2]
    _ = levelSum n (fun x => 2 * (ν₁ x ⊓ ν₂ x) + absDiff ν₁ ν₂ x) := h3.symm
    _ = levelSum n (fun x => ν₁ x + ν₂ x) := h4
    _ = levelSum n ν₁ + levelSum n ν₂ := h5

/-- For measures, the level-`n` total variation `levelSum n (absDiff ν₁ ν₂)`
is monotone (increasing) in `n`: splitting each string into its two
extensions can only reveal more disagreement, never less. -/
lemma levelSum_absDiff_mono (ν₁ ν₂ : Semimeasure) (h₁ : IsMeasure ν₁)
    (h₂ : IsMeasure ν₂) : Monotone fun n => levelSum n (absDiff ν₁ ν₂) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [levelSum_succ]
  apply levelSum_mono
  intro x
  have e1 : ν₁ x = ν₁ (false :: x) + ν₁ (true :: x) := (h₁ x).symm
  have e2 : ν₂ x = ν₂ (false :: x) + ν₂ (true :: x) := (h₂ x).symm
  show absDiff ν₁ ν₂ x ≤ absDiff ν₁ ν₂ (false :: x) + absDiff ν₁ ν₂ (true :: x)
  unfold absDiff
  rw [e1, e2]
  have b1 := add_tsub_add_le_tsub_add_tsub (a := ν₁ (false :: x)) (b := ν₁ (true :: x))
      (c := ν₂ (false :: x)) (d := ν₂ (true :: x))
  have b2 := add_tsub_add_le_tsub_add_tsub (a := ν₂ (false :: x)) (b := ν₂ (true :: x))
      (c := ν₁ (false :: x)) (d := ν₁ (true :: x))
  calc (ν₁ (false :: x) + ν₁ (true :: x)) - (ν₂ (false :: x) + ν₂ (true :: x))
        + ((ν₂ (false :: x) + ν₂ (true :: x)) - (ν₁ (false :: x) + ν₁ (true :: x)))
      ≤ ((ν₁ (false :: x) - ν₂ (false :: x)) + (ν₁ (true :: x) - ν₂ (true :: x)))
        + ((ν₂ (false :: x) - ν₁ (false :: x)) + (ν₂ (true :: x) - ν₁ (true :: x))) :=
        add_le_add b1 b2
    _ = ((ν₁ (false :: x) - ν₂ (false :: x)) + (ν₂ (false :: x) - ν₁ (false :: x)))
        + ((ν₁ (true :: x) - ν₂ (true :: x)) + (ν₂ (true :: x) - ν₁ (true :: x))) := by
        ring
    _ = absDiff ν₁ ν₂ (false :: x) + absDiff ν₁ ν₂ (true :: x) := rfl

/-- The sup/inf exchange lemma from `mass_decomposition`, extracted: if
`a n + b n = C` for all `n` with `a` antitone and `C` finite, then `⨅ a + ⨆ b
= C`. (`ha` is not needed for the proof — the identity `b n = C - a n`
already forces the exchange — but is kept in the signature since every use
site in this file supplies an antitone `a`.) -/
lemma iInf_add_iSup_of_antitone_of_sum_const {a b : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (ha : Antitone a) (hsum : ∀ n, a n + b n = C) :
    (⨅ n, a n) + (⨆ n, b n) = C := by
  have han : ∀ n, a n ≤ C := fun n => by rw [← hsum n]; exact le_add_right le_rfl
  have hane : ∀ n, a n ≠ ∞ := fun n => ne_top_of_le_ne_top hC (han n)
  have hb : ∀ n, b n = C - a n := fun n => by
    have h := hsum n
    rw [add_comm] at h
    exact ENNReal.eq_sub_of_add_eq (hane n) h
  have hsup : (⨆ n, b n) = C - ⨅ n, a n := by
    simp_rw [hb]
    exact ENNReal.sub_iInf.symm
  rw [hsup]
  exact add_tsub_cancel_of_le ((iInf_le a 0).trans (han 0))

/-- **B2, the sharp identity.**  For probability measures `μ₁, μ₂`, twice
the total halting mass of `μ₁ ⊓ μ₂` equals the supremum over depths of the
level total variation `∑_{|x|=n} |μ₁ x - μ₂ x|` — i.e. the mass the meet
leaks is exactly the standard total variation distance between `μ₁` and
`μ₂`. This is the sharp content that Q3 (`InfDefectBound`) was fishing for. -/
theorem two_mul_tsum_defect_inf_eq_tv (μ₁ μ₂ : Semimeasure)
    (h₁ : IsMeasure μ₁) (h₂ : IsMeasure μ₂) (r₁ : μ₁ [] = 1) (r₂ : μ₂ [] = 1) :
    2 * (∑' t : ℕ, levelSum t (defect (μ₁ ⊓ μ₂)))
      = ⨆ n, levelSum n (absDiff μ₁ μ₂) := by
  have hone2 : μ₁ [] + μ₂ [] = 2 := by rw [r₁, r₂]; norm_num
  have hsum2 : ∀ n, 2 * levelSum n (μ₁ ⊓ μ₂) + levelSum n (absDiff μ₁ μ₂) = 2 := by
    intro n
    have hn := levelSum_two_mul_inf_add_absDiff μ₁ μ₂ n
    rwa [h₁.levelSum_eq_root n, h₂.levelSum_eq_root n, hone2] at hn
  have hLanti : Antitone (fun n => levelSum n (μ₁ ⊓ μ₂)) := (μ₁ ⊓ μ₂).levelSum_antitone
  have h2Lanti : Antitone (fun n => 2 * levelSum n (μ₁ ⊓ μ₂)) :=
    fun m n hmn => mul_le_mul_left' (hLanti hmn) 2
  have hexchange := iInf_add_iSup_of_antitone_of_sum_const
      (a := fun n => 2 * levelSum n (μ₁ ⊓ μ₂)) (b := fun n => levelSum n (absDiff μ₁ μ₂))
      (C := 2) (by norm_num) h2Lanti hsum2
  have hiinf : (⨅ n, 2 * levelSum n (μ₁ ⊓ μ₂)) = 2 * tailMass (μ₁ ⊓ μ₂) :=
    (ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)).symm
  rw [hiinf] at hexchange
  have hroot : (μ₁ ⊓ μ₂) [] = 1 := by rw [inf_apply, r₁, r₂]; simp
  have hdecomp := (μ₁ ⊓ μ₂).mass_decomposition
  rw [hroot] at hdecomp
  have htsum2 : 2 * (∑' t, levelSum t (defect (μ₁ ⊓ μ₂))) + 2 * tailMass (μ₁ ⊓ μ₂) = 2 := by
    have h2 := congrArg (fun z => 2 * z) hdecomp
    simp only [mul_one, mul_add] at h2
    exact h2.symm
  have htail_le_one : tailMass (μ₁ ⊓ μ₂) ≤ 1 := by
    have h0 := tailMass_le_levelSum (μ₁ ⊓ μ₂) 0
    rwa [levelSum_zero, hroot] at h0
  have h2T_ne_top : (2 : ℝ≥0∞) * tailMass (μ₁ ⊓ μ₂) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top ENNReal.one_ne_top htail_le_one)
  have step : (⨆ n, levelSum n (absDiff μ₁ μ₂)) + 2 * tailMass (μ₁ ⊓ μ₂)
      = 2 * (∑' t, levelSum t (defect (μ₁ ⊓ μ₂))) + 2 * tailMass (μ₁ ⊓ μ₂) := by
    rw [add_comm (⨆ n, levelSum n (absDiff μ₁ μ₂)) (2 * tailMass (μ₁ ⊓ μ₂)), hexchange]
    exact htsum2.symm
  exact ((ENNReal.add_left_inj h2T_ne_top).mp step).symm

end Semimeasure
