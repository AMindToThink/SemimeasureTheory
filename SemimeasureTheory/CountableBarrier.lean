/-
# The countable barrier for universality

No single semimeasure multiplicatively dominates the Dirac path measure of
*every* infinite binary sequence.  Hence any universal semimeasure must
privilege a countable subfamily of environments — effectivity
(lower semicomputability) being the canonical choice.  This is the
structural reason Solomonoff induction is tied to computability.

Proof sketch: if `ξ` dominated every `diracPath z` with constant `c z > 0`,
pigeonhole over `A k = {z | (k+1)⁻¹ ≤ c z}` (whose union is the uncountable
set of all paths) yields an uncountable — in particular infinite — `A k`.
Pick `k + 2` distinct paths in `A k` and a horizon `N` long enough that their
length-`N` prefixes are distinct.  Each such prefix has `ξ`-mass at least
`(k+1)⁻¹`, so the level-`N` mass of `ξ` is at least `(k+2)/(k+1) > 1`,
contradicting `levelSum_le_one`.
-/

import SemimeasureTheory.Dominance

open scoped ENNReal

/-! ## Part 1: Dirac path semimeasures -/

/-- `IsPrefixOf z x` says the string `x` is the length-`|x|` prefix of the
infinite path `z`, respecting the head-is-newest convention: the head bit of
`b :: y` is the bit of `z` at time `y.length`. -/
def IsPrefixOf (z : ℕ → Bool) : List Bool → Prop
  | [] => True
  | b :: y => IsPrefixOf z y ∧ z y.length = b

instance IsPrefixOf.instDecidable (z : ℕ → Bool) :
    ∀ x : List Bool, Decidable (IsPrefixOf z x)
  | [] => isTrue trivial
  | b :: y =>
    haveI : Decidable (IsPrefixOf z y) := IsPrefixOf.instDecidable z y
    decidable_of_iff (IsPrefixOf z y ∧ z y.length = b) (by simp [IsPrefixOf])

/-- The Dirac path semimeasure of `z`: mass `1` on every prefix of `z`,
mass `0` elsewhere.  It is in fact a measure concentrated on the single
infinite path `z`. -/
noncomputable def diracPath (z : ℕ → Bool) : Semimeasure where
  toFun x := if IsPrefixOf z x then 1 else 0
  root_le_one' := by simp [IsPrefixOf]
  superadditive' := by
    intro x
    by_cases hx : IsPrefixOf z x
    · cases hb : z x.length
      · simp [IsPrefixOf, hx, hb]
      · simp [IsPrefixOf, hx, hb]
    · simp [IsPrefixOf, hx]

@[simp] lemma diracPath_apply (z : ℕ → Bool) (x : List Bool) :
    diracPath z x = if IsPrefixOf z x then 1 else 0 := rfl

/-- The length-`n` prefix of the path `z`, as a string (newest bit at the
head). -/
def prefixList (z : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => z n :: prefixList z n

@[simp] lemma prefixList_length (z : ℕ → Bool) (n : ℕ) :
    (prefixList z n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixList, ih]

lemma isPrefixOf_prefixList (z : ℕ → Bool) (n : ℕ) :
    IsPrefixOf z (prefixList z n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simp only [prefixList, IsPrefixOf, prefixList_length]
    exact ⟨ih, trivial⟩

lemma diracPath_prefixList (z : ℕ → Bool) (n : ℕ) :
    diracPath z (prefixList z n) = 1 := by
  rw [diracPath_apply, if_pos (isPrefixOf_prefixList z n)]

/-- Paths agreeing on their length-`n` prefixes agree at all times `< n`. -/
lemma bit_eq_of_prefixList_eq {z z' : ℕ → Bool} :
    ∀ n : ℕ, prefixList z n = prefixList z' n → ∀ i : ℕ, i < n → z i = z' i := by
  intro n
  induction n with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro h i hi
    simp only [prefixList] at h
    injection h with h1 h2
    by_cases hin : i < n
    · exact ih h2 i hin
    · have : i = n := by omega
      subst this
      exact h1

/-! ## Part 2: sums over distinct same-length strings are bounded by the
level sum -/

lemma sum_le_levelSum :
    ∀ (n : ℕ) (f : List Bool → ℝ≥0∞) (S : Finset (List Bool)),
      (∀ x ∈ S, x.length = n) → ∑ x ∈ S, f x ≤ Semimeasure.levelSum n f := by
  intro n
  induction n with
  | zero =>
    intro f S hS
    have hsub : S ⊆ {[]} := by
      intro x hx
      have hlen := hS x hx
      cases x with
      | nil => simp
      | cons b y => simp at hlen
    calc ∑ x ∈ S, f x ≤ ∑ x ∈ ({[]} : Finset (List Bool)), f x :=
          Finset.sum_le_sum_of_subset hsub
      _ = f [] := Finset.sum_singleton _ _
  | succ n ih =>
    intro f S hS
    classical
    set T : Finset (List Bool) := S.image List.tail with hT
    have hTlen : ∀ y ∈ T, y.length = n := by
      intro y hy
      rw [hT] at hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hx' := hS x hx
      cases x with
      | nil => simp at hx'
      | cons b x' =>
        simp only [List.length_cons] at hx'
        simp only [List.tail_cons]
        omega
    have hsub : S ⊆ T.biUnion (fun y => {false :: y, true :: y}) := by
      intro x hx
      have hx' := hS x hx
      cases x with
      | nil => simp at hx'
      | cons b y =>
        rw [Finset.mem_biUnion]
        refine ⟨y, ?_, ?_⟩
        · rw [hT]
          exact Finset.mem_image.mpr ⟨b :: y, hx, rfl⟩
        · cases b <;> simp
    have hdisj : (↑T : Set (List Bool)).PairwiseDisjoint
        (fun y => ({false :: y, true :: y} : Finset (List Bool))) := by
      intro y1 _ y2 _ hne
      rw [Function.onFun_apply, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl
      · rcases hx2 with h | h
        · injection h with h1 h2; exact hne h2
        · injection h with h1 h2; exact Bool.noConfusion h1
      · rcases hx2 with h | h
        · injection h with h1 h2; exact Bool.noConfusion h1
        · injection h with h1 h2; exact hne h2
    have hpair : ∀ y : List Bool,
        ∑ x ∈ ({false :: y, true :: y} : Finset (List Bool)), f x
          = f (false :: y) + f (true :: y) := by
      intro y
      rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    calc ∑ x ∈ S, f x
        ≤ ∑ x ∈ T.biUnion (fun y => {false :: y, true :: y}), f x :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ y ∈ T, ∑ x ∈ ({false :: y, true :: y} : Finset (List Bool)), f x :=
          Finset.sum_biUnion hdisj
      _ = ∑ y ∈ T, (f (false :: y) + f (true :: y)) :=
          Finset.sum_congr rfl fun y _ => hpair y
      _ ≤ Semimeasure.levelSum n (fun y => f (false :: y) + f (true :: y)) :=
          ih _ T hTlen
      _ = Semimeasure.levelSum (n + 1) f := (Semimeasure.levelSum_succ n f).symm

/-! ## Part 3: uncountability of paths, pigeonhole, and the main theorem -/

/-- Cantor's diagonal: the set of all infinite binary paths is uncountable. -/
lemma not_countable_univ_paths : ¬ (Set.univ : Set (ℕ → Bool)).Countable := by
  intro h
  have hc : Countable (ℕ → Bool) := Set.countable_univ_iff.mp h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf fun m => !(f m m)
  have hcontra := congrFun hn n
  simp at hcontra

/-- **Universality is intrinsically countable**: no single semimeasure
multiplicatively dominates the Dirac path measure of every infinite binary
sequence.  Any universal semimeasure must therefore privilege a countable
subfamily of environments — effectivity being the canonical choice. -/
theorem no_universal_over_all_paths :
    ¬ ∃ ξ : Semimeasure, ∀ z : ℕ → Bool, ξ.Dominates (diracPath z) := by
  classical
  rintro ⟨ξ, h⟩
  choose c hc0 hdom using h
  -- The dominance constant is a lower bound on `ξ` along every prefix of `z`.
  have hbound : ∀ (z : ℕ → Bool) (n : ℕ), c z ≤ ξ (prefixList z n) := by
    intro z n
    have hz := hdom z (prefixList z n)
    rwa [diracPath_prefixList, mul_one] at hz
  -- Pigeonhole: some `A k = {z | (k+1)⁻¹ ≤ c z}` is uncountable.
  have hexists : ∃ k : ℕ,
      ¬ {z : ℕ → Bool | ((k : ℝ≥0∞) + 1)⁻¹ ≤ c z}.Countable := by
    by_contra hall
    push Not at hall
    apply not_countable_univ_paths
    have hcover : (Set.univ : Set (ℕ → Bool)) ⊆
        ⋃ k : ℕ, {z : ℕ → Bool | ((k : ℝ≥0∞) + 1)⁻¹ ≤ c z} := by
      intro z _
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (hc0 z)
      exact ⟨n, le_trans (ENNReal.inv_le_inv.mpr le_self_add) hn.le⟩
    exact Set.Countable.mono hcover (Set.countable_iUnion hall)
  obtain ⟨k, hk⟩ := hexists
  have hAinf : {z : ℕ → Bool | ((k : ℝ≥0∞) + 1)⁻¹ ≤ c z}.Infinite :=
    fun hfin => hk hfin.countable
  -- Take `k + 2` distinct paths in `A k`.
  obtain ⟨Z, hZsub, hZcard⟩ := hAinf.exists_subset_card_eq (k + 2)
  -- A horizon `N` long enough to separate all pairs of paths in `Z`.
  have key : ∀ z z' : ℕ → Bool, ∃ m : ℕ, z ≠ z' → ∃ i, i < m ∧ z i ≠ z' i := by
    intro z z'
    by_cases hzz : z = z'
    · exact ⟨0, fun h' => absurd hzz h'⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hzz
      exact ⟨i + 1, fun _ => ⟨i, Nat.lt_succ_self i, hi⟩⟩
  choose D hD using key
  set N : ℕ := (Z ×ˢ Z).sup (fun p => D p.1 p.2) with hNdef
  have hinj : Set.InjOn (fun z => prefixList z N) ↑Z := by
    intro z hz z' hz' heq
    by_contra hne
    obtain ⟨i, hiD, hne_i⟩ := hD z z' hne
    have hle : D z z' ≤ N :=
      Finset.le_sup (f := fun p => D p.1 p.2) (b := (z, z'))
        (Finset.mem_product.mpr ⟨Finset.mem_coe.mp hz, Finset.mem_coe.mp hz'⟩)
    exact hne_i (bit_eq_of_prefixList_eq N heq i (lt_of_lt_of_le hiD hle))
  -- The `k + 2` distinct length-`N` prefixes, each of `ξ`-mass `≥ (k+1)⁻¹`.
  set S : Finset (List Bool) := Z.image (fun z => prefixList z N) with hSdef
  have hScard : S.card = k + 2 := by
    rw [hSdef, Finset.card_image_of_injOn hinj, hZcard]
  have hSlen : ∀ x ∈ S, x.length = N := by
    intro x hx
    rw [hSdef] at hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact prefixList_length z N
  have hSlow : ∀ x ∈ S, ((k : ℝ≥0∞) + 1)⁻¹ ≤ ξ x := by
    intro x hx
    rw [hSdef] at hx
    obtain ⟨z, hzZ, rfl⟩ := Finset.mem_image.mp hx
    have hzA : ((k : ℝ≥0∞) + 1)⁻¹ ≤ c z := hZsub (Finset.mem_coe.mpr hzZ)
    exact le_trans hzA (hbound z N)
  -- Summing: `(k+2) * (k+1)⁻¹ ≤ levelSum N ξ ≤ 1`, yet `(k+2) * (k+1)⁻¹ > 1`.
  have hcard_sum : (S.card : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹ ≤ ∑ x ∈ S, ξ x :=
    calc (S.card : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹
        = ∑ _x ∈ S, ((k : ℝ≥0∞) + 1)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, ξ x := Finset.sum_le_sum hSlow
  have hsum_le : ∑ x ∈ S, ξ x ≤ 1 :=
    le_trans (sum_le_levelSum N (⇑ξ) S hSlen) (ξ.levelSum_le_one N)
  have hfin : ((k + 2 : ℕ) : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹ ≤ 1 := by
    rw [← hScard]
    exact le_trans hcard_sum hsum_le
  have hne0 : ((k : ℝ≥0∞) + 1) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one le_add_self)
  have hnetop : ((k : ℝ≥0∞) + 1) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩
  have hinv0 : ((k : ℝ≥0∞) + 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hnetop
  have hinvtop : ((k : ℝ≥0∞) + 1)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hne0
  have hlt : ((k : ℝ≥0∞) + 1) < ((k + 2 : ℕ) : ℝ≥0∞) := by
    have hnat : ((k + 1 : ℕ) : ℝ≥0∞) < ((k + 2 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast Nat.lt_succ_self (k + 1)
    calc ((k : ℝ≥0∞) + 1) = ((k + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ < _ := hnat
  have hgt : (1 : ℝ≥0∞) < ((k + 2 : ℕ) : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹ :=
    calc (1 : ℝ≥0∞) = ((k : ℝ≥0∞) + 1) * ((k : ℝ≥0∞) + 1)⁻¹ :=
          (ENNReal.mul_inv_cancel hne0 hnetop).symm
      _ < ((k + 2 : ℕ) : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹ :=
          ENNReal.mul_lt_mul_left hinv0 hinvtop hlt
  exact absurd hfin (not_le.mpr hgt)
