/-
# Mixture escape: the meet of two mixtures need not be a mixture

**Q1 (`OpenProblems.InfAbsorption`) is FALSE.**  For a fixed countable family
`F`, the pointwise infimum of two positively-weighted mixtures over `F` need
NOT be dominance-equivalent to *any* single positively-weighted mixture over
`F`: the `⊓`-construction genuinely escapes the mixture class, even up to
dominance-equivalence.

**Corollary: Q4 (`OpenProblems.DominantNonMixture`) is resolved positively**
for the explicit family `Fam` constructed here.  This is a purely
order-theoretic, machine-checked instance of the Wood–Sunehag–Hutter
separation (dominant lower-semicomputable semimeasures strictly exceed the
mixtures) — no computability is involved at all.

## The construction

Paths (time order, i.e. as functions `ℕ → Bool` giving the bit at each time):
* `zPath m = 0^m 1 0^ω`: `true` at time `m`, `false` elsewhere.
* `yPath m = 0^m 1^ω`: `false` before time `m`, `true` from time `m` on.

Family `Fam : ℕ → Semimeasure`: `Fam (2*m) = diracPath (zPath m)`,
`Fam (2*m+1) = diracPath (yPath m)`.

Weights (as Lean `ℝ≥0∞`-valued sequences on `ℕ`): `wa n = 2⁻¹^(n+2)`,
`we n = 2⁻¹^(2n+2)` (so `we n ≤ wa n`, both summable with sum `≤ 1/2`).
`W (2m) = wa m`, `W (2m+1) = we m`; `V` swaps the roles: `V (2m) = we m`,
`V (2m+1) = wa m`.  Both `W` and `V` are `PosWeights` (`∑' ≤ 1`, everywhere
nonzero).

Three key strings (Lean lists, newest bit at the head — i.e. reversed time
order): `sStr n = 0^n 1` is a prefix of *both* `zPath n` and `yPath n` and of
no other family member; `dStr n = 0^n 1 0` is a prefix of `zPath n` only;
`eStr n = 0^n 1 1` is a prefix of `yPath n` only.  Consequently, writing
`ξ := mix W Fam ⊓ mix V Fam`:

    ξ (sStr n) = wa n + we n,    ξ (dStr n) = ξ (eStr n) = we n.

If `ξ` were dominance-equivalent to some mixture `mix u Fam` with constants
`c₁ ≠ 0` (`ξ ≽ mix u`) and `c₂ ≠ 0` (`mix u ≽ ξ`), evaluating the two
dominance inequalities at `dStr n`, `eStr n`, `sStr n` and combining forces
`c₁ * c₂ * wa n ≤ 2 * we n` for *every* `n`, i.e. `c₁ * c₂ ≤ 2 * 2⁻¹ ^ n → 0`,
contradicting `c₁ * c₂ ≠ 0`.  See `not_domEquiv_meet_mix` for the
machine-checked argument, which is the shared core of both `not_infAbsorption`
and `dominantNonMixture_fam`.
-/

import SemimeasureTheory.OpenProblems
import SemimeasureTheory.CountableBarrier

open scoped ENNReal

namespace Semimeasure

/-! ## The two path families -/

/-- `zPath m` is the infinite path `0^m 1 0^ω` (time order): `true` at time
`m`, `false` at every other time. -/
def zPath (m : ℕ) : ℕ → Bool := fun i => decide (i = m)

/-- `yPath m` is the infinite path `0^m 1^ω` (time order): `false` before
time `m`, `true` from time `m` onward. -/
def yPath (m : ℕ) : ℕ → Bool := fun i => decide (m ≤ i)

/-! ## Prefixes of the all-`false` strings -/

/-- The length-`k` all-`false` string is a prefix of `zPath m` iff the
private `1`-bit of `zPath m` (at time `m`) has not appeared yet, i.e.
`k ≤ m`. -/
lemma isPrefixOf_zPath_replicate (m : ℕ) :
    ∀ k : ℕ, IsPrefixOf (zPath m) (List.replicate k false) ↔ k ≤ m := by
  intro k
  induction k with
  | zero => simp [IsPrefixOf]
  | succ k ih =>
    simp only [List.replicate_succ, IsPrefixOf, List.length_replicate, ih, zPath,
      decide_eq_false_iff_not]
    omega

/-- The length-`k` all-`false` string is a prefix of `yPath m` iff time `k`
has not yet reached the switch-over time `m`, i.e. `k ≤ m`. -/
lemma isPrefixOf_yPath_replicate (m : ℕ) :
    ∀ k : ℕ, IsPrefixOf (yPath m) (List.replicate k false) ↔ k ≤ m := by
  intro k
  induction k with
  | zero => simp [IsPrefixOf]
  | succ k ih =>
    simp only [List.replicate_succ, IsPrefixOf, List.length_replicate, ih, yPath,
      decide_eq_false_iff_not]
    omega

/-! ## The three key strings -/

/-- The shared string `0^n 1` (time order), as a Lean list (newest bit at the
head): a prefix of both `zPath n` and `yPath n`, and of no other family
member. -/
def sStr (n : ℕ) : List Bool := true :: List.replicate n false

/-- The `zPath`-private string `0^n 1 0`. -/
def dStr (n : ℕ) : List Bool := false :: sStr n

/-- The `yPath`-private string `0^n 1 1`. -/
def eStr (n : ℕ) : List Bool := true :: sStr n

@[simp] lemma sStr_length (n : ℕ) : (sStr n).length = n + 1 := by simp [sStr]

lemma isPrefixOf_zPath_sStr (m n : ℕ) :
    IsPrefixOf (zPath m) (sStr n) ↔ m = n := by
  unfold sStr
  simp only [IsPrefixOf, List.length_replicate, isPrefixOf_zPath_replicate, zPath,
    decide_eq_true_eq]
  omega

lemma isPrefixOf_yPath_sStr (m n : ℕ) :
    IsPrefixOf (yPath m) (sStr n) ↔ m = n := by
  unfold sStr
  simp only [IsPrefixOf, List.length_replicate, isPrefixOf_yPath_replicate, yPath,
    decide_eq_true_eq]
  omega

lemma isPrefixOf_zPath_dStr (m n : ℕ) :
    IsPrefixOf (zPath m) (dStr n) ↔ m = n := by
  unfold dStr
  simp only [IsPrefixOf, sStr_length, isPrefixOf_zPath_sStr, zPath, decide_eq_false_iff_not]
  omega

lemma isPrefixOf_yPath_dStr_false (m n : ℕ) :
    ¬ IsPrefixOf (yPath m) (dStr n) := by
  unfold dStr
  simp only [IsPrefixOf, sStr_length, isPrefixOf_yPath_sStr, yPath, decide_eq_false_iff_not]
  omega

lemma isPrefixOf_zPath_eStr_false (m n : ℕ) :
    ¬ IsPrefixOf (zPath m) (eStr n) := by
  unfold eStr
  simp only [IsPrefixOf, sStr_length, isPrefixOf_zPath_sStr, zPath, decide_eq_true_eq]
  omega

lemma isPrefixOf_yPath_eStr (m n : ℕ) :
    IsPrefixOf (yPath m) (eStr n) ↔ m = n := by
  unfold eStr
  simp only [IsPrefixOf, sStr_length, isPrefixOf_yPath_sStr, yPath, decide_eq_true_eq]
  omega

/-! ## Dirac-path evaluations at the key strings -/

lemma diracPath_zPath_sStr (m n : ℕ) :
    diracPath (zPath m) (sStr n) = if m = n then 1 else 0 := by
  simp only [diracPath_apply, isPrefixOf_zPath_sStr]

lemma diracPath_yPath_sStr (m n : ℕ) :
    diracPath (yPath m) (sStr n) = if m = n then 1 else 0 := by
  simp only [diracPath_apply, isPrefixOf_yPath_sStr]

lemma diracPath_zPath_dStr (m n : ℕ) :
    diracPath (zPath m) (dStr n) = if m = n then 1 else 0 := by
  simp only [diracPath_apply, isPrefixOf_zPath_dStr]

lemma diracPath_yPath_dStr (m n : ℕ) : diracPath (yPath m) (dStr n) = 0 := by
  simp only [diracPath_apply, if_neg (isPrefixOf_yPath_dStr_false m n)]

lemma diracPath_zPath_eStr (m n : ℕ) : diracPath (zPath m) (eStr n) = 0 := by
  simp only [diracPath_apply, if_neg (isPrefixOf_zPath_eStr_false m n)]

lemma diracPath_yPath_eStr (m n : ℕ) :
    diracPath (yPath m) (eStr n) = if m = n then 1 else 0 := by
  simp only [diracPath_apply, isPrefixOf_yPath_eStr]

/-! ## The family `Fam` -/

/-- The countable family: even indices carry `zPath`, odd indices `yPath`. -/
noncomputable def Fam (i : ℕ) : Semimeasure :=
  if i % 2 = 0 then diracPath (zPath (i / 2)) else diracPath (yPath (i / 2))

lemma Fam_even (m : ℕ) : Fam (2 * m) = diracPath (zPath m) := by
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  show (if (2 * m) % 2 = 0 then diracPath (zPath ((2 * m) / 2))
        else diracPath (yPath ((2 * m) / 2))) = diracPath (zPath m)
  rw [if_pos h1, h2]

lemma Fam_odd (m : ℕ) : Fam (2 * m + 1) = diracPath (yPath m) := by
  have h2 : (2 * m + 1) / 2 = m := by omega
  show (if (2 * m + 1) % 2 = 0 then diracPath (zPath ((2 * m + 1) / 2))
        else diracPath (yPath ((2 * m + 1) / 2))) = diracPath (yPath m)
  rw [if_neg (by omega), h2]

lemma Fam_apply_sStr_two_mul (n : ℕ) : Fam (2 * n) (sStr n) = 1 := by
  rw [Fam_even, diracPath_zPath_sStr, if_pos rfl]

lemma Fam_apply_sStr_two_mul_add_one (n : ℕ) : Fam (2 * n + 1) (sStr n) = 1 := by
  rw [Fam_odd, diracPath_yPath_sStr, if_pos rfl]

lemma Fam_apply_dStr_two_mul (n : ℕ) : Fam (2 * n) (dStr n) = 1 := by
  rw [Fam_even, diracPath_zPath_dStr, if_pos rfl]

lemma Fam_apply_eStr_two_mul_add_one (n : ℕ) : Fam (2 * n + 1) (eStr n) = 1 := by
  rw [Fam_odd, diracPath_yPath_eStr, if_pos rfl]

/-- Off the two-point support `{2n, 2n+1}`, every `Fam j` vanishes at
`sStr n`. -/
lemma Fam_apply_sStr_eq_zero {j n : ℕ} (h1 : j ≠ 2 * n) (h2 : j ≠ 2 * n + 1) :
    Fam j (sStr n) = 0 := by
  rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hj : j = 2 * m := by omega
    subst hj
    rw [Fam_even, diracPath_zPath_sStr, if_neg (by omega)]
  · subst hm
    rw [Fam_odd, diracPath_yPath_sStr, if_neg (by omega)]

/-- Off the one-point support `{2n}`, every `Fam j` vanishes at `dStr n`. -/
lemma Fam_apply_dStr_eq_zero {j n : ℕ} (h : j ≠ 2 * n) : Fam j (dStr n) = 0 := by
  rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hj : j = 2 * m := by omega
    subst hj
    rw [Fam_even, diracPath_zPath_dStr, if_neg (by omega)]
  · subst hm
    rw [Fam_odd, diracPath_yPath_dStr]

/-- Off the one-point support `{2n+1}`, every `Fam j` vanishes at `eStr n`. -/
lemma Fam_apply_eStr_eq_zero {j n : ℕ} (h : j ≠ 2 * n + 1) : Fam j (eStr n) = 0 := by
  rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hj : j = 2 * m := by omega
    subst hj
    rw [Fam_even, diracPath_zPath_eStr]
  · subst hm
    rw [Fam_odd, diracPath_yPath_eStr, if_neg (by omega)]

/-! ## Evaluating mixtures over `Fam` at the key strings -/

/-- For *any* weights `u` (not just `W` or `V`), a mixture over `Fam`
evaluates at the shared string `sStr n` to the sum of the two weights on its
two-point support. -/
lemma mix_apply_sStr (u : ℕ → ℝ≥0∞) (hu : ∑' i, u i ≤ 1) (n : ℕ) :
    mix u Fam hu (sStr n) = u (2 * n) + u (2 * n + 1) := by
  show ∑' j, u j * Fam j (sStr n) = u (2 * n) + u (2 * n + 1)
  rw [tsum_eq_sum (s := ({2 * n, 2 * n + 1} : Finset ℕ))]
  · rw [Finset.sum_insert (by simp), Finset.sum_singleton,
      Fam_apply_sStr_two_mul, Fam_apply_sStr_two_mul_add_one, mul_one, mul_one]
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    push Not at hb
    rw [Fam_apply_sStr_eq_zero hb.1 hb.2, mul_zero]

lemma mix_apply_dStr (u : ℕ → ℝ≥0∞) (hu : ∑' i, u i ≤ 1) (n : ℕ) :
    mix u Fam hu (dStr n) = u (2 * n) := by
  show ∑' j, u j * Fam j (dStr n) = u (2 * n)
  rw [tsum_eq_sum (s := ({2 * n} : Finset ℕ))]
  · rw [Finset.sum_singleton, Fam_apply_dStr_two_mul, mul_one]
  · intro b hb
    simp only [Finset.mem_singleton] at hb
    rw [Fam_apply_dStr_eq_zero hb, mul_zero]

lemma mix_apply_eStr (u : ℕ → ℝ≥0∞) (hu : ∑' i, u i ≤ 1) (n : ℕ) :
    mix u Fam hu (eStr n) = u (2 * n + 1) := by
  show ∑' j, u j * Fam j (eStr n) = u (2 * n + 1)
  rw [tsum_eq_sum (s := ({2 * n + 1} : Finset ℕ))]
  · rw [Finset.sum_singleton, Fam_apply_eStr_two_mul_add_one, mul_one]
  · intro b hb
    simp only [Finset.mem_singleton] at hb
    rw [Fam_apply_eStr_eq_zero hb, mul_zero]

/-! ## Weights -/

/-- The "private" weight `a_n = 2^{-(n+2)}`. -/
noncomputable def wa (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (n + 2)

/-- The "shared" weight `ε_n = 2^{-(2n+2)}`, which is `≤ wa n`. -/
noncomputable def we (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (2 * n + 2)

/-- `W (2m) = wa m`, `W (2m+1) = we m`: puts the "private" weight on the
`zPath` component and the "shared" weight on the `yPath` component. -/
noncomputable def W (i : ℕ) : ℝ≥0∞ := if i % 2 = 0 then wa (i / 2) else we (i / 2)

/-- `V` swaps the roles of `wa` and `we` relative to `W`. -/
noncomputable def V (i : ℕ) : ℝ≥0∞ := if i % 2 = 0 then we (i / 2) else wa (i / 2)

lemma W_even (m : ℕ) : W (2 * m) = wa m := by
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  show (if (2 * m) % 2 = 0 then wa ((2 * m) / 2) else we ((2 * m) / 2)) = wa m
  rw [if_pos h1, h2]

lemma W_odd (m : ℕ) : W (2 * m + 1) = we m := by
  have h2 : (2 * m + 1) / 2 = m := by omega
  show (if (2 * m + 1) % 2 = 0 then wa ((2 * m + 1) / 2) else we ((2 * m + 1) / 2)) = we m
  rw [if_neg (by omega), h2]

lemma V_even (m : ℕ) : V (2 * m) = we m := by
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  show (if (2 * m) % 2 = 0 then we ((2 * m) / 2) else wa ((2 * m) / 2)) = we m
  rw [if_pos h1, h2]

lemma V_odd (m : ℕ) : V (2 * m + 1) = wa m := by
  have h2 : (2 * m + 1) / 2 = m := by omega
  show (if (2 * m + 1) % 2 = 0 then we ((2 * m + 1) / 2) else wa ((2 * m + 1) / 2)) = wa m
  rw [if_neg (by omega), h2]

lemma wa_ne_zero (n : ℕ) : wa n ≠ 0 := pow_ne_zero _ (by simp)
lemma we_ne_zero (n : ℕ) : we n ≠ 0 := pow_ne_zero _ (by simp)

/-- The exponent `2n+2` dominates `n+2`, so the "shared" weight is at most
the "private" one (base `≤ 1`). -/
lemma we_le_wa (n : ℕ) : we n ≤ wa n := by
  unfold we wa
  exact pow_le_pow_right_of_le_one' (by rw [ENNReal.inv_le_one]; norm_num) (by omega)

lemma W_ne_zero (i : ℕ) : W i ≠ 0 := by
  rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hi : i = 2 * m := by omega
    subst hi; rw [W_even]; exact wa_ne_zero m
  · subst hm; rw [W_odd]; exact we_ne_zero m

lemma V_ne_zero (i : ℕ) : V i ≠ 0 := by
  rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hi : i = 2 * m := by omega
    subst hi; rw [V_even]; exact we_ne_zero m
  · subst hm; rw [V_odd]; exact wa_ne_zero m

/-- `∑' n, wa n = 2⁻¹`: geometric series `2⁻¹^(n+2) = 2⁻¹² · 2⁻¹ⁿ`. -/
lemma tsum_wa : ∑' n, wa n = 2⁻¹ := by
  have h : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2) = 2⁻¹ ^ 2 * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun n => by rw [pow_add, mul_comm]
  show ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2) = 2⁻¹
  rw [h, ENNReal.tsum_geometric_two, pow_two, mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

/-- `∑' i, W i ≤ 1`: split into even/odd parts (`= ∑' wa + ∑' we`) and bound
`∑' we ≤ ∑' wa = 2⁻¹`, so the total is `≤ 2⁻¹ + 2⁻¹ = 1`. -/
lemma tsum_W_le_one : ∑' i, W i ≤ 1 := by
  have hsplit : (∑' n, W (2 * n)) + ∑' n, W (2 * n + 1) = ∑' i, W i :=
    tsum_even_add_odd ENNReal.summable ENNReal.summable
  rw [← hsplit]
  simp only [W_even, W_odd]
  calc (∑' n, wa n) + ∑' n, we n
      ≤ ∑' n, wa n + ∑' n, wa n := add_le_add le_rfl (ENNReal.tsum_le_tsum we_le_wa)
    _ = 2⁻¹ + 2⁻¹ := by rw [tsum_wa]
    _ = 1 := by rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]

lemma tsum_V_le_one : ∑' i, V i ≤ 1 := by
  have hsplit : (∑' n, V (2 * n)) + ∑' n, V (2 * n + 1) = ∑' i, V i :=
    tsum_even_add_odd ENNReal.summable ENNReal.summable
  rw [← hsplit]
  simp only [V_even, V_odd]
  calc (∑' n, we n) + ∑' n, wa n
      ≤ ∑' n, wa n + ∑' n, wa n := add_le_add (ENNReal.tsum_le_tsum we_le_wa) le_rfl
    _ = 2⁻¹ + 2⁻¹ := by rw [tsum_wa]
    _ = 1 := by rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]

lemma W_posWeights : OpenProblems.PosWeights W := ⟨tsum_W_le_one, W_ne_zero⟩
lemma V_posWeights : OpenProblems.PosWeights V := ⟨tsum_V_le_one, V_ne_zero⟩

/-! ## The meet `ξ = mix W Fam ⊓ mix V Fam` at the key strings -/

lemma xi_apply_sStr (n : ℕ) :
    (mix W Fam W_posWeights.1 ⊓ mix V Fam V_posWeights.1) (sStr n) = wa n + we n := by
  rw [inf_apply, mix_apply_sStr, mix_apply_sStr, W_even, W_odd, V_even, V_odd,
    add_comm (we n) (wa n), min_self]

lemma xi_apply_dStr (n : ℕ) :
    (mix W Fam W_posWeights.1 ⊓ mix V Fam V_posWeights.1) (dStr n) = we n := by
  rw [inf_apply, mix_apply_dStr, mix_apply_dStr, W_even, V_even]
  exact min_eq_right (we_le_wa n)

lemma xi_apply_eStr (n : ℕ) :
    (mix W Fam W_posWeights.1 ⊓ mix V Fam V_posWeights.1) (eStr n) = we n := by
  rw [inf_apply, mix_apply_eStr, mix_apply_eStr, W_odd, V_odd]
  exact min_eq_left (we_le_wa n)

/-! ## The endgame -/

/-- **Core lemma**, shared by `not_infAbsorption` and `dominantNonMixture_fam`:
no positively-weighted mixture `mix u Fam` is dominance-equivalent to the
meet `mix W Fam ⊓ mix V Fam`.

Sketch: `DomEquiv` gives constants `c₁ ≠ 0` (the meet dominates `mix u`) and
`c₂ ≠ 0` (`mix u` dominates the meet).  Evaluating at `dStr n` and `eStr n`
bounds `c₁ * u (2n) ≤ we n` and `c₁ * u (2n+1) ≤ we n`; evaluating at
`sStr n` bounds `c₂ * (wa n + we n) ≤ u (2n) + u (2n+1)`.  Combining:
`c₁ * c₂ * wa n ≤ 2 * we n` for every `n`, which (cancelling the common
factor `2⁻¹^(n+2)`) forces `c₁ * c₂ ≤ 2 * 2⁻¹ ^ n` for every `n` — impossible
for `c₁ * c₂ ≠ 0`, since `2⁻¹ ^ n` can be made smaller than any positive
value. -/
lemma not_domEquiv_meet_mix (u : ℕ → ℝ≥0∞) (hu1 : ∑' i, u i ≤ 1) :
    ¬ DomEquiv (mix W Fam W_posWeights.1 ⊓ mix V Fam V_posWeights.1) (mix u Fam hu1) := by
  rintro ⟨⟨c₁, hc₁0, h₁⟩, ⟨c₂, hc₂0, h₂⟩⟩
  have hd : ∀ n, c₁ * u (2 * n) ≤ we n := by
    intro n
    have := h₁ (dStr n)
    rwa [mix_apply_dStr, xi_apply_dStr] at this
  have he : ∀ n, c₁ * u (2 * n + 1) ≤ we n := by
    intro n
    have := h₁ (eStr n)
    rwa [mix_apply_eStr, xi_apply_eStr] at this
  have hs : ∀ n, c₂ * (wa n + we n) ≤ u (2 * n) + u (2 * n + 1) := by
    intro n
    have := h₂ (sStr n)
    rwa [xi_apply_sStr, mix_apply_sStr] at this
  have key : ∀ n, c₁ * c₂ * wa n ≤ 2 * we n := by
    intro n
    calc c₁ * c₂ * wa n = c₁ * (c₂ * wa n) := by ring
      _ ≤ c₁ * (c₂ * (wa n + we n)) := by gcongr; exact le_add_right le_rfl
      _ ≤ c₁ * (u (2 * n) + u (2 * n + 1)) := by gcongr; exact hs n
      _ = c₁ * u (2 * n) + c₁ * u (2 * n + 1) := by ring
      _ ≤ we n + we n := add_le_add (hd n) (he n)
      _ = 2 * we n := by ring
  have key2 : ∀ n, c₁ * c₂ ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ n := by
    intro n
    have hRHS : (2 : ℝ≥0∞) * we n = (2 * (2 : ℝ≥0∞)⁻¹ ^ n) * (2 : ℝ≥0∞)⁻¹ ^ (n + 2) := by
      have hexp : (2 : ℝ≥0∞)⁻¹ ^ (2 * n + 2) = (2 : ℝ≥0∞)⁻¹ ^ n * (2 : ℝ≥0∞)⁻¹ ^ (n + 2) := by
        rw [← pow_add]; congr 1; omega
      unfold we
      rw [hexp]; ring
    have hk := key n
    unfold wa at hk
    rw [hRHS] at hk
    have hp0 : (2 : ℝ≥0∞)⁻¹ ^ (n + 2) ≠ 0 := pow_ne_zero _ (by simp)
    have hpinf : (2 : ℝ≥0∞)⁻¹ ^ (n + 2) ≠ ∞ := ENNReal.pow_ne_top (by simp)
    exact (ENNReal.mul_le_mul_iff_left hp0 hpinf).mp hk
  have hne : c₁ * c₂ ≠ 0 := mul_ne_zero hc₁0 hc₂0
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt hne
  have hcalc : (2 : ℝ≥0∞) * 2⁻¹ ^ (n + 1) = 2⁻¹ ^ n := by
    rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have hfin := key2 (n + 1)
  rw [hcalc] at hfin
  exact absurd hfin (not_le.mpr hn)

/-- **Q1 (`InfAbsorption`) is FALSE.**  The pointwise meet of two
positively-weighted mixtures over a countable family can fail to be
dominance-equivalent to *every* positively-weighted mixture over that same
family: the `⊓`-construction genuinely escapes the mixture class, even up to
dominance-equivalence. -/
theorem not_infAbsorption : ¬ OpenProblems.InfAbsorption := by
  intro h
  obtain ⟨u, hu, hequiv⟩ := h Fam W V W_posWeights V_posWeights
  exact not_domEquiv_meet_mix u hu.1 hequiv

/-- **Q4 (`DominantNonMixture`), resolved positively for `Fam`.**  A purely
order-theoretic, machine-checked instance of the Wood–Sunehag–Hutter
separation (dominant semimeasures strictly exceed the mixtures) for an
explicit countable family: the meet of the two canonical mixtures over `Fam`
dominates every component of `Fam` (`IsUniversalFor.inf`), yet is not
dominance-equivalent to any positively-weighted mixture over `Fam` — with no
computability content whatsoever. -/
theorem dominantNonMixture_fam : OpenProblems.DominantNonMixture Fam :=
  ⟨mix W Fam W_posWeights.1 ⊓ mix V Fam V_posWeights.1,
    IsUniversalFor.inf (mixture_isUniversal W Fam W_posWeights.1 W_posWeights.2)
      (mixture_isUniversal V Fam V_posWeights.1 V_posWeights.2),
    fun u hu => not_domEquiv_meet_mix u hu.1⟩

/-- **The escape phenomenon is exactly about families not closed under
`⊓`.**  If a family *contains* the meet of two of its universal elements
and also contains a positively-weighted mixture of itself, then that meet
IS dominance-equivalent to that mixture — immediate from
`universal_unique`.  In particular, for the family of all lower
semicomputable semimeasures (which contains its meets, since `min` of
l.s.c. is l.s.c., and contains its universal mixtures), meets of universal
mixtures are absorbed: `ξ₁ ⊓ ξ₂ ≡ ξ_U`.  Contrast with `not_infAbsorption`:
`Fam` above contains neither its meets nor its mixtures, and the meet
escapes.  (For Hutter's Problem 2.3(a) this sharpens the picture: the
`⊓`-candidates over the effective family are dominance-equivalent to `ξ_U`,
but Martin-Löf convergence is not dominance-invariant — Hutter–Muchnik — so
they remain genuinely distinct candidates pointwise.) -/
theorem inf_domEquiv_mix_of_mem (F : ℕ → Semimeasure) (w : ℕ → ℝ≥0∞)
    (hw : ∑' i, w i ≤ 1) (hpos : ∀ i, w i ≠ 0) {ξ₁ ξ₂ : Semimeasure}
    (h₁ : IsUniversalFor F ξ₁) (h₂ : IsUniversalFor F ξ₂)
    (hmem_inf : ∃ i, F i = ξ₁ ⊓ ξ₂) (hmem_mix : ∃ j, F j = mix w F hw) :
    DomEquiv (ξ₁ ⊓ ξ₂) (mix w F hw) :=
  universal_unique F (h₁.inf h₂) (mixture_isUniversal w F hw hpos)
    hmem_inf hmem_mix

end Semimeasure
