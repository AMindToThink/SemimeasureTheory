/-
# The finitary core of Solomonoff's completeness theorem

Let `μ` be a probability measure on binary strings (most recent bit at the
head, as in `SemimeasureTheory.Defs`), let `ρ` be a semimeasure, and suppose
`ρ` multiplicatively dominates `μ` with constant `c > 0` (`c * μ x ≤ ρ x`).
Then the cumulative `μ`-expected squared error of `ρ`'s conditional
predictions against `μ`'s conditionals, over all horizons `< n`, is bounded
by `log (1/c)`, uniformly in `n`:

  `∑_{t < n} ∑_{|x| = t} μ x * ((μ(0x)/μ x − ρ(0x)/ρ x)² + (μ(1x)/μ x − ρ(1x)/ρ x)²)
     ≤ log (1/c)`.

With `ρ` a universal mixture and `c` the prior weight of `μ`, this is the
finitary core of Solomonoff/Hutter completeness: total prediction error
`≤ K(μ) · ln 2`.

Everything is over `ℝ` with explicit nonnegativity hypotheses; level sums are
the finite recursion `rsum`.  The analytic heart is Hutter's "entropy
inequality" (`entropy_ineq` below): a two-point Pinsker inequality allowing a
*subnormalized* comparison distribution.

Hypotheses vs the informal statement: we additionally assume `ρ [] ≤ 1`
(part of being a semimeasure, cf. `Semimeasure.root_le_one'`); it is needed
so that the KL divergence at horizon `0` is nonnegative.
-/
import Mathlib

namespace SolomonoffBound

/-! ## Level sums over binary strings -/

/-- Sum of `f` over all strings of length `n`:
`rsum n f = ∑_{|x| = n} f x`. -/
def rsum : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f => rsum n fun x => f (false :: x) + f (true :: x)

@[simp] lemma rsum_zero (f : List Bool → ℝ) : rsum 0 f = f [] := rfl

lemma rsum_succ (n : ℕ) (f : List Bool → ℝ) :
    rsum (n + 1) f = rsum n fun x => f (false :: x) + f (true :: x) := rfl

lemma rsum_add (n : ℕ) (f g : List Bool → ℝ) :
    rsum n (fun x => f x + g x) = rsum n f + rsum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [rsum_succ]
    rw [← ih]
    congr 1
    funext x
    ring

lemma rsum_mono (n : ℕ) {f g : List Bool → ℝ} (h : ∀ x, f x ≤ g x) :
    rsum n f ≤ rsum n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih => exact ih fun x => add_le_add (h _) (h _)

lemma rsum_mul_const (n : ℕ) (f : List Bool → ℝ) (a : ℝ) :
    rsum n (fun x => f x * a) = rsum n f * a := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [rsum_succ]
    rw [← ih]
    congr 1
    funext x
    ring

/-! ## The entropy inequality (two-point subnormalized Pinsker)

We follow Hutter's proof: first the classical normalized two-point Pinsker
inequality, then monotonicity in the second coordinate of the comparison
pair to allow subnormalization. -/

/-- `2 q² ≤ -log (1 - q)` for `q ∈ [0, 1)`. -/
lemma two_sq_le_neg_log_one_sub {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    2 * q ^ 2 ≤ -Real.log (1 - q) := by
  have hderiv : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (fun s : ℝ => -Real.log (1 - s) - 2 * s ^ 2) ((1 - t)⁻¹ - 4 * t) t := by
    intro t ht
    have h1t : (1 : ℝ) - t ≠ 0 := by
      have : (0 : ℝ) < 1 - t := by linarith [ht.2]
      exact this.ne'
    have hinner : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((1 - t)⁻¹ * (-1)) t :=
      (Real.hasDerivAt_log h1t).comp t hinner
    have hsq : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (2 * ((2 : ℕ) * t ^ (2 - 1) * 1)) t :=
      ((hasDerivAt_id t).pow 2).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => -Real.log (1 - s) - 2 * s ^ 2)
        (-((1 - t)⁻¹ * (-1)) - 2 * ((2 : ℕ) * t ^ (2 - 1) * 1)) t := hlog.neg.sub hsq
    have h3 : -((1 - t)⁻¹ * (-1)) - 2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1)
        = (1 - t)⁻¹ - 4 * t := by
      norm_num
      ring
    rw [h3] at h2
    exact h2
  have key : MonotoneOn (fun s : ℝ => -Real.log (1 - s) - 2 * s ^ 2) (Set.Ico (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · apply ContinuousOn.sub
      · apply ContinuousOn.neg
        apply ContinuousOn.log
        · exact (continuous_const.sub continuous_id).continuousOn
        · intro t ht
          have : (0 : ℝ) < 1 - t := by linarith [ht.2]
          exact this.ne'
      · exact (continuous_const.mul (continuous_pow 2)).continuousOn
    · rw [interior_Ico]
      intro t ht
      exact ((hderiv t ht).differentiableAt).differentiableWithinAt
    · rw [interior_Ico]
      intro t ht
      rw [(hderiv t ht).deriv]
      have h1t : (0 : ℝ) < 1 - t := by linarith [ht.2]
      have heq : (1 - t)⁻¹ - 4 * t = (1 - 2 * t) ^ 2 / (1 - t) := by
        field_simp
        ring
      rw [heq]
      positivity
  have h0mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_refl 0, one_pos⟩
  have hqmem : q ∈ Set.Ico (0 : ℝ) 1 := ⟨h0, h1⟩
  have := key h0mem hqmem h0
  simp only [sub_zero, Real.log_one, neg_zero] at this
  nlinarith [this]

/-- Classical two-point Pinsker inequality, interior case:
`2 (p − q)² ≤ p log (p/q) + (1−p) log ((1−p)/(1−q))` for `p, q ∈ (0,1)`. -/
lemma pinsker_two_point {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have h1p : (0 : ℝ) < 1 - p := by linarith
  have h1q : (0 : ℝ) < 1 - q := by linarith
  -- `g t = −p log t − (1−p) log (1−t) − 2 (p−t)²`; we show `g p ≤ g q`.
  set g : ℝ → ℝ :=
    fun t => -(p * Real.log t) - (1 - p) * Real.log (1 - t) - 2 * (p - t) ^ 2 with hgdef
  have hderiv : ∀ t : ℝ, 0 < t → t < 1 →
      HasDerivAt g ((t - p) * (1 - 2 * t) ^ 2 / (t * (1 - t))) t := by
    intro t ht0 ht1
    have ht0' : t ≠ 0 := ht0.ne'
    have h1t : (0 : ℝ) < 1 - t := by linarith
    have h1t' : (1 : ℝ) - t ≠ 0 := h1t.ne'
    have d1 : HasDerivAt (fun s : ℝ => p * Real.log s) (p * t⁻¹) t :=
      (Real.hasDerivAt_log ht0').const_mul p
    have hinner : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have d2 : HasDerivAt (fun s : ℝ => (1 - p) * Real.log (1 - s))
        ((1 - p) * ((1 - t)⁻¹ * (-1))) t :=
      ((Real.hasDerivAt_log h1t').comp t hinner).const_mul (1 - p)
    have d3 : HasDerivAt (fun s : ℝ => 2 * (p - s) ^ 2)
        (2 * ((2 : ℕ) * (p - t) ^ (2 - 1) * (-1))) t :=
      (((hasDerivAt_id t).const_sub p).pow 2).const_mul (2 : ℝ)
    have h2 : HasDerivAt g
        (-(p * t⁻¹) - (1 - p) * ((1 - t)⁻¹ * (-1))
          - 2 * ((2 : ℕ) * (p - t) ^ (2 - 1) * (-1))) t := (d1.neg.sub d2).sub d3
    have h3 : -(p * t⁻¹) - (1 - p) * ((1 - t)⁻¹ * (-1))
          - 2 * (((2 : ℕ) : ℝ) * (p - t) ^ (2 - 1) * (-1))
        = (t - p) * (1 - 2 * t) ^ 2 / (t * (1 - t)) := by
      norm_num
      field_simp
      ring
    rw [h3] at h2
    exact h2
  have hcont : ∀ a b : ℝ, 0 < a → b < 1 → ContinuousOn g (Set.Icc a b) := by
    intro a b ha hb
    apply ContinuousOn.sub
    apply ContinuousOn.sub
    · apply ContinuousOn.neg
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log continuousOn_id
      intro t ht
      exact (lt_of_lt_of_le ha ht.1).ne'
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log ((continuous_const.sub continuous_id).continuousOn)
      intro t ht
      have : (0 : ℝ) < 1 - t := by linarith [ht.2]
      exact this.ne'
    · exact (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn
  have key : g p ≤ g q := by
    rcases le_total q p with hle | hle
    · have anti : AntitoneOn g (Set.Icc q p) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc q p) (hcont q p hq0 hp1)
        · rw [interior_Icc]
          intro t ht
          exact ((hderiv t (hq0.trans ht.1) (ht.2.trans hp1)).differentiableAt).differentiableWithinAt
        · rw [interior_Icc]
          intro t ht
          have ht0 : 0 < t := hq0.trans ht.1
          have ht1 : t < 1 := ht.2.trans hp1
          rw [(hderiv t ht0 ht1).deriv]
          apply div_nonpos_of_nonpos_of_nonneg
          · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (sq_nonneg _)
          · have : (0 : ℝ) < 1 - t := by linarith
            positivity
      exact anti (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
    · have mono : MonotoneOn g (Set.Icc p q) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc p q) (hcont p q hp0 hq1)
        · rw [interior_Icc]
          intro t ht
          exact ((hderiv t (hp0.trans ht.1) (ht.2.trans hq1)).differentiableAt).differentiableWithinAt
        · rw [interior_Icc]
          intro t ht
          have ht0 : 0 < t := hp0.trans ht.1
          have ht1 : t < 1 := ht.2.trans hq1
          rw [(hderiv t ht0 ht1).deriv]
          apply div_nonneg
          · exact mul_nonneg (by linarith [ht.1]) (sq_nonneg _)
          · have : (0 : ℝ) < 1 - t := by linarith
            positivity
      exact mono (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
  simp only [hgdef] at key
  rw [Real.log_div hp0.ne' hq0.ne', Real.log_div h1p.ne' h1q.ne']
  ring_nf at key ⊢
  linarith [key]

/-- **Hutter's entropy inequality** (two-point subnormalized Pinsker):
if `p ∈ [0,1]` and `q, q' ≥ 0` with `q + q' ≤ 1`, and the positivity side
conditions forced by dominance hold, then

  `(p − q)² + ((1−p) − q')² ≤ p log (p/q) + (1−p) log ((1−p)/q')`.

Junk-value conventions (`x/0 = 0`, `log 0 = 0`) make the degenerate cases
literally true. -/
lemma entropy_ineq {p q q' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (hsum : q + q' ≤ 1) (hpq : 0 < p → 0 < q) (hpq' : p < 1 → 0 < q') :
    (p - q) ^ 2 + ((1 - p) - q') ^ 2 ≤
      p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / q') := by
  rcases hp0.eq_or_lt with hp | hp
  · -- `p = 0`: reduces to `q² + (1 − q')² ≤ −log q'`.
    obtain rfl : p = 0 := hp.symm
    have hq'0 : 0 < q' := hpq' one_pos
    have hq'1 : q' ≤ 1 := by linarith
    have hsq : q ^ 2 ≤ (1 - q') ^ 2 := by nlinarith
    have hA := two_sq_le_neg_log_one_sub (q := 1 - q') (by linarith) (by linarith)
    rw [show (1 : ℝ) - (1 - q') = q' by ring] at hA
    simp only [zero_sub, neg_sq, sub_zero, zero_add, one_mul, zero_div,
      Real.log_zero, mul_zero]
    rw [one_div, Real.log_inv]
    nlinarith [hA, hsq]
  rcases hp1.eq_or_lt with hp1' | hp1'
  · -- `p = 1`: reduces to `(1 − q)² + q'² ≤ −log q`.
    obtain rfl : p = 1 := hp1'
    have hq0 : 0 < q := hpq one_pos
    have hq'le : q' ≤ 1 - q := by linarith
    have hsq : q' ^ 2 ≤ (1 - q) ^ 2 := by nlinarith
    have hA := two_sq_le_neg_log_one_sub (q := 1 - q) (by linarith) (by linarith)
    rw [show (1 : ℝ) - (1 - q) = q by ring] at hA
    simp only [sub_self, zero_sub, neg_sq, add_zero, one_mul, zero_div,
      Real.log_zero, mul_zero]
    rw [one_div, Real.log_inv]
    nlinarith [hA, hsq]
  · -- interior case `0 < p < 1`.
    have hq0 : 0 < q := hpq hp
    have hq'0 : 0 < q' := hpq' hp1'
    have hq1 : q < 1 := by linarith
    have hq'le : q' ≤ 1 - q := by linarith
    have h1p : (0 : ℝ) < 1 - p := by linarith
    have h1q : (0 : ℝ) < 1 - q := by linarith
    -- `G s = −(1−p) log s − ((1−p) − s)²` is antitone on `[q', 1−q]`.
    set G : ℝ → ℝ := fun s => -((1 - p) * Real.log s) - ((1 - p) - s) ^ 2 with hGdef
    have hGderiv : ∀ s : ℝ, 0 < s →
        HasDerivAt G ((2 * s * ((1 - p) - s) - (1 - p)) / s) s := by
      intro s hs
      have hs' : s ≠ 0 := hs.ne'
      have d1 : HasDerivAt (fun u : ℝ => (1 - p) * Real.log u) ((1 - p) * s⁻¹) s :=
        (Real.hasDerivAt_log hs').const_mul (1 - p)
      have d2 : HasDerivAt (fun u : ℝ => ((1 - p) - u) ^ 2)
          ((2 : ℕ) * ((1 - p) - s) ^ (2 - 1) * (-1)) s :=
        ((hasDerivAt_id s).const_sub (1 - p)).pow 2
      have h2 : HasDerivAt G
          (-((1 - p) * s⁻¹) - (2 : ℕ) * ((1 - p) - s) ^ (2 - 1) * (-1)) s :=
        d1.neg.sub d2
      have h3 : -((1 - p) * s⁻¹) - ((2 : ℕ) : ℝ) * ((1 - p) - s) ^ (2 - 1) * (-1)
          = (2 * s * ((1 - p) - s) - (1 - p)) / s := by
        norm_num
        field_simp
        ring
      rw [h3] at h2
      exact h2
    have hanti : AntitoneOn G (Set.Icc q' (1 - q)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc q' (1 - q))
      · apply ContinuousOn.sub
        · apply ContinuousOn.neg
          apply ContinuousOn.mul continuousOn_const
          apply ContinuousOn.log continuousOn_id
          intro s hs
          exact (lt_of_lt_of_le hq'0 hs.1).ne'
        · exact (((continuous_const.sub continuous_id).pow 2)).continuousOn
      · rw [interior_Icc]
        intro s hs
        exact ((hGderiv s (hq'0.trans hs.1)).differentiableAt).differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        have hs0 : 0 < s := hq'0.trans hs.1
        have hs1 : s < 1 := by
          have := hs.2
          linarith
        rw [(hGderiv s hs0).deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ hs0.le
        nlinarith [sq_nonneg (2 * s - (1 - p))]
    have hG : G (1 - q) ≤ G q' :=
      hanti (Set.left_mem_Icc.mpr hq'le) (Set.right_mem_Icc.mpr hq'le) hq'le
    have hP := pinsker_two_point hp hp1' hq0 hq1
    simp only [hGdef] at hG
    rw [Real.log_div h1p.ne' h1q.ne'] at hP
    rw [Real.log_div h1p.ne' hq'0.ne']
    ring_nf at hG hP ⊢
    linarith [hG, hP]

/-! ## KL divergence along the tree and the chain rule -/

/-- The horizon-`n` KL divergence `∑_{|x| = n} μ x log (μ x / ρ x)`. -/
noncomputable def klSum (μ ρ : List Bool → ℝ) (n : ℕ) : ℝ :=
  rsum n fun x => μ x * Real.log (μ x / ρ x)

/-- The `μ`-weighted one-step conditional KL divergence at `x`
(written with weights `μ (b :: x)` absorbed, which is the junk-value-safe
form). -/
noncomputable def stepKL (μ ρ : List Bool → ℝ) (x : List Bool) : ℝ :=
  μ (false :: x) * Real.log ((μ (false :: x) / μ x) / (ρ (false :: x) / ρ x))
    + μ (true :: x) * Real.log ((μ (true :: x) / μ x) / (ρ (true :: x) / ρ x))

/-- The `μ`-weighted squared prediction error of `ρ`'s conditionals at `x`. -/
noncomputable def sqErr (μ ρ : List Bool → ℝ) (x : List Bool) : ℝ :=
  μ x * ((μ (false :: x) / μ x - ρ (false :: x) / ρ x) ^ 2
    + (μ (true :: x) / μ x - ρ (true :: x) / ρ x) ^ 2)

section Main

variable {μ ρ : List Bool → ℝ} {c : ℝ}

/-- Children of a `μ`-null string are `μ`-null. -/
lemma mu_child_eq_zero (hμ0 : ∀ x, 0 ≤ μ x)
    (hμadd : ∀ x, μ (false :: x) + μ (true :: x) = μ x)
    {x : List Bool} (hx : μ x = 0) (b : Bool) : μ (b :: x) = 0 := by
  have h := hμadd x
  rw [hx] at h
  have hf := hμ0 (false :: x)
  have ht := hμ0 (true :: x)
  cases b
  · linarith
  · linarith

/-- Dominance transfers positivity from `μ` to `ρ`. -/
lemma rho_pos_of_mu_pos (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ρ x)
    {x : List Bool} (hx : 0 < μ x) : 0 < ρ x :=
  lt_of_lt_of_le (mul_pos hc hx) (hdom x)

/-- A measure has total mass `1` at every horizon. -/
lemma rsum_mu_eq_one (hμadd : ∀ x, μ (false :: x) + μ (true :: x) = μ x)
    (hμroot : μ [] = 1) (n : ℕ) : rsum n μ = 1 := by
  induction n with
  | zero => exact hμroot
  | succ n ih =>
    rw [rsum_succ]
    have : (fun x => μ (false :: x) + μ (true :: x)) = μ := funext hμadd
    rw [this, ih]

/-- Pointwise chain rule for the KL divergence: the parent term plus the
conditional term equals the sum of the child terms. -/
lemma chain_pointwise (hμ0 : ∀ x, 0 ≤ μ x)
    (hμadd : ∀ x, μ (false :: x) + μ (true :: x) = μ x)
    (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ρ x) (x : List Bool) :
    μ (false :: x) * Real.log (μ (false :: x) / ρ (false :: x))
      + μ (true :: x) * Real.log (μ (true :: x) / ρ (true :: x))
    = μ x * Real.log (μ x / ρ x) + stepKL μ ρ x := by
  rcases (hμ0 x).eq_or_lt with hx0 | hx0
  · have hf := mu_child_eq_zero hμ0 hμadd hx0.symm false
    have ht := mu_child_eq_zero hμ0 hμadd hx0.symm true
    simp [stepKL, ← hx0, hf, ht]
  · have hρx : 0 < ρ x := rho_pos_of_mu_pos hc hdom hx0
    have child : ∀ b : Bool,
        μ (b :: x) * Real.log (μ (b :: x) / ρ (b :: x))
          = μ (b :: x) * Real.log (μ x / ρ x)
            + μ (b :: x) * Real.log ((μ (b :: x) / μ x) / (ρ (b :: x) / ρ x)) := by
      intro b
      rcases (hμ0 (b :: x)).eq_or_lt with hb0 | hb0
      · simp [← hb0]
      · have hρb : 0 < ρ (b :: x) := rho_pos_of_mu_pos hc hdom hb0
        rw [Real.log_div hb0.ne' hρb.ne', Real.log_div hx0.ne' hρx.ne',
          Real.log_div (div_pos hb0 hx0).ne' (div_pos hρb hρx).ne',
          Real.log_div hb0.ne' hx0.ne', Real.log_div hρb.ne' hρx.ne']
        ring
    rw [child false, child true, stepKL]
    linear_combination Real.log (μ x / ρ x) * hμadd x

/-- Chain rule for level sums: `klSum` grows by the summed one-step
conditional KL divergences. -/
lemma klSum_succ (hμ0 : ∀ x, 0 ≤ μ x)
    (hμadd : ∀ x, μ (false :: x) + μ (true :: x) = μ x)
    (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ρ x) (n : ℕ) :
    klSum μ ρ (n + 1) = klSum μ ρ n + rsum n (stepKL μ ρ) := by
  unfold klSum
  rw [rsum_succ, ← rsum_add]
  congr 1
  funext x
  exact chain_pointwise hμ0 hμadd hc hdom x

/-- Telescoping the chain rule. -/
lemma sum_stepKL_eq (hμ0 : ∀ x, 0 ≤ μ x)
    (hμadd : ∀ x, μ (false :: x) + μ (true :: x) = μ x)
    (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ρ x) (n : ℕ) :
    ∑ t ∈ Finset.range n, rsum t (stepKL μ ρ) = klSum μ ρ n - klSum μ ρ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, klSum_succ hμ0 hμadd hc hdom]
    ring

/-- Dominance bounds the KL divergence at every horizon. -/
lemma klSum_le (hμ0 : ∀ x, 0 ≤ μ x)
    (hμadd : ∀ x, μ (false :: x) + μ (true :: x) = μ x) (hμroot : μ [] = 1)
    (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ρ x) (n : ℕ) :
    klSum μ ρ n ≤ Real.log (1 / c) := by
  have hterm : ∀ x, μ x * Real.log (μ x / ρ x) ≤ μ x * Real.log (1 / c) := by
    intro x
    rcases (hμ0 x).eq_or_lt with hx0 | hx0
    · rw [← hx0]
      simp
    · have hρx : 0 < ρ x := rho_pos_of_mu_pos hc hdom hx0
      have hle : μ x / ρ x ≤ 1 / c := by
        rw [div_le_div_iff₀ hρx hc]
        linarith [hdom x]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hx0 hρx) hle) (hμ0 x)
  calc klSum μ ρ n ≤ rsum n (fun x => μ x * Real.log (1 / c)) := rsum_mono n hterm
    _ = rsum n μ * Real.log (1 / c) := rsum_mul_const n μ _
    _ = Real.log (1 / c) := by rw [rsum_mu_eq_one hμadd hμroot n, one_mul]

/-- The horizon-`0` KL divergence is nonnegative (this is where `ρ [] ≤ 1`
is needed). -/
lemma klSum_zero_nonneg (hμroot : μ [] = 1) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρroot : ρ [] ≤ 1) : 0 ≤ klSum μ ρ 0 := by
  unfold klSum
  rw [rsum_zero, hμroot, one_mul, one_div, Real.log_inv]
  have := Real.log_nonpos (hρ0 []) hρroot
  linarith

/-- **Per-step Pinsker bound**: the `μ`-weighted squared prediction error at
`x` is at most the `μ`-weighted conditional KL divergence at `x`. -/
lemma sqErr_le_stepKL (hμ0 : ∀ x, 0 ≤ μ x)
    (hμadd : ∀ x, μ (false :: x) + μ (true :: x) = μ x)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρsuper : ∀ x, ρ (false :: x) + ρ (true :: x) ≤ ρ x)
    (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ρ x) (x : List Bool) :
    sqErr μ ρ x ≤ stepKL μ ρ x := by
  rcases (hμ0 x).eq_or_lt with hx0 | hx0
  · have hf := mu_child_eq_zero hμ0 hμadd hx0.symm false
    have ht := mu_child_eq_zero hμ0 hμadd hx0.symm true
    simp [sqErr, stepKL, ← hx0, hf, ht]
  · have hρx : 0 < ρ x := rho_pos_of_mu_pos hc hdom hx0
    unfold sqErr stepKL
    set p := μ (false :: x) / μ x with hp_def
    set q := ρ (false :: x) / ρ x with hq_def
    set q' := ρ (true :: x) / ρ x with hq'_def
    have hμf_eq : μ (false :: x) = p * μ x := by
      rw [hp_def, div_mul_cancel₀ _ hx0.ne']
    have h1p : 1 - p = μ (true :: x) / μ x := by
      have hμt : μ (true :: x) = μ x - μ (false :: x) := by linarith [hμadd x]
      rw [hp_def, hμt]
      field_simp
    have hμt_eq : μ (true :: x) = (1 - p) * μ x := by
      rw [h1p, div_mul_cancel₀ _ hx0.ne']
    have hp0 : 0 ≤ p := div_nonneg (hμ0 _) hx0.le
    have hp1 : p ≤ 1 := by
      rw [hp_def, div_le_one hx0]
      linarith [hμadd x, hμ0 (true :: x)]
    have hq0 : 0 ≤ q := div_nonneg (hρ0 _) hρx.le
    have hq'0 : 0 ≤ q' := div_nonneg (hρ0 _) hρx.le
    have hsum : q + q' ≤ 1 := by
      rw [hq_def, hq'_def, ← add_div, div_le_one hρx]
      exact hρsuper x
    have hpq : 0 < p → 0 < q := by
      intro hp
      have hμf : 0 < μ (false :: x) := by
        rw [hμf_eq]
        exact mul_pos hp hx0
      exact div_pos (rho_pos_of_mu_pos hc hdom hμf) hρx
    have hpq' : p < 1 → 0 < q' := by
      intro hp
      have hμt : 0 < μ (true :: x) := by
        rw [hμt_eq]
        exact mul_pos (by linarith) hx0
      exact div_pos (rho_pos_of_mu_pos hc hdom hμt) hρx
    have key := entropy_ineq hp0 hp1 hq0 hq'0 hsum hpq hpq'
    have hmul := mul_le_mul_of_nonneg_left key hx0.le
    rw [← h1p, hμf_eq, hμt_eq]
    ring_nf at hmul ⊢
    linarith [hmul]

/-- **Finitary Solomonoff completeness bound.**

If `μ` is a probability measure on binary strings, `ρ` a semimeasure, and
`c * μ ≤ ρ` pointwise with `c > 0`, then the cumulative `μ`-expected squared
error of `ρ`'s conditional predictions over all horizons `< n` is at most
`log (1/c)`, uniformly in `n`. -/
theorem solomonoff_bound
    (hμ0 : ∀ x, 0 ≤ μ x)
    (hμadd : ∀ x, μ (false :: x) + μ (true :: x) = μ x)
    (hμroot : μ [] = 1)
    (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρsuper : ∀ x, ρ (false :: x) + ρ (true :: x) ≤ ρ x)
    (hρroot : ρ [] ≤ 1)
    (hc : 0 < c)
    (hdom : ∀ x, c * μ x ≤ ρ x) (n : ℕ) :
    ∑ t ∈ Finset.range n, rsum t (fun x =>
      μ x * ((μ (false :: x) / μ x - ρ (false :: x) / ρ x) ^ 2
           + (μ (true :: x) / μ x - ρ (true :: x) / ρ x) ^ 2))
    ≤ Real.log (1 / c) := by
  have hstep : ∀ t : ℕ, rsum t (sqErr μ ρ) ≤ rsum t (stepKL μ ρ) :=
    fun t => rsum_mono t (sqErr_le_stepKL hμ0 hμadd hρ0 hρsuper hc hdom)
  calc ∑ t ∈ Finset.range n, rsum t (fun x =>
        μ x * ((μ (false :: x) / μ x - ρ (false :: x) / ρ x) ^ 2
             + (μ (true :: x) / μ x - ρ (true :: x) / ρ x) ^ 2))
      = ∑ t ∈ Finset.range n, rsum t (sqErr μ ρ) := rfl
    _ ≤ ∑ t ∈ Finset.range n, rsum t (stepKL μ ρ) :=
        Finset.sum_le_sum fun t _ => hstep t
    _ = klSum μ ρ n - klSum μ ρ 0 := sum_stepKL_eq hμ0 hμadd hc hdom n
    _ ≤ Real.log (1 / c) - 0 := by
        have h1 := klSum_le hμ0 hμadd hμroot hc hdom n
        have h2 := klSum_zero_nonneg hμroot hρ0 hρroot
        linarith
    _ = Real.log (1 / c) := sub_zero _

/-- **Corollary for two-component mixtures**: if `ρ = w μ + (1 − w) ν` with
weight `0 < w ≤ 1` and `ν` a semimeasure, the cumulative squared prediction
error of `ρ` against `μ` is at most `log (1/w)`. -/
theorem solomonoff_bound_mixture {ν : List Bool → ℝ} {w : ℝ}
    (hμ0 : ∀ x, 0 ≤ μ x)
    (hμadd : ∀ x, μ (false :: x) + μ (true :: x) = μ x)
    (hμroot : μ [] = 1)
    (hν0 : ∀ x, 0 ≤ ν x)
    (hνsuper : ∀ x, ν (false :: x) + ν (true :: x) ≤ ν x)
    (hνroot : ν [] ≤ 1)
    (hw0 : 0 < w) (hw1 : w ≤ 1) (n : ℕ) :
    ∑ t ∈ Finset.range n, rsum t (fun x =>
      μ x * ((μ (false :: x) / μ x
              - (w * μ (false :: x) + (1 - w) * ν (false :: x))
                / (w * μ x + (1 - w) * ν x)) ^ 2
           + (μ (true :: x) / μ x
              - (w * μ (true :: x) + (1 - w) * ν (true :: x))
                / (w * μ x + (1 - w) * ν x)) ^ 2))
    ≤ Real.log (1 / w) := by
  have h1w : (0 : ℝ) ≤ 1 - w := by linarith
  exact solomonoff_bound (ρ := fun x => w * μ x + (1 - w) * ν x) (c := w) hμ0 hμadd hμroot
    (fun x => by
      show (0 : ℝ) ≤ w * μ x + (1 - w) * ν x
      have h1 := mul_nonneg hw0.le (hμ0 x)
      have h2 := mul_nonneg h1w (hν0 x)
      linarith)
    (fun x => by
      show w * μ (false :: x) + (1 - w) * ν (false :: x)
          + (w * μ (true :: x) + (1 - w) * ν (true :: x)) ≤ w * μ x + (1 - w) * ν x
      have h1 : w * (μ (false :: x) + μ (true :: x)) = w * μ x := by rw [hμadd x]
      have h2 : (1 - w) * (ν (false :: x) + ν (true :: x)) ≤ (1 - w) * ν x :=
        mul_le_mul_of_nonneg_left (hνsuper x) h1w
      ring_nf at h1 h2 ⊢
      linarith)
    (by
      show w * μ [] + (1 - w) * ν [] ≤ 1
      rw [hμroot]
      nlinarith [hνroot, hν0 ([] : List Bool)])
    hw0
    (fun x => by
      show w * μ x ≤ w * μ x + (1 - w) * ν x
      have h2 := mul_nonneg h1w (hν0 x)
      linarith)
    n

end Main

end SolomonoffBound

-- Axiom audit (checked 2026-07-21, output of `#print axioms`):
-- 'SolomonoffBound.solomonoff_bound' depends on axioms:
--   [propext, Classical.choice, Quot.sound]
-- 'SolomonoffBound.solomonoff_bound_mixture' depends on axioms:
--   [propext, Classical.choice, Quot.sound]
