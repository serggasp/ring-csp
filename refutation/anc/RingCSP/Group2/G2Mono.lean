module

public import RingCSP.Group2.G2Defs

@[expose] public section

namespace RingCSP.Group2

/-- `log₂(2 + x) ≥ 1` for `x ≥ 0`. -/
theorem one_le_logb_two_add {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.logb 2 (2 + x) := by
  have h : Real.logb 2 2 ≤ Real.logb 2 (2 + x) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  rwa [Real.logb_self_eq_one (by norm_num)] at h

theorem logb_two_add_mul_le {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) :
    Real.logb 2 (2 + t * u) ≤ t ^ 2 * Real.logb 2 (2 + u) := by
  have ht0 : 0 < t := by linarith
  have h2u : 0 < 2 + u := by linarith
  have h1 : Real.logb 2 (2 + t * u) ≤ Real.logb 2 (t * (2 + u)) :=
    Real.logb_le_logb_of_le (by norm_num) (by nlinarith) (by nlinarith)
  rw [Real.logb_mul ht0.ne' h2u.ne'] at h1
  have hlog2 : (1:ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
  have hlogt : Real.logb 2 t ≤ 2 * (t - 1) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have hL := one_le_logb_two_add hu
  have hsq : 0 ≤ t ^ 2 - 1 := by nlinarith
  have : (t ^ 2 - 1) * 1 ≤ (t ^ 2 - 1) * Real.logb 2 (2 + u) :=
    mul_le_mul_of_nonneg_left hL hsq
  nlinarith

theorem rate_nonneg {L B : ℝ} (hL : 0 ≤ L) (hB : 0 < B) : 0 ≤ rate L B := by
  have _ := hB
  unfold rate
  exact div_nonneg hL (Real.sqrt_nonneg _)

theorem rate_mono_L {L L' B : ℝ} (hL : 0 ≤ L) (hLL' : L ≤ L') (hB : 0 < B) :
    rate L B ≤ rate L' B := by
  rcases hL.eq_or_lt with h0 | hpos
  · subst h0
    have : rate 0 B = 0 := by simp [rate]
    rw [this]; exact rate_nonneg (by linarith) hB
  · set t := L' / L with ht
    have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hpos]; linarith
    have hL' : L' = t * L := by rw [ht]; field_simp
    set u := L / B with hu
    have hu0 : 0 ≤ u := div_nonneg hL hB.le
    have hLu := one_le_logb_two_add hu0
    have hs : 0 < Real.sqrt (Real.logb 2 (2 + u)) := Real.sqrt_pos.mpr (by linarith)
    have hL'B : L' / B = t * u := by rw [hL', hu]; ring
    have hs'1 := one_le_logb_two_add (show 0 ≤ t * u by positivity)
    have hs' : 0 < Real.sqrt (Real.logb 2 (2 + t * u)) := Real.sqrt_pos.mpr (by linarith)
    have hle : Real.sqrt (Real.logb 2 (2 + t * u)) ≤ t * Real.sqrt (Real.logb 2 (2 + u)) := by
      calc Real.sqrt (Real.logb 2 (2 + t * u)) ≤ Real.sqrt (t ^ 2 * Real.logb 2 (2 + u)) :=
            Real.sqrt_le_sqrt (logb_two_add_mul_le ht1 hu0)
        _ = t * Real.sqrt (Real.logb 2 (2 + u)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
    unfold rate
    rw [← hu, hL'B]
    have heq : L / Real.sqrt (Real.logb 2 (2 + u)) =
        L' / (t * Real.sqrt (Real.logb 2 (2 + u))) := by
      rw [hL']; field_simp
    rw [heq]
    exact div_le_div_of_nonneg_left (by linarith) hs' hle

theorem rate_mono_B {L B B' : ℝ} (hL : 0 ≤ L) (hB : 0 < B) (hBB' : B ≤ B') :
    rate L B ≤ rate L B' := by
  have hB' : 0 < B' := lt_of_lt_of_le hB hBB'
  have h1 : L / B' ≤ L / B := div_le_div_of_nonneg_left hL hB hBB'
  have h2 := one_le_logb_two_add (div_nonneg hL hB'.le)
  have h3 : 0 ≤ L / B' := div_nonneg hL hB'.le
  unfold rate
  apply div_le_div_of_nonneg_left hL (Real.sqrt_pos.mpr (by linarith))
  apply Real.sqrt_le_sqrt
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

theorem rate_mul_le {k L B : ℝ} (hk : 1 ≤ k) (hL : 0 ≤ L) (hB : 0 < B) :
    rate (k * L) B ≤ k * rate L B := by
  have hu0 : 0 ≤ L / B := div_nonneg hL hB.le
  have h1 : L / B ≤ k * L / B := by
    rw [mul_div_assoc]; nlinarith
  have h2 := one_le_logb_two_add hu0
  unfold rate
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply div_le_div_of_nonneg_left hL (Real.sqrt_pos.mpr (by linarith))
  apply Real.sqrt_le_sqrt
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- `rate (k B) B = k B / √(log₂(2 + k))`. -/
theorem rate_mul_self (k : ℝ) {B : ℝ} (hB : B ≠ 0) :
    rate (k * B) B = k * B / Real.sqrt (Real.logb 2 (2 + k)) := by
  unfold rate
  rw [mul_div_cancel_right₀ k hB]

/-- The exponent step: `2^{c x} ≤ 2^{c y}` for `c ≥ 0`, `x ≤ y`. -/
theorem two_rpow_mul_le {c x y : ℝ} (hc : 0 ≤ c) (hxy : x ≤ y) :
    (2 : ℝ) ^ (c * x) ≤ (2 : ℝ) ^ (c * y) := by
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hxy hc)

end RingCSP.Group2
