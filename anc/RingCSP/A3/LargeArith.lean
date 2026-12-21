module

public import RingCSP.A3.A3Defs

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

theorem large_arith (c₀ a c N L B : ℝ) (hc₀ : 0 < c₀) (ha : 1 ≤ a) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hN : 2 ≤ N) (hB : 0 < B) (hL0 : 0 ≤ L) (hL : L ≤ a * N) (hBN : B ≤ N ^ (1 - c)) :
    c₀ * L / Real.sqrt (Real.logb 2 (2 + L / B)) ≤
      c₀ * Real.sqrt 2 * a * N / Real.sqrt (c * Real.logb 2 N) := by
  have hN0 : 0 < N := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = c / 2 * Real.logb 2 N := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = N ^ (c / 2) := ⟨_, rfl⟩
  have hs_pos : 0 < s := by
    rw [hs]
    exact mul_pos (by linarith) (Real.logb_pos one_lt_two (by linarith))
  have hq_pos : 0 < q := by
    rw [hq]
    exact Real.rpow_pos_of_pos hN0 _
  have hlogq : Real.log q = s * Real.log 2 := by
    rw [hq, Real.log_rpow hN0, hs, Real.logb]
    field_simp
  have hq_exp : Real.exp (s * Real.log 2) = q := by
    rw [← hlogq, Real.exp_log hq_pos]
  have hq_ge : 1 + s * Real.log 2 ≤ q := by
    have h := Real.add_one_le_exp (s * Real.log 2)
    rw [hq_exp] at h
    linarith
  have hq_ge' : 1 + s / 2 ≤ q := by
    nlinarith [mul_le_mul_of_nonneg_left hlog2_half.le hs_pos.le]
  have hsq : s ≤ q ^ 2 := by
    nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 1 + s / 2) hq_ge', sq_nonneg s]
  have hlogbq : Real.logb 2 q = s := by
    rw [Real.logb, hlogq]
    field_simp
  -- the square root of the denominator of the target
  have hY : c * Real.logb 2 N = 2 * s := by
    rw [hs]; ring
  rw [hY, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt_s_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hD1 : 1 ≤ Real.logb 2 (2 + L / B) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by have := div_nonneg hL0 hB.le; linarith),
      Real.rpow_one]
    have := div_nonneg hL0 hB.le
    linarith
  have hsqrtD1 : 1 ≤ Real.sqrt (Real.logb 2 (2 + L / B)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hD1
  have hkey : N ^ (1 - c) * q = N ^ (1 - c / 2) := by
    rw [hq, ← Real.rpow_add hN0]
    congr 1
    ring
  have hkey2 : N ^ (1 - c / 2) = N / q := by
    rw [hq, Real.rpow_sub hN0, Real.rpow_one]
  rcases le_or_gt L (N ^ (1 - c / 2)) with h1 | h1
  · -- case 1: small L, the left side is at most c₀ L
    have hLq : L * q ≤ N := by
      rw [hkey2] at h1
      exact (le_div_iff₀ hq_pos).mp h1
    have hsq' : Real.sqrt s ≤ q := Real.sqrt_le_iff.mpr ⟨hq_pos.le, hsq⟩
    calc c₀ * L / Real.sqrt (Real.logb 2 (2 + L / B))
        ≤ c₀ * L / 1 := div_le_div_of_nonneg_left (mul_nonneg hc₀.le hL0) one_pos hsqrtD1
      _ = c₀ * L := by ring
      _ ≤ c₀ * Real.sqrt 2 * a * N / (Real.sqrt 2 * Real.sqrt s) := by
          rw [le_div_iff₀ (mul_pos hsqrt2_pos hsqrt_s_pos)]
          have e1 : L * Real.sqrt s ≤ L * q := mul_le_mul_of_nonneg_left hsq' hL0
          have e2 : 0 ≤ c₀ * Real.sqrt 2 := mul_nonneg hc₀.le hsqrt2_pos.le
          have e3 : c₀ * Real.sqrt 2 * (L * q) ≤ c₀ * Real.sqrt 2 * N :=
            mul_le_mul_of_nonneg_left hLq e2
          have e4 : c₀ * Real.sqrt 2 * N ≤ c₀ * Real.sqrt 2 * a * N := by
            have : 0 ≤ c₀ * Real.sqrt 2 * N := mul_nonneg e2 hN0.le
            nlinarith [mul_le_mul_of_nonneg_left ha this]
          nlinarith [mul_le_mul_of_nonneg_left e1 e2]
  · -- case 2: large L, the logarithm of the denominator is at least s
    have hqB : q * B ≤ L := by
      have h2 : q * B ≤ q * N ^ (1 - c) := mul_le_mul_of_nonneg_left hBN hq_pos.le
      have h3 : q * N ^ (1 - c) = N ^ (1 - c / 2) := by rw [← hkey]; ring
      rw [h3, hkey2] at h2
      rw [hkey2] at h1
      have : N / q ≤ L := h1.le
      linarith
    have hqBdiv : q ≤ L / B := (le_div_iff₀ hB).mpr hqB
    have hDs : s ≤ Real.logb 2 (2 + L / B) := by
      rw [← hlogbq]
      exact Real.logb_le_logb_of_le one_lt_two hq_pos (by linarith)
    have hsqrtDs : Real.sqrt s ≤ Real.sqrt (Real.logb 2 (2 + L / B)) := Real.sqrt_le_sqrt hDs
    calc c₀ * L / Real.sqrt (Real.logb 2 (2 + L / B))
        ≤ c₀ * L / Real.sqrt s :=
          div_le_div_of_nonneg_left (mul_nonneg hc₀.le hL0) hsqrt_s_pos hsqrtDs
      _ ≤ c₀ * Real.sqrt 2 * a * N / (Real.sqrt 2 * Real.sqrt s) := by
          rw [div_le_div_iff₀ hsqrt_s_pos (mul_pos hsqrt2_pos hsqrt_s_pos)]
          have e2 : 0 ≤ c₀ * Real.sqrt 2 * Real.sqrt s :=
            mul_nonneg (mul_nonneg hc₀.le hsqrt2_pos.le) hsqrt_s_pos.le
          have e3 := mul_le_mul_of_nonneg_right hL e2
          nlinarith [e3]

end RingCSP.A3
