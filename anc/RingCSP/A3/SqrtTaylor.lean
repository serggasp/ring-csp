module

public import RingCSP.A3.A3Defs

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

/-- Auxiliary polynomial inequality: `1 - u/2 - u²/8 - u³/8 ≤ √(1-u)` on `[0, 1/2]`. -/
private theorem sqrtTaylor_aux (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    1 - u / 2 - u ^ 2 / 8 - u ^ 3 / 8 ≤ Real.sqrt (1 - u) := by
  have hb : 0 ≤ 1 / 8 - 9 * u / 64 - u ^ 2 / 32 - u ^ 3 / 64 := by
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 / 2 - u),
      mul_nonneg (mul_nonneg h0 h0) (by linarith : (0 : ℝ) ≤ 1 / 2 - u)]
  have hsq : (1 - u / 2 - u ^ 2 / 8 - u ^ 3 / 8) ^ 2 ≤ 1 - u := by
    nlinarith [mul_nonneg (pow_nonneg h0 3) hb]
  calc 1 - u / 2 - u ^ 2 / 8 - u ^ 3 / 8 ≤ |1 - u / 2 - u ^ 2 / 8 - u ^ 3 / 8| := le_abs_self _
    _ = Real.sqrt ((1 - u / 2 - u ^ 2 / 8 - u ^ 3 / 8) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (1 - u) := Real.sqrt_le_sqrt hsq

theorem sqrt_sub_ge (n k : ℝ) (hn : 0 < n) (hk0 : 0 ≤ k) (hk : 2 * k ≤ n) :
    Real.sqrt n - k / (2 * Real.sqrt n) - k ^ 2 / (8 * n * Real.sqrt n) -
      k ^ 3 / (8 * n ^ 2 * Real.sqrt n) ≤ Real.sqrt (n - k) := by
  obtain ⟨r, hr_pos, hn'⟩ : ∃ r : ℝ, 0 < r ∧ n = r ^ 2 :=
    ⟨Real.sqrt n, Real.sqrt_pos.mpr hn, (Real.sq_sqrt hn.le).symm⟩
  have hsqrt_n : Real.sqrt n = r := by
    rw [hn', Real.sqrt_sq hr_pos.le]
  rw [hsqrt_n]
  subst hn'
  have hrk : r ^ 2 - k = r ^ 2 * (1 - k / r ^ 2) := by
    field_simp
  rw [hrk, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le]
  have hL : r - k / (2 * r) - k ^ 2 / (8 * r ^ 2 * r) - k ^ 3 / (8 * (r ^ 2) ^ 2 * r) =
      r * (1 - (k / r ^ 2) / 2 - (k / r ^ 2) ^ 2 / 8 - (k / r ^ 2) ^ 3 / 8) := by
    field_simp
  rw [hL]
  have hu0 : 0 ≤ k / r ^ 2 := div_nonneg hk0 (sq_nonneg r)
  have hu1 : k / r ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact mul_le_mul_of_nonneg_left (sqrtTaylor_aux _ hu0 hu1) hr_pos.le

theorem ratio_sq_ge (n k : ℝ) (hn : 0 ≤ n) (hk0 : 0 ≤ k) (hk : k ≤ n) :
    1 + 2 * k / (n + 2) ≤ ((n + 2) / (n - k + 2)) ^ 2 := by
  have hm : 0 < n + 2 := by linarith
  have hj : 0 < n - k + 2 := by linarith
  rw [div_pow, show 1 + 2 * k / (n + 2) = (n + 2 + 2 * k) / (n + 2) by
    field_simp]
  rw [div_le_div_iff₀ hm (pow_pos hj 2)]
  nlinarith [mul_nonneg (sq_nonneg k) (by linarith : (0 : ℝ) ≤ (n + 2) + 2 * (n - k + 2))]

end RingCSP.A3
