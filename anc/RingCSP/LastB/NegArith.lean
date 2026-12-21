module

public import RingCSP.SpecLastB

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

theorem negArith_time (c L W B : ℝ) (hc : 0 < c) (hL : 0 ≤ L) (hW : 1 ≤ W) :
    (2 : ℝ) ^ (c * L / Real.sqrt (Real.logb 2 (2 + L / B))) * (L + 2 * W + 2) ^ c ≤
      (2 : ℝ) ^ ((2 * c * 2 ^ c) * L / Real.sqrt (Real.logb 2 (2 + L / B))) *
        (L + W + 2) ^ (2 * c * 2 ^ c) := by
  have hc1 : (1 : ℝ) ≤ 2 ^ c := Real.one_le_rpow (by norm_num) hc.le
  have hcc : c ≤ 2 * c * 2 ^ c := by nlinarith
  have hc2 : 2 * c ≤ 2 * c * 2 ^ c := by nlinarith
  have hexp : c * L / Real.sqrt (Real.logb 2 (2 + L / B)) ≤
      (2 * c * 2 ^ c) * L / Real.sqrt (Real.logb 2 (2 + L / B)) := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right hcc hL
  have h1 : (2 : ℝ) ^ (c * L / Real.sqrt (Real.logb 2 (2 + L / B))) ≤
      (2 : ℝ) ^ ((2 * c * 2 ^ c) * L / Real.sqrt (Real.logb 2 (2 + L / B))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have ha : (1 : ℝ) ≤ L + W + 2 := by linarith
  have hsq : L + 2 * W + 2 ≤ (L + W + 2) ^ 2 := by nlinarith
  have h2 : (L + 2 * W + 2) ^ c ≤ (L + W + 2) ^ (2 * c * 2 ^ c) := by
    calc (L + 2 * W + 2) ^ c ≤ ((L + W + 2) ^ 2) ^ c :=
          Real.rpow_le_rpow (by linarith) hsq hc.le
      _ = (L + W + 2) ^ (2 * c) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num
      _ ≤ (L + W + 2) ^ (2 * c * 2 ^ c) :=
          Real.rpow_le_rpow_of_exponent_le ha hc2
  exact mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by norm_num) _)

theorem negArith_space (c L W : ℝ) (hc : 0 < c) (hL : 0 ≤ L) (hW : 1 ≤ W) :
    c * (L + 1) ^ c * (Real.logb 2 (2 * W + 2)) ^ c ≤
      (2 * c * 2 ^ c) * (L + 1) ^ (2 * c * 2 ^ c) * (Real.logb 2 (W + 2)) ^ (2 * c * 2 ^ c) := by
  have hc1 : (1 : ℝ) ≤ 2 ^ c := Real.one_le_rpow (by norm_num) hc.le
  have hcc : c ≤ 2 * c * 2 ^ c := by nlinarith
  have hc2 : c * 2 ^ c ≤ 2 * c * 2 ^ c := by
    have hpos : 0 ≤ c * 2 ^ c := mul_nonneg hc.le (by positivity)
    nlinarith
  have hm1 : (1 : ℝ) ≤ Real.logb 2 (W + 2) := by
    have h := (Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) (by linarith)).mpr
      (show (2 : ℝ) ≤ W + 2 by linarith)
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  have hm0 : 0 ≤ Real.logb 2 (W + 2) := by linarith
  have hl0 : 0 ≤ Real.logb 2 (2 * W + 2) := Real.logb_nonneg (by norm_num) (by linarith)
  have hlm : Real.logb 2 (2 * W + 2) ≤ 2 * Real.logb 2 (W + 2) := by
    have h := (Real.logb_le_logb (b := 2) (by norm_num) (by linarith)
      (by nlinarith : (0 : ℝ) < (W + 2) ^ 2)).mpr (show 2 * W + 2 ≤ (W + 2) ^ 2 by nlinarith)
    rw [Real.logb_pow] at h
    push_cast at h
    linarith
  have hA : Real.logb 2 (2 * W + 2) ^ c ≤ 2 ^ c * Real.logb 2 (W + 2) ^ (2 * c * 2 ^ c) := by
    calc Real.logb 2 (2 * W + 2) ^ c ≤ (2 * Real.logb 2 (W + 2)) ^ c :=
          Real.rpow_le_rpow hl0 hlm hc.le
      _ = 2 ^ c * Real.logb 2 (W + 2) ^ c := Real.mul_rpow (by norm_num) hm0
      _ ≤ 2 ^ c * Real.logb 2 (W + 2) ^ (2 * c * 2 ^ c) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 hcc)
            (by positivity)
  have hB : (L + 1) ^ c ≤ (L + 1) ^ (2 * c * 2 ^ c) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hcc
  have hMnn : 0 ≤ Real.logb 2 (W + 2) ^ (2 * c * 2 ^ c) := Real.rpow_nonneg hm0 _
  have hAnn : 0 ≤ (L + 1) ^ c := Real.rpow_nonneg (by linarith) _
  have hb0 : 0 ≤ 2 * c * 2 ^ c := mul_nonneg (mul_nonneg (by norm_num) hc.le) (by positivity)
  have hprod : (c * 2 ^ c) * (L + 1) ^ c ≤ (2 * c * 2 ^ c) * (L + 1) ^ (2 * c * 2 ^ c) :=
    mul_le_mul hc2 hB hAnn hb0
  calc c * (L + 1) ^ c * Real.logb 2 (2 * W + 2) ^ c
      ≤ c * (L + 1) ^ c * (2 ^ c * Real.logb 2 (W + 2) ^ (2 * c * 2 ^ c)) :=
        mul_le_mul_of_nonneg_left hA (mul_nonneg hc.le hAnn)
    _ = ((c * 2 ^ c) * (L + 1) ^ c) * Real.logb 2 (W + 2) ^ (2 * c * 2 ^ c) := by ring
    _ ≤ ((2 * c * 2 ^ c) * (L + 1) ^ (2 * c * 2 ^ c)) * Real.logb 2 (W + 2) ^ (2 * c * 2 ^ c) :=
        mul_le_mul_of_nonneg_right hprod hMnn
    _ = (2 * c * 2 ^ c) * (L + 1) ^ (2 * c * 2 ^ c) * Real.logb 2 (W + 2) ^ (2 * c * 2 ^ c) := by
        ring

end RingCSP.LastB
