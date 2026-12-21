module

public import RingCSP.SpecLastB

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

theorem sos_eps_identity (C : ℝ) (hC : 1 ≤ C) (lam : ℕ) (hlam : 1 ≤ lam) :
    2 * (C * (2 : ℝ) ^ (Real.sqrt 2 * lam) * ((lam : ℝ) + 2) ^ (1 + 2 * Real.sqrt 2)) =
      ((2 ^ lam : ℕ) : ℝ) ^ (Real.sqrt 2 + epsSos C lam) := by
  have hlam0 : (0 : ℝ) < lam := by exact_mod_cast (show 0 < lam by omega)
  have hA : (0 : ℝ) < (lam : ℝ) + 2 := by positivity
  have hpos2C : (0 : ℝ) < 2 * C := by linarith
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hcast : ((2 ^ lam : ℕ) : ℝ) = (2 : ℝ) ^ (lam : ℝ) := by
    rw [Real.rpow_natCast]
    norm_num
  have hL1 : (2 : ℝ) ^ (Real.logb 2 ((lam : ℝ) + 2)) = (lam : ℝ) + 2 :=
    Real.rpow_logb h2 (by norm_num) hA
  have hL2 : (2 : ℝ) ^ (Real.logb 2 (2 * C)) = 2 * C :=
    Real.rpow_logb h2 (by norm_num) hpos2C
  have hE : (lam : ℝ) * epsSos C lam =
      (1 + 2 * Real.sqrt 2) * Real.logb 2 ((lam : ℝ) + 2) + Real.logb 2 (2 * C) := by
    unfold epsSos
    field_simp
  have hmul : (lam : ℝ) * (Real.sqrt 2 + epsSos C lam) =
      Real.sqrt 2 * lam + (Real.logb 2 ((lam : ℝ) + 2) * (1 + 2 * Real.sqrt 2) +
        Real.logb 2 (2 * C)) := by
    rw [mul_add, hE]
    ring
  have hpow : (2 : ℝ) ^ (Real.logb 2 ((lam : ℝ) + 2) * (1 + 2 * Real.sqrt 2)) =
      ((lam : ℝ) + 2) ^ (1 + 2 * Real.sqrt 2) := by
    rw [Real.rpow_mul (le_of_lt h2), hL1]
  rw [hcast, ← Real.rpow_mul (le_of_lt h2), hmul, Real.rpow_add h2, Real.rpow_add h2, hpow, hL2]
  ring

theorem remSosEpsAsymp : RemSosEpsAsymp := by
  intro C hC
  refine ⟨(1 + 2 * Real.sqrt 2) * Real.logb 2 3 + Real.logb 2 (2 * C), fun lam hlam => ?_⟩
  have hlam0 : (0 : ℝ) < lam := by exact_mod_cast (show 0 < lam by omega)
  have hlam1 : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hc : (0 : ℝ) ≤ 1 + 2 * Real.sqrt 2 := by positivity
  have hD0 : 0 ≤ Real.logb 2 ((lam : ℝ) + 2) - Real.logb 2 lam := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hlam0 (by linarith : (lam : ℝ) ≤ (lam : ℝ) + 2)
    linarith
  have hD1 : Real.logb 2 ((lam : ℝ) + 2) - Real.logb 2 lam ≤ Real.logb 2 3 := by
    have h3 : Real.logb 2 ((lam : ℝ) + 2) ≤ Real.logb 2 (3 * lam) :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) (by linarith)
    rw [Real.logb_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hlam0)] at h3
    linarith
  have hB0 : 0 ≤ Real.logb 2 (2 * C) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hE : epsSos C lam - (1 + 2 * Real.sqrt 2) * Real.logb 2 lam / lam =
      ((1 + 2 * Real.sqrt 2) * (Real.logb 2 ((lam : ℝ) + 2) - Real.logb 2 lam) +
        Real.logb 2 (2 * C)) / lam := by
    unfold epsSos
    ring
  rw [hE, abs_of_nonneg (div_nonneg (add_nonneg (mul_nonneg hc hD0) hB0) hlam0.le)]
  have hNK : (1 + 2 * Real.sqrt 2) * (Real.logb 2 ((lam : ℝ) + 2) - Real.logb 2 lam) +
      Real.logb 2 (2 * C) ≤ (1 + 2 * Real.sqrt 2) * Real.logb 2 3 + Real.logb 2 (2 * C) := by
    have := mul_le_mul_of_nonneg_left hD1 hc
    linarith
  exact div_le_div_of_nonneg_right hNK hlam0.le

end RingCSP.LastB
