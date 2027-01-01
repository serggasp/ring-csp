module

public import RingCSP.Rcsp.SqrtDefs

@[expose] public section

namespace RingCSP.Rcsp

private lemma sqrtPhi_log_two_ge : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  norm_num at h ⊢
  linarith

private lemma sqrtPhi_log_two_lt : Real.log 2 < 1 := by
  have h := Real.log_two_lt_d9
  norm_num at h ⊢
  linarith

private lemma sqrtPhi_log_three_le : Real.log 3 ≤ 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  linarith

private lemma sqrtPhi_log_le_two_sqrt {lam : ℝ} (h : 1 ≤ lam) :
    Real.log (lam + 2) ≤ 2 * Real.sqrt lam := by
  have hl : 0 < lam := by linarith
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hl
  have h1 : Real.log (lam + 2) ≤ Real.log (3 * lam) :=
    Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log (3 * lam) = Real.log 3 + Real.log lam :=
    Real.log_mul (by norm_num) hl.ne'
  have h3 : Real.log lam = 2 * Real.log (Real.sqrt lam) := by
    rw [Real.log_sqrt hl.le]
    ring
  have h4 : Real.log (Real.sqrt lam) ≤ Real.sqrt lam - 1 :=
    Real.log_le_sub_one_of_pos hs
  linarith [sqrtPhi_log_three_le]

private lemma sqrtPhi_logb_le_three_sqrt {lam : ℝ} (h : 1 ≤ lam) :
    Real.logb 2 (lam + 2) ≤ 3 * Real.sqrt lam := by
  have hs : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg lam
  unfold Real.logb
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  nlinarith [sqrtPhi_log_le_two_sqrt h, mul_le_mul_of_nonneg_left sqrtPhi_log_two_ge hs]

private lemma sqrtPhi_one_le_logb {lam : ℝ} (h : 1 ≤ lam) : 1 ≤ Real.logb 2 (lam + 2) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
  linarith

private lemma sqrtPhi_one_le_sqrt {lam : ℝ} (h : 1 ≤ lam) : 1 ≤ Real.sqrt lam := by
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_one] at this

private lemma sqrtPhi_log_key (s : ℝ) (hs : 1 ≤ s) :
    Real.log (2 * (s * s)) ≤ s * Real.log (s * s + 2) := by
  have hs0 : 0 < s := by linarith
  have h1 : Real.log (2 * (s * s)) = Real.log 2 + 2 * Real.log s := by
    rw [Real.log_mul (by norm_num) (mul_pos hs0 hs0).ne', Real.log_mul hs0.ne' hs0.ne']
    ring
  have h2 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs0
  have h3 : s - 1 ≤ s * Real.log s := by
    have h := Real.one_sub_inv_le_log_of_pos hs0
    have h' := mul_le_mul_of_nonneg_left h hs0.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hs0.ne'] at h'
    linarith
  have h4 : 1 < Real.log (11 / 4) := by
    have he := Real.exp_one_lt_d9
    have he' : Real.exp 1 < 11 / 4 := by
      norm_num at he ⊢
      linarith
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact he'
  have h5 : Real.log (11 / 4 * s) ≤ Real.log (s * s + 2) :=
    Real.log_le_log (mul_pos (by norm_num) hs0) (by nlinarith [sq_nonneg (s - 11 / 8)])
  have h6 : Real.log (11 / 4 * s) = Real.log (11 / 4) + Real.log s :=
    Real.log_mul (by norm_num) hs0.ne'
  have h7 : 1 + Real.log s ≤ Real.log (s * s + 2) := by linarith
  have h8 := mul_le_mul_of_nonneg_left h7 hs0.le
  rw [h1]
  nlinarith [sqrtPhi_log_two_lt]

theorem phi_nonneg {lam : ℝ} (h : 0 ≤ lam) : 0 ≤ phi lam := by
  unfold phi
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.logb_nonneg (by norm_num) (by linarith))

theorem one_le_phi {lam : ℝ} (h : 1 ≤ lam) : 1 ≤ phi lam := by
  unfold phi
  exact one_le_mul_of_one_le_of_one_le (sqrtPhi_one_le_sqrt h) (sqrtPhi_one_le_logb h)

theorem phi_le_three_mul {lam : ℝ} (h : 1 ≤ lam) : phi lam ≤ 3 * lam := by
  unfold phi
  have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt (by linarith)
  calc Real.sqrt lam * Real.logb 2 (lam + 2)
      ≤ Real.sqrt lam * (3 * Real.sqrt lam) :=
        mul_le_mul_of_nonneg_left (sqrtPhi_logb_le_three_sqrt h) (Real.sqrt_nonneg _)
    _ = 3 * lam := by nlinarith [hsq]

theorem phi_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : phi a ≤ phi b := by
  unfold phi
  have hsq : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hlog : Real.logb 2 (a + 2) ≤ Real.logb 2 (b + 2) :=
    (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).mpr (by linarith)
  exact mul_le_mul hsq hlog (Real.logb_nonneg (by norm_num) (by linarith))
    (Real.sqrt_nonneg b)

theorem logb_two_mul_le_phi {lam : ℝ} (h : 1 ≤ lam) : Real.logb 2 (2 * lam) ≤ phi lam := by
  unfold phi
  have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt (by linarith)
  have key := sqrtPhi_log_key (Real.sqrt lam) (sqrtPhi_one_le_sqrt h)
  rw [hsq] at key
  unfold Real.logb
  rw [show Real.sqrt lam * (Real.log (lam + 2) / Real.log 2)
      = Real.sqrt lam * Real.log (lam + 2) / Real.log 2 by ring]
  apply div_le_div_of_nonneg_right key
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

theorem phi_mul_le {c lam : ℝ} (hc : 1 ≤ c) (h : 1 ≤ lam) :
    phi (c * lam) ≤ Real.sqrt c * (1 + Real.logb 2 c) * phi lam := by
  unfold phi
  rw [Real.sqrt_mul (by linarith : (0 : ℝ) ≤ c) lam]
  have hL : 1 ≤ Real.logb 2 (lam + 2) := sqrtPhi_one_le_logb h
  have hc0 : 0 ≤ Real.logb 2 c := Real.logb_nonneg (by norm_num) hc
  have hX : Real.logb 2 (c * lam + 2) ≤ Real.logb 2 c + Real.logb 2 (lam + 2) := by
    have h1 : Real.logb 2 (c * lam + 2) ≤ Real.logb 2 (c * (lam + 2)) :=
      (Real.logb_le_logb (by norm_num) (by nlinarith) (by nlinarith)).mpr (by nlinarith)
    rw [Real.logb_mul (by linarith : (0 : ℝ) < c).ne' (by linarith : (0 : ℝ) < lam + 2).ne'] at h1
    linarith
  have hY : Real.logb 2 (c * lam + 2) ≤ (1 + Real.logb 2 c) * Real.logb 2 (lam + 2) := by
    nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hL)]
  have hA : 0 ≤ Real.sqrt c * Real.sqrt lam := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hm := mul_le_mul_of_nonneg_left hY hA
  have e : Real.sqrt c * Real.sqrt lam * ((1 + Real.logb 2 c) * Real.logb 2 (lam + 2))
      = Real.sqrt c * (1 + Real.logb 2 c) * (Real.sqrt lam * Real.logb 2 (lam + 2)) := by ring
  linarith

end RingCSP.Rcsp
