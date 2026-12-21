module

public import RingCSP.Rcsp.GenDefs

@[expose] public section

namespace RingCSP.Rcsp

theorem Kseq_ge (j : ℕ) : 256 ^ (j + 1) ≤ Kseq j := by
  induction j with
  | zero => simp [Kseq]
  | succ j ih =>
    rw [Kseq]
    calc 256 ^ (j + 1 + 1) ≤ (256 ^ (j + 1)) ^ 12 := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ Kseq j ^ 12 := Nat.pow_le_pow_left ih 12

set_option exponentiation.threshold 4000 in
private lemma logb_two_twelve_lt : Real.logb 2 12 < 3586 / 1000 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  apply lt_of_pow_lt_pow_left₀ 1000 (by positivity)
  have h : ((2:ℝ) ^ ((3586:ℝ) / 1000)) ^ (1000:ℕ) = (2:ℝ) ^ (3586:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h, show (3586:ℝ) = ((3586:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have h12 : (12:ℕ) ^ 1000 < 2 ^ 3586 := by norm_num
  exact_mod_cast h12

private lemma rho_lt : rho < 0.94825 := by
  have h := logb_two_twelve_lt
  unfold rho
  norm_num
  linarith

private lemma rho_pos : 0 < rho := by
  have h : 0 < Real.logb 2 12 := Real.logb_pos (by norm_num) (by norm_num)
  unfold rho
  linarith

private lemma Kseq_pos_real (j : ℕ) : (0:ℝ) < (Kseq j : ℝ) := by
  have h := Kseq_ge j
  have h0 : (0:ℕ) < Kseq j := lt_of_lt_of_le (by positivity) h
  exact_mod_cast h0

theorem eseq_pos (j : ℕ) : 0 < eseq j := by
  induction j with
  | zero => norm_num [eseq]
  | succ j ih =>
    rw [eseq]
    exact add_pos (mul_pos (add_pos rho_pos (div_pos (by norm_num) (Kseq_pos_real j))) ih)
      (div_pos one_pos (Kseq_pos_real j))

/-- One step of the main estimate, for real parameters. -/
private lemma eseq_step_real (j : ℕ) (e k : ℝ) (hk : (256:ℝ) ^ (j + 1) ≤ k)
    (hk2 : (256:ℝ) ^ 2 ≤ k) (he0 : 0 ≤ e) (he : e ≤ 0.51 * 0.96 ^ j) :
    (rho + 3 / k) * e + 1 / k ≤ 0.51 * 0.96 ^ (j + 1) := by
  have hk2' : (65536:ℝ) ≤ k := by norm_num at hk2; linarith
  have hkpos : (0:ℝ) < k := by linarith
  have h3 : 3 / k ≤ 1 / 10000 := by
    rw [div_le_iff₀ hkpos]
    linarith
  have hA : rho + 3 / k ≤ 0.94925 := by
    linarith [rho_lt]
  have hkinv : 1 / k ≤ 0.96 ^ j * (1 / 256) := by
    calc 1 / k ≤ 1 / (256:ℝ) ^ (j + 1) := one_div_le_one_div_of_le (by positivity) hk
      _ = (1 / 256) ^ j * (1 / 256) := by rw [pow_succ, one_div_pow]; ring
      _ ≤ 0.96 ^ j * (1 / 256) := by
          gcongr
          norm_num
  have hy : 0 ≤ (0.96:ℝ) ^ j := by positivity
  have h1 : (rho + 3 / k) * e ≤ 0.94925 * e := mul_le_mul_of_nonneg_right hA he0
  have h2 : 0.94925 * e ≤ 0.94925 * (0.51 * 0.96 ^ j) :=
    mul_le_mul_of_nonneg_left he (by norm_num)
  rw [pow_succ]
  nlinarith [h1, h2, hkinv, hy]

private lemma eseq_succ_le (j : ℕ) : eseq (j + 1) ≤ 0.51 * 0.96 ^ (j + 1) := by
  induction j with
  | zero =>
    have hr := rho_lt
    have hr0 := rho_pos
    simp only [eseq, Kseq]
    norm_num
    nlinarith [hr, hr0]
  | succ j ih =>
    rw [eseq]
    have hk : (256:ℝ) ^ (j + 1 + 1) ≤ (Kseq (j + 1) : ℝ) := by
      exact_mod_cast Kseq_ge (j + 1)
    have hk2 : (256:ℝ) ^ 2 ≤ (256:ℝ) ^ (j + 1 + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact eseq_step_real (j + 1) (eseq (j + 1)) (Kseq (j + 1) : ℝ) hk
      (le_trans hk2 hk) (eseq_pos (j + 1)).le ih

theorem eseq_le (j : ℕ) : eseq j ≤ 0.51 * 0.96 ^ j := by
  cases j with
  | zero => norm_num [eseq]
  | succ j => exact eseq_succ_le j

theorem eseq_le_one (j : ℕ) : eseq j ≤ 1 := by
  have h := pow_le_one₀ (n := j) (by norm_num : (0:ℝ) ≤ 0.96) (by norm_num : (0.96:ℝ) ≤ 1)
  have := eseq_le j
  linarith

theorem one_le_kseq (j : ℕ) : 1 ≤ kseq j := by
  induction j with
  | zero => norm_num [kseq]
  | succ j ih =>
    rw [kseq]
    exact one_le_mul_of_one_le_of_one_le ih (Real.one_le_rpow (by norm_num) (by positivity))

theorem kseq_le (j : ℕ) : kseq j ≤ (2 : ℝ) ^ (3 * ((Kseq j : ℕ) : ℝ) ^ 2) := by
  induction j with
  | zero =>
    have h8 : (8:ℝ) = (2:ℝ) ^ (3:ℝ) := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hK : (256:ℝ) = ((Kseq 0 : ℕ) : ℝ) := by simp [Kseq]
    rw [show kseq 0 = 8 by simp [kseq], h8, ← hK]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num
  | succ j ih =>
    have hK256 : (256:ℝ) ≤ ((Kseq j : ℕ) : ℝ) := by
      have h1 : (256:ℝ) ≤ (256:ℝ) ^ (j + 1) := le_self_pow₀ (by norm_num) (by omega)
      have h2 : (256:ℝ) ^ (j + 1) ≤ ((Kseq j : ℕ) : ℝ) := by exact_mod_cast Kseq_ge j
      linarith
    have hKs : ((Kseq (j + 1) : ℕ) : ℝ) = ((Kseq j : ℕ) : ℝ) ^ 12 := by
      rw [Kseq]
      push_cast
      ring
    have key : 3 * ((Kseq j : ℕ) : ℝ) ^ 2 ≤ ((Kseq (j + 1) : ℕ) : ℝ) ^ 2 := by
      rw [hKs]
      have hle : ((Kseq j : ℕ) : ℝ) ≤ ((Kseq j : ℕ) : ℝ) ^ 22 :=
        le_self_pow₀ (by linarith) (by norm_num)
      have hK2 : 0 ≤ ((Kseq j : ℕ) : ℝ) ^ 2 := by positivity
      calc 3 * ((Kseq j : ℕ) : ℝ) ^ 2 ≤ ((Kseq j : ℕ) : ℝ) ^ 2 * ((Kseq j : ℕ) : ℝ) ^ 22 := by
            nlinarith
        _ = (((Kseq j : ℕ) : ℝ) ^ 12) ^ 2 := by ring
    calc kseq (j + 1)
        = kseq j * (2:ℝ) ^ (2 * ((Kseq (j + 1) : ℕ) : ℝ) ^ 2) := by rw [kseq]
      _ ≤ (2:ℝ) ^ (3 * ((Kseq j : ℕ) : ℝ) ^ 2) * (2:ℝ) ^ (2 * ((Kseq (j + 1) : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (2:ℝ) ^ (3 * ((Kseq j : ℕ) : ℝ) ^ 2 + 2 * ((Kseq (j + 1) : ℕ) : ℝ) ^ 2) :=
          (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ (2:ℝ) ^ (3 * ((Kseq (j + 1) : ℕ) : ℝ) ^ 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [key])

end RingCSP.Rcsp
