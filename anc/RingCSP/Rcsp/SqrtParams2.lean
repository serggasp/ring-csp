module

public import RingCSP.Rcsp.SqrtParams

@[expose] public section

namespace RingCSP.Rcsp

private theorem sp2_sqrt2 : (1.41 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.42 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private theorem sp2_r : (0.7 : ℝ) ≤ 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 ≤ 0.71 := by
  obtain ⟨h1, h2⟩ := sp2_sqrt2
  have hpos : (0:ℝ) < Real.sqrt 2 := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

private theorem sp2_zeta (j : ℕ) : zeta j = (1 / 2 : ℝ) ^ j / 32 := by
  unfold zeta
  rw [one_div_pow, pow_add]
  field_simp
  norm_num

private theorem sp2_rpow (j : ℕ) :
    (2:ℝ) ^ (1 - (j : ℝ) / 2) = 2 * (1 / Real.sqrt 2) ^ j := by
  have h1 : (2:ℝ) ^ ((j:ℝ) / 2) = (Real.sqrt 2) ^ j := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [Real.rpow_sub (by norm_num), Real.rpow_one, h1, one_div_pow]
  ring

private theorem sp2_K_ge (x0 j : ℕ) (hx : 24 ≤ x0) : 4 ^ j * 2 ^ 24 ≤ Khat x0 j := by
  rw [Khat_eq]
  have h2 : j < 2 ^ j := Nat.lt_two_pow_self
  have h3 := kk_lower x0 j
  have h4 : 24 * 2 ^ j ≤ x0 * 2 ^ j := Nat.mul_le_mul_right _ hx
  have h1 : 2 * j + 24 ≤ kk x0 j := by nlinarith
  calc 4 ^ j * 2 ^ 24 = 2 ^ (2 * j + 24) := by
        rw [pow_add, pow_mul]; norm_num
    _ ≤ 2 ^ (kk x0 j) := Nat.pow_le_pow_right (by norm_num) h1

private theorem sp2_ehat_inv (x0 : ℕ) (hx : 24 ≤ x0) (j : ℕ) :
    ehat x0 j ≤ (1 / Real.sqrt 2) ^ j * (2 - 3 / 2 * (1 / 2 : ℝ) ^ j) := by
  induction j with
  | zero => norm_num [ehat]
  | succ j ih =>
    simp only [ehat]
    obtain ⟨hr1, hr2⟩ := sp2_r
    have hz := sp2_zeta j
    have hzpos := zeta_pos j
    have hK := sp2_K_ge x0 j hx
    have hKr : (4:ℝ) ^ j * 2 ^ 24 ≤ (Khat x0 j : ℝ) := by exact_mod_cast hK
    have hKpos : (0:ℝ) < (Khat x0 j : ℝ) := by
      have : (0:ℝ) < 4 ^ j * 2 ^ 24 := by positivity
      linarith
    have hc : 0 ≤ 1 / Real.sqrt 2 + 8 * zeta j := by linarith
    have hmul := mul_le_mul_of_nonneg_left ih hc
    -- abbreviations
    have hx0 : 0 ≤ (1 / Real.sqrt 2) ^ j := by positivity
    have hy0 : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
    have hxy4 : 1 ≤ (1 / Real.sqrt 2) ^ j * (1 / 2 : ℝ) ^ j * 4 ^ j := by
      have e : (1 / Real.sqrt 2 * (1 / 2) * 4) ^ j
          = (1 / Real.sqrt 2) ^ j * (1 / 2 : ℝ) ^ j * 4 ^ j := by
        rw [mul_pow, mul_pow]
      rw [← e]
      apply one_le_pow₀
      linarith
    have hkey : 4 / (Khat x0 j : ℝ) ≤ (1 / Real.sqrt 2) ^ j * (1 / 2 : ℝ) ^ j * (4 / 2 ^ 24) := by
      rw [div_le_iff₀ hKpos]
      have h5 : (1 / Real.sqrt 2) ^ j * (1 / 2 : ℝ) ^ j * (4 ^ j * 2 ^ 24)
          ≤ (1 / Real.sqrt 2) ^ j * (1 / 2 : ℝ) ^ j * (Khat x0 j : ℝ) :=
        mul_le_mul_of_nonneg_left hKr (by positivity)
      nlinarith
    have hd : 0 ≤ (1 / Real.sqrt 2) ^ j * (1 / 2 : ℝ) ^ j *
        (3 / 4 * (1 / Real.sqrt 2) - 1 / 2 + 3 / 8 * (1 / 2 : ℝ) ^ j - 4 / 2 ^ 24) := by
      apply mul_nonneg (by positivity)
      nlinarith
    rw [hz, pow_succ, pow_succ]
    rw [hz] at hmul
    nlinarith [hmul, hkey, hd]

theorem ehat_pos (x0 j : ℕ) : 0 < ehat x0 j := by
  induction j with
  | zero => norm_num [ehat]
  | succ j ih =>
    simp only [ehat]
    have hz := zeta_pos j
    have hr : (0:ℝ) < 1 / Real.sqrt 2 := by
      have := (sp2_r).1; linarith
    have hc : 0 < 1 / Real.sqrt 2 + 8 * zeta j := by linarith
    have h4 : 0 ≤ 4 / (Khat x0 j : ℝ) := by positivity
    exact add_pos_of_pos_of_nonneg (mul_pos hc ih) h4

theorem ehat_le_one (x0 j : ℕ) (hx : 24 ≤ x0) : ehat x0 j ≤ 1 := by
  induction j with
  | zero => norm_num [ehat]
  | succ j ih =>
    simp only [ehat]
    have hpos := ehat_pos x0 j
    obtain ⟨hr1, hr2⟩ := sp2_r
    have hz1 := zeta_le j
    have hz0 := zeta_pos j
    have hK := sp2_K_ge x0 j hx
    have hKr : (4:ℝ) ^ j * 2 ^ 24 ≤ (Khat x0 j : ℝ) := by exact_mod_cast hK
    have hKpos : (0:ℝ) < (Khat x0 j : ℝ) := by
      have : (0:ℝ) < 4 ^ j * 2 ^ 24 := by positivity
      linarith
    have h4 : 4 / (Khat x0 j : ℝ) ≤ 1 / 100 := by
      rw [div_le_iff₀ hKpos]
      have : (1:ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have hc : 0 ≤ 1 / Real.sqrt 2 + 8 * zeta j := by linarith
    have h5 : (1 / Real.sqrt 2 + 8 * zeta j) * ehat x0 j ≤ (1 / Real.sqrt 2 + 8 * zeta j) * 1 :=
      mul_le_mul_of_nonneg_left ih hc
    rw [mul_one] at h5
    linarith

theorem ehat_le (x0 j : ℕ) (hx : 24 ≤ x0) : ehat x0 j ≤ (2 : ℝ) ^ (1 - (j : ℝ) / 2) := by
  rw [sp2_rpow]
  have h := sp2_ehat_inv x0 hx j
  have hx0 : 0 ≤ (1 / Real.sqrt 2) ^ j := by positivity
  have hy0 : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
  nlinarith [mul_nonneg hx0 hy0]

private theorem sp2_Dhat_nonneg_aux (x0 : ℕ) (C : ℝ) (hC : 0 ≤ C) (j : ℕ) : 0 ≤ Dhat x0 C j := by
  induction j with
  | zero => norm_num [Dhat]
  | succ j ih =>
    simp only [Dhat]
    exact mul_nonneg (mul_nonneg hC (by positivity)) (by linarith)

theorem Dhat_nonneg (x0 : ℕ) (C : ℝ) (hC : 0 ≤ C) (j : ℕ) : 0 ≤ Dhat x0 C j :=
  sp2_Dhat_nonneg_aux x0 C hC j

theorem Dhat_le (x0 : ℕ) (C : ℝ) (hx : 24 ≤ x0) (hC : 1 ≤ C) (hC6 : 2 * C ≤ 2 ^ (6 * x0))
    (j : ℕ) : Dhat x0 C j ≤ (Khat x0 j : ℝ) ^ 5 := by
  induction j with
  | zero =>
    have h1 : 3 ≤ Khat x0 0 := by
      have : 2 ^ 24 ≤ 2 ^ x0 := Nat.pow_le_pow_right (by norm_num) hx
      have h2 : Khat x0 0 = 2 ^ x0 := rfl
      rw [h2]; norm_num at this; omega
    have h2 : (3:ℝ) ≤ (Khat x0 0 : ℝ) := by exact_mod_cast h1
    have h3 : (Khat x0 0 : ℝ) ≤ (Khat x0 0 : ℝ) ^ 5 :=
      le_self_pow₀ (by linarith) (by norm_num)
    have h4 : Dhat x0 C 0 = 3 := rfl
    rw [h4]; linarith
  | succ j ih =>
    have hK2 : 2 ≤ Khat x0 j := two_le_Khat x0 j (by omega)
    have hK2r : (2:ℝ) ≤ (Khat x0 j : ℝ) := by exact_mod_cast hK2
    have hK1 : (1:ℝ) ≤ (Khat x0 j : ℝ) := by linarith
    have hG : (ghat x0 j : ℝ) = 2 ^ (3 * j + x0) * (Khat x0 j : ℝ) := by
      unfold ghat; push_cast; ring
    have hK6 : (0:ℝ) ≤ (Khat x0 j : ℝ) ^ 6 := by positivity
    have hG6 : 2 * C * (Khat x0 j : ℝ) ^ 6 ≤ (ghat x0 j : ℝ) ^ 6 := by
      rw [hG, mul_pow, ← pow_mul]
      have hp : (2:ℝ) ^ (6 * x0) ≤ (2:ℝ) ^ ((3 * j + x0) * 6) :=
        pow_le_pow_right₀ (by norm_num) (by nlinarith)
      calc 2 * C * (Khat x0 j : ℝ) ^ 6 ≤ (2:ℝ) ^ (6 * x0) * (Khat x0 j : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right hC6 hK6
        _ ≤ (2:ℝ) ^ ((3 * j + x0) * 6) * (Khat x0 j : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right hp hK6
    have hK5 : (1:ℝ) ≤ (Khat x0 j : ℝ) ^ 5 := one_le_pow₀ hK1
    have hG0 : (0:ℝ) ≤ (ghat x0 j : ℝ) := by positivity
    have hC0 : (0:ℝ) ≤ C := by linarith
    have hB : 2 * C * (Khat x0 j : ℝ) ^ 5 ≤ (ghat x0 j : ℝ) ^ 6 := by
      have h5 : 2 * C * (Khat x0 j : ℝ) ^ 5 ≤ 2 * C * (Khat x0 j : ℝ) ^ 6 := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        nlinarith
      linarith
    have hA : C * (ghat x0 j : ℝ) ^ 4 * (Dhat x0 C j + 1)
        ≤ C * (ghat x0 j : ℝ) ^ 4 * (2 * (Khat x0 j : ℝ) ^ 5) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    rw [Khat_succ]
    push_cast
    simp only [Dhat]
    calc C * (ghat x0 j : ℝ) ^ 4 * (Dhat x0 C j + 1)
        ≤ C * (ghat x0 j : ℝ) ^ 4 * (2 * (Khat x0 j : ℝ) ^ 5) := hA
      _ = (ghat x0 j : ℝ) ^ 4 * (2 * C * (Khat x0 j : ℝ) ^ 5) := by ring
      _ ≤ (ghat x0 j : ℝ) ^ 4 * (ghat x0 j : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_left hB (by positivity)
      _ = ((ghat x0 j : ℝ) * (ghat x0 j : ℝ)) ^ 5 := by ring

end RingCSP.Rcsp
