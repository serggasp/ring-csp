module

public import RingCSP.Rcsp.SqrtDefs

@[expose] public section

namespace RingCSP.Rcsp

private lemma SqrtParams_kk_closed (x0 j : ℕ) : kk x0 j + 6 * j + 2 * x0 + 6 = (3 * x0 + 6) * 2 ^ j := by
  induction j with
  | zero => simp [kk]; ring
  | succ j ih =>
    simp only [kk, pow_succ]
    nlinarith [ih]

private lemma SqrtParams_aux_pow (x0 : ℕ) (hx : 24 ≤ x0) : (7 * x0 + 16) * 4096 < 2 ^ x0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hx
  have ht : t < 2 ^ t := Nat.lt_two_pow_self
  rw [pow_add]
  norm_num
  nlinarith [ht]

theorem Khat_eq (x0 j : ℕ) : Khat x0 j = 2 ^ kk x0 j := by
  induction j with
  | zero => simp [Khat, kk]
  | succ j ih =>
    rw [Khat, ih, show kk x0 (j + 1) = 2 * (3 * j + x0 + kk x0 j) by simp only [kk]; ring]
    ring

theorem kk_lower (x0 j : ℕ) : x0 * 2 ^ j ≤ kk x0 j := by
  induction j with
  | zero => simp [kk]
  | succ j ih =>
    simp only [kk, pow_succ]
    nlinarith [ih]

theorem kk_upper (x0 j : ℕ) : kk x0 j ≤ (3 * x0 + 6) * 2 ^ j := by
  have := SqrtParams_kk_closed x0 j
  omega

theorem kk_succ_le (x0 j : ℕ) (hx : 1 ≤ x0) : kk x0 (j + 1) ≤ 10 * kk x0 j := by
  have h1 : j < 2 ^ j := Nat.lt_two_pow_self
  have h2 : x0 ≤ x0 * 2 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
  have h3 := kk_lower x0 j
  simp only [kk]
  nlinarith [h1, h2, h3]

theorem Khat_succ (x0 j : ℕ) : Khat x0 (j + 1) = ghat x0 j * ghat x0 j := by
  simp only [Khat, ghat]
  ring

theorem two_le_Khat (x0 j : ℕ) (hx : 1 ≤ x0) : 2 ≤ Khat x0 j := by
  rw [Khat_eq]
  have h1 : 0 < x0 * 2 ^ j := Nat.mul_pos (by omega) (by positivity)
  have h2 : 0 < kk x0 j := lt_of_lt_of_le h1 (kk_lower x0 j)
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ kk x0 j := Nat.pow_le_pow_right (by norm_num) h2

theorem Khat_le_ghat (x0 j : ℕ) : Khat x0 j ≤ ghat x0 j := by
  unfold ghat
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem zeta_pos (j : ℕ) : 0 < zeta j := by
  unfold zeta
  positivity

theorem zeta_le (j : ℕ) : zeta j ≤ 1 / 32 := by
  unfold zeta
  apply one_div_le_one_div_of_le (by norm_num)
  calc (32 : ℝ) = 2 ^ 5 := by norm_num
    _ ≤ 2 ^ (j + 5) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem G1_ghat (x0 j : ℕ) (hx : 24 ≤ x0) : 1 / (ghat x0 j : ℝ) ≤ zeta j := by
  unfold zeta
  have hK : 1 ≤ Khat x0 j := by
    rw [Khat_eq]; exact Nat.one_le_two_pow
  have hgn : 2 ^ (j + 5) ≤ ghat x0 j := by
    unfold ghat
    calc 2 ^ (j + 5) ≤ 2 ^ (3 * j + x0) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ (3 * j + x0) * Khat x0 j := Nat.le_mul_of_pos_right _ (by omega)
  have hgr : (2 : ℝ) ^ (j + 5) ≤ (ghat x0 j : ℝ) := by exact_mod_cast hgn
  apply one_div_le_one_div_of_le (by positivity) hgr

theorem G2_ghat (x0 j : ℕ) (hx : 24 ≤ x0) :
    2 * (ghat x0 j : ℝ) * Khat x0 j *
      Real.exp (-(zeta j ^ 2 * ghat x0 j / (4 * Khat x0 j))) < 1 := by
  have hK : (Khat x0 j : ℝ) = 2 ^ kk x0 j := by exact_mod_cast Khat_eq x0 j
  have hG : (ghat x0 j : ℝ) = 2 ^ (3 * j + x0) * 2 ^ kk x0 j := by
    simp only [ghat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hK]
  have hz : zeta j ^ 2 * (ghat x0 j : ℝ) / (4 * Khat x0 j) = 2 ^ (j + x0) / 4096 := by
    rw [zeta, hG, hK]
    field_simp
    ring
  rw [hz]
  -- the exponent M
  set M : ℕ := 1 + 3 * j + x0 + 2 * kk x0 j with hMdef
  have hM2 : 2 * (ghat x0 j : ℝ) * Khat x0 j = 2 ^ M := by
    rw [hG, hK, hMdef]; ring
  -- natural-number bound 4096 * M < 2^(j+x0)
  have hNat : 4096 * M < 2 ^ (j + x0) := by
    have hk := kk_upper x0 j
    have hP : j < 2 ^ j := Nat.lt_two_pow_self
    have hP1 : 0 < 2 ^ j := by positivity
    have hxP : x0 ≤ x0 * 2 ^ j := Nat.le_mul_of_pos_right _ hP1
    have hMle : M ≤ (7 * x0 + 16) * 2 ^ j := by
      rw [hMdef]; nlinarith [hk, hP, hxP]
    have hx' := SqrtParams_aux_pow x0 hx
    calc 4096 * M ≤ 4096 * ((7 * x0 + 16) * 2 ^ j) := Nat.mul_le_mul_left _ hMle
      _ = ((7 * x0 + 16) * 4096) * 2 ^ j := by ring
      _ < 2 ^ x0 * 2 ^ j := by gcongr
      _ = 2 ^ (j + x0) := by ring
  have hMr : (M : ℝ) < 2 ^ (j + x0) / 4096 := by
    rw [lt_div_iff₀ (by norm_num)]
    have : ((4096 * M : ℕ) : ℝ) < ((2 ^ (j + x0) : ℕ) : ℝ) := by exact_mod_cast hNat
    push_cast at this
    linarith
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h2M : (2 : ℝ) ^ M ≤ Real.exp M := by
    calc (2 : ℝ) ^ M ≤ (Real.exp 1) ^ M := pow_le_pow_left₀ (by norm_num) h2e M
      _ = Real.exp M := by rw [← Real.exp_nat_mul, mul_one]
  have hlt : 2 * (ghat x0 j : ℝ) * Khat x0 j < Real.exp ((2 : ℝ) ^ (j + x0) / 4096) := by
    rw [hM2]
    exact lt_of_le_of_lt h2M (Real.exp_lt_exp.mpr hMr)
  have hpos := Real.exp_pos (-((2 : ℝ) ^ (j + x0) / 4096))
  have hprod : Real.exp ((2 : ℝ) ^ (j + x0) / 4096) * Real.exp (-((2 : ℝ) ^ (j + x0) / 4096)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc 2 * (ghat x0 j : ℝ) * Khat x0 j * Real.exp (-((2 : ℝ) ^ (j + x0) / 4096))
      < Real.exp ((2 : ℝ) ^ (j + x0) / 4096) * Real.exp (-((2 : ℝ) ^ (j + x0) / 4096)) :=
        mul_lt_mul_of_pos_right hlt hpos
    _ = 1 := hprod

theorem G3_ghat (x0 j c₀ : ℕ) (h : c₀ ≤ x0) :
    (c₀ : ℝ) ≤ (ghat x0 j : ℝ) ^ 4 / Khat x0 j := by
  have hK1 : 1 ≤ Khat x0 j := by
    rw [Khat_eq]; exact Nat.one_le_two_pow
  have hgK : Khat x0 j ≤ ghat x0 j := Khat_le_ghat x0 j
  have h2 : 2 ^ x0 ≤ ghat x0 j := by
    unfold ghat
    calc 2 ^ x0 ≤ 2 ^ (3 * j + x0) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ (3 * j + x0) * Khat x0 j := Nat.le_mul_of_pos_right _ (by omega)
  have hxx : x0 < 2 ^ x0 := Nat.lt_two_pow_self
  have hc : c₀ ≤ ghat x0 j := h.trans (hxx.le.trans h2)
  have hG1 : 1 ≤ ghat x0 j := le_trans hK1 hgK
  have hnat : c₀ * Khat x0 j ≤ (ghat x0 j) ^ 4 := by
    have h1 : c₀ * Khat x0 j ≤ ghat x0 j * ghat x0 j := Nat.mul_le_mul hc hgK
    have h2' : ghat x0 j * ghat x0 j ≤ (ghat x0 j) ^ 4 := by
      calc ghat x0 j * ghat x0 j = (ghat x0 j) ^ 2 := (sq _).symm
        _ ≤ (ghat x0 j) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact h1.trans h2'
  have hKpos : (0 : ℝ) < Khat x0 j := by exact_mod_cast (by omega : 0 < Khat x0 j)
  have hr : (c₀ : ℝ) * Khat x0 j ≤ (ghat x0 j : ℝ) ^ 4 := by exact_mod_cast hnat
  rw [le_div_iff₀ hKpos]
  exact hr

end RingCSP.Rcsp
