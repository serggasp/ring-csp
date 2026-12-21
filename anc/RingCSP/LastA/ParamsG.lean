module

public import RingCSP.SpecLastA
public import RingCSP.Rcsp.SqrtParams

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp RingCSPSpecLastA

/-- The numeric step of the Hoeffding condition: `512 (7x₀+16) < 2^{x₀}` for `x₀ ≥ 18`. -/
private lemma P5_aux_pow (x0 : ℕ) (hx : 18 ≤ x0) : (7 * x0 + 16) * 512 < 2 ^ x0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hx
  have ht : t < 2 ^ t := Nat.lt_two_pow_self
  rw [pow_add]
  norm_num
  nlinarith [ht]

/-- `log₂ 2^n = n`. -/
private lemma P5_logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [Real.logb_pow]
  rw [show Real.logb 2 2 = 1 by simp]
  rw [mul_one]

/-- `k̂_{j+1} ≥ 4x₀ + 6j`. -/
private lemma P5_kk_succ_lower (x0 j : ℕ) : 4 * x0 + 6 * j ≤ kk x0 (j + 1) := by
  have h1 : x0 ≤ x0 * 2 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
  have h2 : x0 ≤ kk x0 j := h1.trans (kk_lower x0 j)
  simp only [kk]
  omega

theorem params_g (c₀ x0 : ℕ) (hx : 18 ≤ x0) (hc : c₀ + 5 ≤ 2 ^ x0) (j : ℕ) :
    Khat x0 j ∣ ghat x0 j ∧ 1 / (ghat x0 j : ℝ) ≤ zeta j ∧
      (Khat x0 j : ℝ) * Real.log (2 * (ghat x0 j : ℝ) * (Khat x0 j : ℝ)) ≤
        2 * zeta j ^ 2 * (ghat x0 j : ℝ) ∧
      Real.logb 2 (2 * (lam0P x0 j : ℝ)) ≤ 2 * Real.logb 2 (Khat x0 (j + 1) : ℝ) ∧
      (c₀ : ℝ) * (lam0P x0 j : ℝ) ≤ (Khat x0 (j + 1) : ℝ) ^ 2 := by
  have hKe : Khat x0 j = 2 ^ kk x0 j := Khat_eq x0 j
  have hKr : (Khat x0 j : ℝ) = 2 ^ kk x0 j := by exact_mod_cast hKe
  have hGr : (ghat x0 j : ℝ) = 2 ^ (3 * j + x0) * 2 ^ kk x0 j := by
    simp only [ghat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hKr]
  have hKpos : (0 : ℝ) ≤ (Khat x0 j : ℝ) := Nat.cast_nonneg _
  refine ⟨⟨2 ^ (3 * j + x0), by rw [ghat]; ring⟩, ?_, ?_, ?_, ?_⟩
  · -- `1/ĝ_j ≤ ζ_j`
    unfold zeta
    have hgn : 2 ^ (j + 5) ≤ ghat x0 j := by
      unfold ghat
      calc 2 ^ (j + 5) ≤ 2 ^ (3 * j + x0) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 2 ^ (3 * j + x0) * Khat x0 j := by
            exact Nat.le_mul_of_pos_right _ (by rw [hKe]; positivity)
    have hgr : (2 : ℝ) ^ (j + 5) ≤ (ghat x0 j : ℝ) := by exact_mod_cast hgn
    exact one_div_le_one_div_of_le (by positivity) hgr
  · -- the Hoeffding condition `K̂_j ln(2 ĝ_j K̂_j) ≤ 2 ζ_j² ĝ_j`
    set M : ℕ := 1 + 3 * j + x0 + 2 * kk x0 j with hMdef
    have hM2 : 2 * (ghat x0 j : ℝ) * (Khat x0 j : ℝ) = 2 ^ M := by
      rw [hGr, hKr, hMdef]; ring
    have hRHS : 2 * zeta j ^ 2 * (ghat x0 j : ℝ)
        = (Khat x0 j : ℝ) * ((2 : ℝ) ^ (j + x0) / 512) := by
      rw [zeta, hGr, hKr]
      rw [div_pow, one_pow, ← pow_mul]
      field_simp
      ring
    have hNat : 512 * M < 2 ^ (j + x0) := by
      have hk := kk_upper x0 j
      have hP : j < 2 ^ j := Nat.lt_two_pow_self
      have hP1 : 0 < 2 ^ j := by positivity
      have hxP : x0 ≤ x0 * 2 ^ j := Nat.le_mul_of_pos_right _ hP1
      have hMle : M ≤ (7 * x0 + 16) * 2 ^ j := by
        rw [hMdef]; nlinarith [hk, hP, hxP]
      have hx' := P5_aux_pow x0 hx
      calc 512 * M ≤ 512 * ((7 * x0 + 16) * 2 ^ j) := Nat.mul_le_mul_left _ hMle
        _ = ((7 * x0 + 16) * 512) * 2 ^ j := by ring
        _ < 2 ^ x0 * 2 ^ j := by gcongr
        _ = 2 ^ (j + x0) := by ring
    have hMr : (M : ℝ) ≤ (2 : ℝ) ^ (j + x0) / 512 := by
      rw [le_div_iff₀ (by norm_num)]
      have h : ((512 * M : ℕ) : ℝ) ≤ ((2 ^ (j + x0) : ℕ) : ℝ) := by exact_mod_cast hNat.le
      push_cast at h
      linarith
    have hlog : Real.log ((2 : ℝ) ^ M) ≤ (2 : ℝ) ^ (j + x0) / 512 := by
      rw [Real.log_pow]
      have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
      nlinarith [hMr, h2, hMnn]
    rw [hM2, hRHS]
    exact mul_le_mul_of_nonneg_left hlog hKpos
  · -- `log₂(2λ_{0,j}) ≤ 2 log₂ K̂_{j+1}`
    have h1 : (2 : ℝ) * (lam0P x0 j : ℝ) = (2 : ℝ) ^ (2 * x0 + j + 1) := by
      simp only [lam0P, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_succ]
      ring
    have h2 : ((Khat x0 (j + 1) : ℕ) : ℝ) = (2 : ℝ) ^ kk x0 (j + 1) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (Khat_eq x0 (j + 1))
    rw [h1, h2, P5_logb_two_pow, P5_logb_two_pow]
    have h3 := P5_kk_succ_lower x0 j
    have h4 : 2 * x0 + j + 1 ≤ 2 * kk x0 (j + 1) := by omega
    exact_mod_cast h4
  · -- `c₀ λ_{0,j} ≤ K̂_{j+1}²`
    have h3 := P5_kk_succ_lower x0 j
    have hnat : c₀ * lam0P x0 j ≤ Khat x0 (j + 1) ^ 2 := by
      have hc' : c₀ ≤ 2 ^ x0 := by omega
      calc c₀ * lam0P x0 j ≤ 2 ^ x0 * 2 ^ (2 * x0 + j) := by
            exact Nat.mul_le_mul_right _ hc'
        _ = 2 ^ (3 * x0 + j) := by rw [← pow_add]; ring_nf
        _ ≤ 2 ^ (2 * kk x0 (j + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = Khat x0 (j + 1) ^ 2 := by rw [Khat_eq, ← pow_mul]; ring_nf
    exact_mod_cast hnat

end RingCSP.LastA
