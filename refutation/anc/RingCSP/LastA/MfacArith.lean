module

public import RingCSP.LastA.ParamsG
public import RingCSP.LastA.ParamsQ
public import RingCSP.Rcsp.SqrtPhi

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp RingCSPSpecLastA

/-! ### Turning the factors into powers of `2` -/

/-- Every positive power is a power of `2`: `x^y = 2^{y log₂ x}`. -/
private lemma A3_rpow_two {x : ℝ} (hx : 0 < x) (y : ℝ) :
    x ^ y = (2 : ℝ) ^ (y * Real.logb 2 x) := by
  rw [← Real.logb_rpow_eq_mul_logb_of_pos (b := 2) hx,
    Real.rpow_logb (by norm_num) (by norm_num) (Real.rpow_pos_of_pos hx y)]

/-- `M_J(λ)` as a power of `2`. -/
private lemma A3_Mfac_eq (Chat : ℝ) {J : ℕ} (hJ : 0 < J) (lam : ℕ) :
    Mfac Chat J lam =
      (2 : ℝ) ^ (Chat * (J : ℝ) ^ 2 * Real.logb 2 ((J : ℝ) * ((lam : ℝ) + 1))) := by
  have hJ' : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hpos : (0 : ℝ) < (J : ℝ) * ((lam : ℝ) + 1) := by positivity
  rw [Mfac, A3_rpow_two hpos, mul_comm (Chat * (J : ℝ) ^ 2)]

/-- `log₂ 2^n = n`. -/
private lemma A3_logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [Real.logb_pow, show Real.logb 2 2 = 1 by simp, mul_one]

/-! ### The parameters -/

/-- `log₂ K̂_j = k̂_j`. -/
private lemma A3_logb_Khat (x0 j : ℕ) : Real.logb 2 (Khat x0 j : ℝ) = (kk x0 j : ℝ) := by
  have h : ((Khat x0 j : ℕ) : ℝ) = (2 : ℝ) ^ kk x0 j := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (Khat_eq x0 j)
  rw [h, A3_logb_two_pow]

/-- `log₂ K̂_j ≤ K̂_j`. -/
private lemma A3_logb_Khat_le (x0 j : ℕ) :
    Real.logb 2 (Khat x0 j : ℝ) ≤ (Khat x0 j : ℝ) := by
  rw [A3_logb_Khat]
  have h : kk x0 j < 2 ^ kk x0 j := Nat.lt_two_pow_self
  have h' : kk x0 j ≤ Khat x0 j := by rw [Khat_eq]; omega
  exact_mod_cast h'

/-- `16 K̂_j² ≤ K̂_{j+1}`: the gap `ĝ_j ≥ 2^{18} K̂_j`. -/
private lemma A3_Khat_succ_ge (x0 j : ℕ) (hx : 18 ≤ x0) :
    16 * (Khat x0 j : ℝ) ^ 2 ≤ (Khat x0 (j + 1) : ℝ) := by
  have hg : 16 * Khat x0 j ≤ ghat x0 j := by
    unfold ghat
    have : (16 : ℕ) ≤ 2 ^ (3 * j + x0) :=
      calc (16 : ℕ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (3 * j + x0) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.mul_le_mul_right _ this
  have hK1 : 1 ≤ Khat x0 j := le_trans (by norm_num) (two_le_Khat x0 j (by omega))
  have hnat : 16 * Khat x0 j ^ 2 ≤ Khat x0 (j + 1) := by
    rw [Khat_succ]
    calc 16 * Khat x0 j ^ 2 = (16 * Khat x0 j) * Khat x0 j := by ring
      _ ≤ ghat x0 j * ghat x0 j := Nat.mul_le_mul hg (Khat_le_ghat x0 j)
  exact_mod_cast hnat

/-- `ĝ_j log₂ K̂_j ≤ K̂_{j+1}`: the factor `K^g` of the maps `π`. -/
private lemma A3_ghat_logb_le (x0 j : ℕ) :
    (ghat x0 j : ℝ) * Real.logb 2 (Khat x0 j : ℝ) ≤ (Khat x0 (j + 1) : ℝ) := by
  have h1 : Real.logb 2 (Khat x0 j : ℝ) ≤ (ghat x0 j : ℝ) :=
    le_trans (A3_logb_Khat_le x0 j) (by exact_mod_cast Khat_le_ghat x0 j)
  have h2 : (0 : ℝ) ≤ (ghat x0 j : ℝ) := Nat.cast_nonneg _
  calc (ghat x0 j : ℝ) * Real.logb 2 (Khat x0 j : ℝ) ≤ (ghat x0 j : ℝ) * (ghat x0 j : ℝ) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = (Khat x0 (j + 1) : ℝ) := by
        rw [show (Khat x0 (j + 1) : ℝ) = ((ghat x0 j * ghat x0 j : ℕ) : ℝ) by
          rw [← Khat_succ]]
        push_cast
        ring

/-- The contraction factor of `eq:lambda-pieces` is at most `1`. -/
private lemma A3_coef_le_one (c₀ x0 j : ℕ) (hx : 18 ≤ x0) (hc : c₀ + 5 ≤ 2 ^ x0) :
    1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j ≤ 1 := by
  have hz : zeta j ≤ 1 / 32 := zeta_le j
  have hq : qP c₀ x0 j ≤ 1 / 10000 := qP_small c₀ x0 j hx hc
  have hs : (1.414 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1.414 : ℝ) = Real.sqrt (1.414 ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsp : (0 : ℝ) < Real.sqrt 2 := by linarith
  have h1 : 1 / Real.sqrt 2 ≤ 1 / 1.414 := by
    exact one_div_le_one_div_of_le (by norm_num) hs
  linarith

/-- `c₀ ≤ K̂_j`. -/
private lemma A3_c0_le_Khat (c₀ x0 j : ℕ) (hc : c₀ + 5 ≤ 2 ^ x0) : (c₀ : ℝ) ≤ (Khat x0 j : ℝ) := by
  have h1 : x0 ≤ kk x0 j := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (kk_lower x0 j)
  have h2 : (2 : ℕ) ^ x0 ≤ Khat x0 j := by
    rw [Khat_eq]; exact Nat.pow_le_pow_right (by norm_num) h1
  have : c₀ ≤ Khat x0 j := by omega
  exact_mod_cast this

/-! ### The bound on `λ'` -/

/-- Powers of a real `≥ 2` double. -/
private lemma A3_pow_step {u : ℝ} (hu : 2 ≤ u) (n : ℕ) : 2 * u ^ n ≤ u ^ (n + 1) := by
  have h0 : (0 : ℝ) ≤ u ^ n := pow_nonneg (by linarith) n
  rw [pow_succ]
  nlinarith

/-- The width bound `eq:lambda-pieces` gives `K(λ'+1) ≤ Λ₁⁶` with `Λ₁ = K'(λ+1)`. -/
private lemma A3_lamp_bound {c₀ R K K' L L' Lz LKp : ℝ}
    (_hc₀ : 0 ≤ c₀) (hR : R ≤ 1) (hK : 2 ≤ K) (hK' : 2 ≤ K')
    (hL : 1 ≤ L) (hL' : 1 ≤ L') (hKK' : 16 * K ^ 2 ≤ K') (hc₀K' : c₀ ≤ K')
    (hLznn : 0 ≤ Lz) (hLz : Lz ≤ 2 * LKp) (hLKp : LKp ≤ K')
    (h1 : K ^ 2 * L' ≤ R * K' ^ 2 * L + c₀ / 4 * K' ^ 2 * Lz + K ^ 2) :
    K * (L' + 1) ≤ (K' * (L + 1)) ^ 6 := by
  have hK'0 : (0 : ℝ) < K' := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  have hKsq : (1 : ℝ) ≤ K ^ 2 := by nlinarith
  have hLnn : (0 : ℝ) ≤ L := by linarith
  -- the powers of `K'`
  have p2 : 2 * K' ≤ K' ^ 2 := by simpa using A3_pow_step hK' 1
  have p3 : 2 * K' ^ 2 ≤ K' ^ 3 := A3_pow_step hK' 2
  have p4 : 2 * K' ^ 3 ≤ K' ^ 4 := A3_pow_step hK' 3
  have p5 : 2 * K' ^ 4 ≤ K' ^ 5 := A3_pow_step hK' 4
  have p6 : 2 * K' ^ 5 ≤ K' ^ 6 := A3_pow_step hK' 5
  have hp3nn : (0 : ℝ) ≤ K' ^ 3 := by positivity
  -- the three terms of `h1`
  have s1 : L' ≤ K ^ 2 * L' := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hKsq) (show (0 : ℝ) ≤ L' by linarith)]
  have s2 : R * K' ^ 2 * L ≤ K' ^ 2 * L := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (mul_nonneg (show (0 : ℝ) ≤ K' ^ 2 by positivity) hLnn)]
  have s3 : c₀ / 4 * K' ^ 2 * Lz ≤ K' ^ 4 / 2 := by
    calc c₀ / 4 * K' ^ 2 * Lz ≤ K' / 4 * K' ^ 2 * Lz := by
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hc₀K')
            (show (0 : ℝ) ≤ K' ^ 2 by positivity)) hLznn]
      _ ≤ K' / 4 * K' ^ 2 * (2 * K') := by
          nlinarith [mul_nonneg hp3nn (show (0 : ℝ) ≤ 2 * K' - Lz by linarith)]
      _ = K' ^ 4 / 2 := by ring
  have s4 : K ^ 2 ≤ K' := by linarith
  have hL'b : L' ≤ K' ^ 2 * L + K' ^ 4 / 2 + K' := by linarith
  have hKle : K ≤ K' := by nlinarith
  -- the final estimate
  have hstep : K * (L' + 1) ≤ K' * (K' ^ 2 * L + K' ^ 4 / 2 + K' + 1) := by
    calc K * (L' + 1) ≤ K' * (L' + 1) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hKle) (show (0 : ℝ) ≤ L' + 1 by linarith)]
      _ ≤ K' * (K' ^ 2 * L + K' ^ 4 / 2 + K' + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hK'0.le
  have h36 : K' ^ 3 ≤ K' ^ 6 := by linarith
  have hLL : K' ^ 3 * L ≤ K' ^ 6 * L := mul_le_mul_of_nonneg_right h36 hLnn
  have hbig : K' * (K' ^ 2 * L + K' ^ 4 / 2 + K' + 1) ≤ K' ^ 6 * L + K' ^ 6 := by
    have hexp : K' * (K' ^ 2 * L + K' ^ 4 / 2 + K' + 1)
        = K' ^ 3 * L + K' ^ 5 / 2 + K' ^ 2 + K' := by ring
    rw [hexp]
    linarith
  have hpow : K' ^ 6 * L + K' ^ 6 ≤ (K' * (L + 1)) ^ 6 := by
    have hu : (2 : ℝ) ≤ L + 1 := by linarith
    have q2 : 2 * (L + 1) ≤ (L + 1) ^ 2 := by simpa using A3_pow_step hu 1
    have q3 : 2 * (L + 1) ^ 2 ≤ (L + 1) ^ 3 := A3_pow_step hu 2
    have q4 : 2 * (L + 1) ^ 3 ≤ (L + 1) ^ 4 := A3_pow_step hu 3
    have q5 : 2 * (L + 1) ^ 4 ≤ (L + 1) ^ 5 := A3_pow_step hu 4
    have q6 : 2 * (L + 1) ^ 5 ≤ (L + 1) ^ 6 := A3_pow_step hu 5
    have hLp : L + 1 ≤ (L + 1) ^ 6 := by linarith
    calc K' ^ 6 * L + K' ^ 6 = K' ^ 6 * (L + 1) := by ring
      _ ≤ K' ^ 6 * (L + 1) ^ 6 := mul_le_mul_of_nonneg_left hLp (by positivity)
      _ = (K' * (L + 1)) ^ 6 := by rw [mul_pow]
  linarith

/-! ### The exponents -/

/-- The inequality between the exponents, with all the ingredients as hypotheses. -/
private lemma A3_exponent {Chat c₀ e R q K K' G Z L L' Ls LLam Lz LKp LKj : ℝ}
    (hChat : 4 * c₀ + 20 ≤ Chat) (hc₀ : 0 ≤ c₀) (he : 0 < e) (he1 : e ≤ 1) (_hq : 0 ≤ q)
    (hK : 2 ≤ K) (hK' : 2 ≤ K') (hL : 1 ≤ L) (_hL' : 1 ≤ L')
    (hKK' : 16 * K ^ 2 ≤ K') (hc₀Z : c₀ * Z ≤ K' ^ 2)
    (hLznn : 0 ≤ Lz) (hLz : Lz ≤ 2 * LKp) (hLKpL : LKp ≤ LLam) (hLLam : 1 ≤ LLam)
    (hLs : Ls ≤ 6 * LLam) (hGL : G * LKj ≤ K')
    (h1 : K ^ 2 * L' ≤ R * K' ^ 2 * L + c₀ / 4 * K' ^ 2 * Lz + K ^ 2)
    (h2 : L' / 2 + G ^ 3 * L ≤ 2 / K * K' ^ 2 * L + c₀ * K' ^ 2 * LKp + 1) :
    e * K ^ 2 * L' + Chat * K ^ 2 * Ls + (L' / 2 + G ^ 3 * L + c₀ * Z) + q * K' ^ 2 * L +
        c₀ * K' ^ 2 / 4 * Lz + G * LKj + 3 * LLam ≤
      (R * e + q + 3 / K) * K' ^ 2 * L + Chat * K' ^ 2 * LLam := by
  have hK0 : (0 : ℝ) < K := by linarith
  have hK'0 : (0 : ℝ) < K' := by linarith
  have hKsq : (1 : ℝ) ≤ K ^ 2 := by nlinarith
  have hK'sq : (1 : ℝ) ≤ K' ^ 2 := by nlinarith
  have hK'le : K' ≤ K' ^ 2 := by nlinarith
  have hKK'sq : K ^ 2 ≤ K' ^ 2 := by linarith
  have h12 : 12 * K ^ 2 ≤ K' ^ 2 := by linarith
  have hCh : (0 : ℝ) ≤ Chat := by linarith
  have hLLnn : (0 : ℝ) ≤ LLam := by linarith
  have hK'sqnn : (0 : ℝ) ≤ K' ^ 2 := by positivity
  have hP : (0 : ℝ) ≤ K' ^ 2 * LLam := mul_nonneg hK'sqnn hLLnn
  have hPge : K' ^ 2 ≤ K' ^ 2 * LLam := by
    have := mul_le_mul_of_nonneg_left hLLam hK'sqnn
    linarith
  have hPge' : LLam ≤ K' ^ 2 * LLam := by
    have := mul_le_mul_of_nonneg_right hK'sq hLLnn
    linarith
  -- `h1`, scaled by `e`
  have hA : e * (K ^ 2 * L') ≤ e * (R * K' ^ 2 * L + c₀ / 4 * K' ^ 2 * Lz + K ^ 2) :=
    mul_le_mul_of_nonneg_left h1 he.le
  -- the factor `M_K(λ')`
  have b1 : Chat * K ^ 2 * Ls ≤ Chat * K' ^ 2 * LLam / 2 := by
    have hnn : (0 : ℝ) ≤ Chat * K ^ 2 := mul_nonneg hCh (by positivity)
    have hkey : (0 : ℝ) ≤ (Chat * LLam) * (K' ^ 2 - 12 * K ^ 2) :=
      mul_nonneg (mul_nonneg hCh hLLnn) (by linarith)
    have hstep : Chat * K ^ 2 * Ls ≤ Chat * K ^ 2 * (6 * LLam) :=
      mul_le_mul_of_nonneg_left hLs hnn
    nlinarith [hstep, hkey]
  -- the two `log₂(2λ₀)` terms
  have hLzL : Lz ≤ 2 * LLam := by linarith
  have hb : c₀ / 4 * K' ^ 2 * Lz ≤ c₀ / 2 * (K' ^ 2 * LLam) := by
    have hnn : (0 : ℝ) ≤ c₀ / 4 * K' ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hLzL hnn
    nlinarith [this]
  have b2 : e * (c₀ / 4 * K' ^ 2 * Lz) ≤ c₀ / 2 * (K' ^ 2 * LLam) := by
    have hnn : (0 : ℝ) ≤ c₀ / 4 * K' ^ 2 * Lz := by positivity
    have := mul_le_of_le_one_left hnn he1
    linarith
  have b3 : c₀ * K' ^ 2 / 4 * Lz ≤ c₀ / 2 * (K' ^ 2 * LLam) := by
    calc c₀ * K' ^ 2 / 4 * Lz = c₀ / 4 * K' ^ 2 * Lz := by ring
      _ ≤ c₀ / 2 * (K' ^ 2 * LLam) := hb
  -- `c₀ K'² log₂ K'`
  have b4 : c₀ * K' ^ 2 * LKp ≤ c₀ * (K' ^ 2 * LLam) := by
    have hnn : (0 : ℝ) ≤ c₀ * K' ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hLKpL hnn
    nlinarith [this]
  -- the small terms
  have b5 : e * K ^ 2 ≤ K' ^ 2 * LLam := by
    have := mul_le_mul_of_nonneg_right he1 (show (0 : ℝ) ≤ K ^ 2 by positivity)
    linarith
  have b6 : c₀ * Z ≤ K' ^ 2 * LLam := by linarith
  have b7 : (1 : ℝ) ≤ K' ^ 2 * LLam := by linarith
  have b8 : G * LKj ≤ K' ^ 2 * LLam := by linarith
  have b9 : 3 * LLam ≤ 3 * (K' ^ 2 * LLam) := by linarith
  have b10 : 2 / K * K' ^ 2 * L ≤ 3 / K * K' ^ 2 * L := by
    have hnn : (0 : ℝ) ≤ (1 / K) * (K' ^ 2 * L) :=
      mul_nonneg (by positivity) (mul_nonneg hK'sqnn (by linarith))
    have h2K : 2 / K * K' ^ 2 * L = (1 / K) * (K' ^ 2 * L) * 2 := by ring
    have h3K : 3 / K * K' ^ 2 * L = (1 / K) * (K' ^ 2 * L) * 3 := by ring
    rw [h2K, h3K]
    linarith
  have b11 : (2 * c₀ + 7) * (K' ^ 2 * LLam) ≤ Chat / 2 * (K' ^ 2 * LLam) :=
    mul_le_mul_of_nonneg_right (by linarith) hP
  linarith [hA, h2, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]

/-! ### The main count -/

theorem mfac_total (c₀ x0 : ℕ) (hx : 18 ≤ x0) (hc : c₀ + 5 ≤ 2 ^ x0) : ∃ C0 : ℝ, 1 ≤ C0 ∧
    ∀ Chat : ℝ, C0 ≤ Chat → ∀ (j lam lam' : ℕ), 1 ≤ lam → 1 ≤ lam' → ∀ e : ℝ, 0 < e → e ≤ 1 →
      ((Khat x0 j : ℝ) ^ 2 * (lam' : ℝ) ≤
        (1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j) * (Khat x0 (j + 1) : ℝ) ^ 2 * (lam : ℝ) +
          (c₀ : ℝ) / 4 * (Khat x0 (j + 1) : ℝ) ^ 2 * Real.logb 2 (2 * (lam0P x0 j : ℝ)) +
          (Khat x0 j : ℝ) ^ 2) →
      ((lam' : ℝ) / 2 + (ghat x0 j : ℝ) ^ 3 * (lam : ℝ) ≤
        2 / (Khat x0 j : ℝ) * (Khat x0 (j + 1) : ℝ) ^ 2 * (lam : ℝ) +
          (c₀ : ℝ) * (Khat x0 (j + 1) : ℝ) ^ 2 * Real.logb 2 (Khat x0 (j + 1) : ℝ) + 1) →
      (2 : ℝ) ^ (e * (Khat x0 j : ℝ) ^ 2 * (lam' : ℝ)) * Mfac Chat (Khat x0 j) lam' *
          (2 : ℝ) ^ ((lam' : ℝ) / 2 + (ghat x0 j : ℝ) ^ 3 * (lam : ℝ) +
            (c₀ : ℝ) * (lam0P x0 j : ℝ)) *
          (2 : ℝ) ^ (qP c₀ x0 j * (Khat x0 (j + 1) : ℝ) ^ 2 * (lam : ℝ)) *
          (2 * (lam0P x0 j : ℝ)) ^ ((c₀ : ℝ) * (Khat x0 (j + 1) : ℝ) ^ 2 / 4) *
          (Khat x0 j : ℝ) ^ (ghat x0 j) *
          ((Khat x0 (j + 1) : ℝ) * ((lam : ℝ) + 1)) ^ (3 : ℝ) ≤
        (2 : ℝ) ^ (((1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j) * e + qP c₀ x0 j +
            3 / (Khat x0 j : ℝ)) * (Khat x0 (j + 1) : ℝ) ^ 2 * (lam : ℝ)) *
          Mfac Chat (Khat x0 (j + 1)) lam := by
  refine ⟨4 * (c₀ : ℝ) + 20, by
    have : (0 : ℝ) ≤ (c₀ : ℝ) := Nat.cast_nonneg _
    linarith, ?_⟩
  intro Chat hChat j lam lam' hlam hlam' e he he1 h1 h2
  have hKn : 0 < Khat x0 j := lt_of_lt_of_le (by norm_num) (two_le_Khat x0 j (by omega))
  have hK'n : 0 < Khat x0 (j + 1) := lt_of_lt_of_le (by norm_num) (two_le_Khat x0 (j + 1) (by omega))
  have hKpos : (0 : ℝ) < (Khat x0 j : ℝ) := by exact_mod_cast hKn
  have hK'pos : (0 : ℝ) < (Khat x0 (j + 1) : ℝ) := by exact_mod_cast hK'n
  have hlamR : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hlam'R : (1 : ℝ) ≤ (lam' : ℝ) := by exact_mod_cast hlam'
  have hl0 : (0 : ℝ) < 2 * (lam0P x0 j : ℝ) := by
    have : (0 : ℝ) < (lam0P x0 j : ℝ) := by
      have : 0 < lam0P x0 j := by simp [lam0P]
      exact_mod_cast this
    linarith
  have hLam1 : (0 : ℝ) < (Khat x0 (j + 1) : ℝ) * ((lam : ℝ) + 1) := by positivity
  rw [A3_Mfac_eq Chat hKn lam', A3_Mfac_eq Chat hK'n lam, A3_rpow_two hl0,
    A3_rpow_two hLam1, ← Real.rpow_natCast (Khat x0 j : ℝ) (ghat x0 j), A3_rpow_two hKpos]
  simp only [← Real.rpow_add (show (0 : ℝ) < 2 by norm_num)]
  rw [Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  -- the ingredients
  obtain ⟨-, -, -, hlog2, hc₀Z⟩ := params_g c₀ x0 hx hc j
  have hKge2 : (2 : ℝ) ≤ (Khat x0 j : ℝ) := by exact_mod_cast two_le_Khat x0 j (by omega)
  have hK'ge2 : (2 : ℝ) ≤ (Khat x0 (j + 1) : ℝ) := by
    exact_mod_cast two_le_Khat x0 (j + 1) (by omega)
  have hc₀nn : (0 : ℝ) ≤ (c₀ : ℝ) := Nat.cast_nonneg _
  have hKK' : 16 * (Khat x0 j : ℝ) ^ 2 ≤ (Khat x0 (j + 1) : ℝ) := A3_Khat_succ_ge x0 j hx
  have hc₀K' : (c₀ : ℝ) ≤ (Khat x0 (j + 1) : ℝ) := A3_c0_le_Khat c₀ x0 (j + 1) hc
  have hR : 1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j ≤ 1 := A3_coef_le_one c₀ x0 j hx hc
  have hLznn : (0 : ℝ) ≤ Real.logb 2 (2 * (lam0P x0 j : ℝ)) := by
    refine Real.logb_nonneg (by norm_num) ?_
    have h1 : (1 : ℝ) ≤ (lam0P x0 j : ℝ) := by
      have : 1 ≤ lam0P x0 j := Nat.one_le_two_pow
      exact_mod_cast this
    linarith
  have hLKpK' : Real.logb 2 (Khat x0 (j + 1) : ℝ) ≤ (Khat x0 (j + 1) : ℝ) :=
    A3_logb_Khat_le x0 (j + 1)
  have hK'lam : (Khat x0 (j + 1) : ℝ) ≤ (Khat x0 (j + 1) : ℝ) * ((lam : ℝ) + 1) := by
    nlinarith
  have hLKpL : Real.logb 2 (Khat x0 (j + 1) : ℝ) ≤
      Real.logb 2 ((Khat x0 (j + 1) : ℝ) * ((lam : ℝ) + 1)) :=
    Real.logb_le_logb_of_le (by norm_num) hK'pos hK'lam
  have hLLam : (1 : ℝ) ≤ Real.logb 2 ((Khat x0 (j + 1) : ℝ) * ((lam : ℝ) + 1)) := by
    have h2 : (2 : ℝ) ≤ (Khat x0 (j + 1) : ℝ) * ((lam : ℝ) + 1) := by nlinarith
    calc (1 : ℝ) = Real.logb 2 2 := by simp
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
  -- the bound on `λ'`
  have hlamp : (Khat x0 j : ℝ) * ((lam' : ℝ) + 1) ≤
      ((Khat x0 (j + 1) : ℝ) * ((lam : ℝ) + 1)) ^ 6 :=
    A3_lamp_bound hc₀nn hR hKge2 hK'ge2 hlamR hlam'R hKK' hc₀K' hLznn hlog2 hLKpK' h1
  have hLs : Real.logb 2 ((Khat x0 j : ℝ) * ((lam' : ℝ) + 1)) ≤
      6 * Real.logb 2 ((Khat x0 (j + 1) : ℝ) * ((lam : ℝ) + 1)) := by
    have hp : (0 : ℝ) < (Khat x0 j : ℝ) * ((lam' : ℝ) + 1) := by positivity
    have hmono := Real.logb_le_logb_of_le (b := 2) (by norm_num) hp hlamp
    rw [Real.logb_pow] at hmono
    push_cast at hmono
    linarith
  have hGL : (ghat x0 j : ℝ) * Real.logb 2 (Khat x0 j : ℝ) ≤ (Khat x0 (j + 1) : ℝ) :=
    A3_ghat_logb_le x0 j
  linarith [A3_exponent (Chat := Chat) (c₀ := (c₀ : ℝ)) (e := e)
    (R := 1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j) (q := qP c₀ x0 j)
    (K := (Khat x0 j : ℝ)) (K' := (Khat x0 (j + 1) : ℝ)) (G := (ghat x0 j : ℝ))
    (Z := (lam0P x0 j : ℝ)) (L := (lam : ℝ)) (L' := (lam' : ℝ))
    (Ls := Real.logb 2 ((Khat x0 j : ℝ) * ((lam' : ℝ) + 1)))
    (LLam := Real.logb 2 ((Khat x0 (j + 1) : ℝ) * ((lam : ℝ) + 1)))
    (Lz := Real.logb 2 (2 * (lam0P x0 j : ℝ))) (LKp := Real.logb 2 (Khat x0 (j + 1) : ℝ))
    (LKj := Real.logb 2 (Khat x0 j : ℝ))
    hChat hc₀nn he he1 (qP_nonneg c₀ x0 j) hKge2 hK'ge2 hlamR hlam'R hKK' hc₀Z hLznn hlog2
    hLKpL hLLam hLs hGL h1 h2]

end RingCSP.LastA
