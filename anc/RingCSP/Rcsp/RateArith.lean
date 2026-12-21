module

public import RingCSP.Rcsp.IterArith

@[expose] public section

namespace RingCSP.Rcsp

/-- `K_j = 2^{8 · 12^j}`. -/
theorem Kseq_eq (j : ℕ) : Kseq j = 2 ^ (8 * 12 ^ j) := by
  induction j with
  | zero => norm_num [Kseq]
  | succ j ih =>
    rw [Kseq, ih, ← pow_mul]
    congr 1
    ring

/-- `log₂ y ≤ 3√y` for `y ≥ 1`. -/
private lemma logb_two_le_sqrt {y : ℝ} (hy : 1 ≤ y) : Real.logb 2 y ≤ 3 * Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 (by linarith)
  have hlog : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt (by linarith)]; ring
  have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hs
  have h2 := Real.log_two_gt_d9
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith [mul_pos hs (show (0:ℝ) < Real.log 2 - 2 / 3 by linarith)]

/-- `log₂(L+1) · log₂(2+L) ≤ 9(L+2)` for `L ≥ 1`. -/
private lemma logb_prod_le {L : ℝ} (hL : 1 ≤ L) :
    Real.logb 2 (L + 1) * Real.logb 2 (2 + L) ≤ 9 * (L + 2) := by
  have hb0 : 0 ≤ Real.logb 2 (2 + L) := Real.logb_nonneg one_lt_two (by linarith)
  have ha := logb_two_le_sqrt (show (1:ℝ) ≤ L + 1 by linarith)
  have hb := logb_two_le_sqrt (show (1:ℝ) ≤ 2 + L by linarith)
  have hs2 : Real.sqrt (L + 1) ^ 2 = L + 1 := Real.sq_sqrt (by linarith)
  have ht2 : Real.sqrt (2 + L) ^ 2 = 2 + L := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ 3 * Real.sqrt (L + 1) := by positivity
  have hm := mul_le_mul ha hb hb0 hs0
  nlinarith [sq_nonneg (Real.sqrt (L + 1) - Real.sqrt (2 + L))]

/-- `2^{n} ≥ X`-type bound in `ℕ`: `1538 X ≤ 2^{88 X}` for `X ≥ 1`. -/
private lemma nat_pow_bound (X : ℕ) (hX : 1 ≤ X) : 1538 * X ≤ 2 ^ (88 * X) := by
  have h1 : X < 2 ^ X := Nat.lt_two_pow_self
  have h2 : 2 ^ (X + 11) ≤ 2 ^ (88 * X) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (X + 11) = 2 ^ X * 2048 := by rw [pow_add]; norm_num
  nlinarith

/-- The level `j` with `128 · 12^j ≤ n < 128 · 12^{j+1}`, for `n ≥ 128`. -/
private lemma choose_j {n : ℝ} (hn : 128 ≤ n) :
    ∃ j : ℕ, 128 * (12:ℝ) ^ j ≤ n ∧ n < 1536 * (12:ℝ) ^ j := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊n / 128⌋₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by
    rw [hm]
    exact Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by norm_num)]; linarith)
  have hmle : (m:ℝ) ≤ n / 128 := by
    rw [hm]; exact Nat.floor_le (by linarith)
  have hmlt : n / 128 < (m:ℝ) + 1 := by
    rw [hm]; exact Nat.lt_floor_add_one _
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = Nat.log 12 m := ⟨_, rfl⟩
  have hA : 12 ^ j ≤ m := by rw [hj]; exact Nat.pow_log_le_self 12 (by omega)
  have hB : m < 12 ^ j * 12 := by
    rw [← pow_succ, hj]; exact Nat.lt_pow_succ_log_self (by norm_num) m
  have hB2 : m + 1 ≤ 12 ^ j * 12 := hB
  refine ⟨j, ?_, ?_⟩
  · have hA' : (12:ℝ) ^ j ≤ m := by exact_mod_cast hA
    linarith
  · have hB' : (m:ℝ) + 1 ≤ (12:ℝ) ^ j * 12 := by exact_mod_cast hB2
    linarith

theorem rate_choice : ∃ c : ℝ, 0 < c ∧ ∀ L B : ℝ, 1 ≤ B → B ≤ L →
    4 * L ≤ c * L / (Real.logb 2 (2 + L / B)) ^ ((1 : ℝ) / 61) ∨
    ∃ j : ℕ, (3 * eseq j + 2 / ((Kseq j : ℕ) : ℝ) ^ 2) * L + 8 * ((Kseq j : ℕ) : ℝ) ^ 5 * B +
        2 * Real.logb 2 (L + 1) ≤ c * L / (Real.logb 2 (2 + L / B)) ^ ((1 : ℝ) / 61) := by
  refine ⟨1000, by norm_num, fun L B hB hBL => ?_⟩
  have hL1 : 1 ≤ L := le_trans hB hBL
  have hBpos : 0 < B := by linarith
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = L / B := ⟨_, rfl⟩
  rw [← hℓ]
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ, le_div_iff₀ hBpos]; linarith
  have hℓL : ℓ ≤ L := by rw [hℓ]; exact div_le_self hL0 hB
  have hℓpos : 0 < ℓ := by linarith
  have hBℓ : ℓ * B = L := by rw [hℓ]; field_simp
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Real.logb 2 ℓ := ⟨_, rfl⟩
  have h2n : (2:ℝ) ^ n = ℓ := by
    rw [hn]; exact Real.rpow_logb (by norm_num) (by norm_num) hℓpos
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.logb 2 (2 + ℓ) := ⟨_, rfl⟩
  rw [← hΛ]
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]
    linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛn : Λ ≤ n + 2 := by
    rw [hΛ, Real.logb_le_iff_le_rpow one_lt_two (by linarith), Real.rpow_add (by norm_num),
      h2n, Real.rpow_two]
    nlinarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Λ ^ ((1:ℝ) / 61) := ⟨_, rfl⟩
  rw [← hR]
  have hR0 : 0 ≤ R := by rw [hR]; exact Real.rpow_nonneg hΛ0 _
  have hR1 : 1 ≤ R := by rw [hR]; exact Real.one_le_rpow hΛ1 (by norm_num)
  have hRΛ : R ≤ Λ := by
    rw [hR]
    calc Λ ^ ((1:ℝ) / 61) ≤ Λ ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hΛ1 (by norm_num)
      _ = Λ := Real.rpow_one Λ
  have hR61 : R ^ 61 = Λ := by
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hΛ0]
    norm_num
  have hΛL : Λ ≤ Real.logb 2 (2 + L) := by
    rw [hΛ]
    exact (Real.logb_le_logb one_lt_two (by linarith) (by linarith)).2 (by linarith)
  by_cases hcase : n < 128
  · left
    rw [le_div_iff₀ (by linarith)]
    have hR130 : R ≤ 130 := by linarith
    nlinarith
  · right
    obtain ⟨j, hj1, hj2⟩ := choose_j (not_lt.1 hcase)
    refine ⟨j, ?_⟩
    rw [le_div_iff₀ (by linarith)]
    have hX1 : (1:ℝ) ≤ (12:ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hK : ((Kseq j : ℕ) : ℝ) = (2:ℝ) ^ (8 * 12 ^ j) := by
      rw [Kseq_eq]; norm_num
    have hKnat : 8 * 12 ^ j ≤ Kseq j := by
      rw [Kseq_eq]; exact Nat.lt_two_pow_self.le
    have hK8 : 8 * (12:ℝ) ^ j ≤ ((Kseq j : ℕ) : ℝ) := by exact_mod_cast hKnat
    have hK1 : (1:ℝ) ≤ ((Kseq j : ℕ) : ℝ) := by linarith
    have hK5 : ((Kseq j : ℕ) : ℝ) ^ 5 = (2:ℝ) ^ (40 * 12 ^ j) := by
      rw [hK, ← pow_mul]; congr 1; ring
    have hpow : (2:ℝ) ^ (128 * 12 ^ j) ≤ ℓ := by
      have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
        (show ((128 * 12 ^ j : ℕ) : ℝ) ≤ n by push_cast; linarith)
      rw [Real.rpow_natCast, h2n] at h
      exact h
    have hnat := nat_pow_bound (12 ^ j) (Nat.one_le_pow _ _ (by norm_num))
    have hR88' : (1538:ℝ) * (12:ℝ) ^ j ≤ (2:ℝ) ^ (88 * 12 ^ j) := by exact_mod_cast hnat
    have hR88 : R ≤ (2:ℝ) ^ (88 * 12 ^ j) := by linarith
    have hΛX : Λ ≤ 1538 * (12:ℝ) ^ j := by linarith
    -- the decay of `0.96^j · R`
    have h96 : (0.96:ℝ) ^ 61 ≤ 1 / 12 := by norm_num
    have hT1 : (0.96:ℝ) ^ j * R < 2 := by
      have hpow61 : ((0.96:ℝ) ^ j) ^ 61 ≤ 1 / (12:ℝ) ^ j := by
        calc ((0.96:ℝ) ^ j) ^ 61 = ((0.96:ℝ) ^ 61) ^ j := by
              rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ ((1:ℝ) / 12) ^ j := pow_le_pow_left₀ (by norm_num) h96 j
          _ = 1 / (12:ℝ) ^ j := by rw [div_pow, one_pow]
      have hXne : (12:ℝ) ^ j ≠ 0 := by positivity
      have hy61 : ((0.96:ℝ) ^ j * R) ^ 61 ≤ 1538 := by
        rw [mul_pow, hR61]
        calc ((0.96:ℝ) ^ j) ^ 61 * Λ ≤ (1 / (12:ℝ) ^ j) * Λ :=
              mul_le_mul_of_nonneg_right hpow61 hΛ0
          _ ≤ (1 / (12:ℝ) ^ j) * (1538 * (12:ℝ) ^ j) :=
              mul_le_mul_of_nonneg_left hΛX (by positivity)
          _ = 1538 := by field_simp
      by_contra hcon
      rw [not_lt] at hcon
      have h2 : (2:ℝ) ^ 61 ≤ ((0.96:ℝ) ^ j * R) ^ 61 := pow_le_pow_left₀ (by norm_num) hcon 61
      linarith
    -- the first term
    have h3 : 3 * eseq j * R ≤ 3.06 := by
      have he := mul_le_mul_of_nonneg_right (eseq_le j) hR0
      nlinarith
    have h3L : 3 * eseq j * R * L ≤ 3.06 * L := mul_le_mul_of_nonneg_right h3 hL0
    -- the second term
    have hK2 : 8 * (12:ℝ) ^ j ≤ ((Kseq j : ℕ) : ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hK1 (show (0:ℝ) ≤ ((Kseq j : ℕ) : ℝ) by linarith)]
    have hbK : 2 / ((Kseq j : ℕ) : ℝ) ^ 2 * R ≤ 576 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos (by linarith) 2)]
      linarith
    have hbK' : 2 / ((Kseq j : ℕ) : ℝ) ^ 2 * R * L ≤ 576 * L :=
      mul_le_mul_of_nonneg_right hbK hL0
    -- the third term
    have hc' : (2:ℝ) ^ (40 * 12 ^ j) * R * B ≤ L := by
      calc (2:ℝ) ^ (40 * 12 ^ j) * R * B
          ≤ (2:ℝ) ^ (40 * 12 ^ j) * (2:ℝ) ^ (88 * 12 ^ j) * B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR88 (by positivity)) hBpos.le
        _ = (2:ℝ) ^ (128 * 12 ^ j) * B := by
            rw [← pow_add, show 40 * 12 ^ j + 88 * 12 ^ j = 128 * 12 ^ j by ring]
        _ ≤ ℓ * B := mul_le_mul_of_nonneg_right hpow hBpos.le
        _ = L := hBℓ
    have h_c : 8 * ((Kseq j : ℕ) : ℝ) ^ 5 * B * R ≤ 8 * L := by
      rw [hK5]; linarith
    -- the fourth term
    have hRb : R ≤ Real.logb 2 (2 + L) := le_trans hRΛ hΛL
    have hlogL : 0 ≤ Real.logb 2 (L + 1) := Real.logb_nonneg one_lt_two (by linarith)
    have hd1 : Real.logb 2 (L + 1) * R ≤ Real.logb 2 (L + 1) * Real.logb 2 (2 + L) :=
      mul_le_mul_of_nonneg_left hRb hlogL
    have hd2 := logb_prod_le hL1
    have h_d : 2 * Real.logb 2 (L + 1) * R ≤ 54 * L := by linarith
    nlinarith [h3L, hbK', h_c, h_d]

end RingCSP.Rcsp
