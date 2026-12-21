module

public import RingCSP.Par.RateLL

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

-- Private copies of the helpers of `RateLL` (those are `private` there).

private lemma rs_two_le_L {x : ℝ} (hx : 0 ≤ x) : 2 ≤ Real.logb 2 (x + 4) := by
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]; simp
  have := Real.logb_le_logb_of_le (b := 2) (x := 4) (y := x + 4) (by norm_num) (by norm_num)
    (by linarith)
  linarith

private lemma rs_logb_le_three_sqrt {y : ℝ} (hy : 0 < y) : Real.logb 2 y ≤ 3 * Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h1 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt hy.le]; ring
  have h2 := Real.log_le_sub_one_of_pos hs
  have hl := Real.log_two_gt_d9
  have hl0 : 0 < Real.log 2 := by linarith
  rw [Real.logb, div_le_iff₀ hl0]
  nlinarith

private lemma rs_n_le_two_rpow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ (10 * rateS n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp only [Nat.cast_zero]; positivity
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL := rs_two_le_L (x := (n : ℝ)) (by linarith)
  have hL3 : Real.logb 2 ((n : ℝ) + 4) ≤ 15 * n := by
    have h := rs_logb_le_three_sqrt (y := (n : ℝ) + 4) (by linarith)
    have : Real.sqrt ((n : ℝ) + 4) ≤ (n : ℝ) + 4 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  set s := rateS n with hs
  have hs0 : 0 ≤ s := by rw [hs, rateS]; positivity
  have hs2 : s ^ 2 * Real.logb 2 ((n : ℝ) + 4) = (n : ℝ) ^ 2 := by
    rw [hs, rateS, div_pow, Real.sq_sqrt (by linarith)]
    field_simp
  have hsn : (n : ℝ) ≤ 15 * s ^ 2 := by nlinarith
  have hl := Real.log_two_gt_d9
  rw [Real.rpow_def_of_pos (by norm_num)]
  have he := Real.quadratic_le_exp_of_nonneg (x := Real.log 2 * (10 * s)) (by positivity)
  have hl2 : 0.48 ≤ Real.log 2 ^ 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right hl2 (sq_nonneg s)
  have h4 : 0 ≤ Real.log 2 * (10 * s) := by positivity
  nlinarith

theorem poly_le_rateS (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ a ≤ C * (2 : ℝ) ^ (C * rateS n) := by
  have h2a : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set C : ℝ := (2 : ℝ) ^ a + 10 * a + 1 with hC
  clear_value C
  have hC0 : 0 < C := by rw [hC]; linarith
  refine ⟨C, hC0, fun n => ?_⟩
  have hs0 : 0 ≤ rateS n := rateS_nonneg n
  have h1 := rs_n_le_two_rpow n
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * rateS n) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hnp : (n : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ (10 * rateS n) := by linarith
  have h2 : ((n : ℝ) + 1) ^ a ≤ (2 * (2 : ℝ) ^ (10 * rateS n)) ^ a :=
    pow_le_pow_left₀ (by positivity) hnp a
  have h3 : (2 * (2 : ℝ) ^ (10 * rateS n)) ^ a
      = (2 : ℝ) ^ a * (2 : ℝ) ^ (10 * (a : ℝ) * rateS n) := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (10 * rateS n)) a,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) a]
    congr 2
    ring
  have h4 : (2 : ℝ) ^ (10 * (a : ℝ) * rateS n) ≤ (2 : ℝ) ^ (C * rateS n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hs0)
  have h5 : (2 : ℝ) ^ a ≤ C := by rw [hC]; linarith
  calc ((n : ℝ) + 1) ^ a ≤ (2 : ℝ) ^ a * (2 : ℝ) ^ (10 * (a : ℝ) * rateS n) := by
        rw [← h3]; exact h2
    _ ≤ C * (2 : ℝ) ^ (C * rateS n) :=
        mul_le_mul h5 h4 (by positivity) hC0.le

theorem rate_sqrt (a k : ℕ) (hk : 1 ≤ k) (c' : ℝ) (hc' : 0 < c') :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (L B : ℝ), (n : ℝ) ≤ L → L ≤ a * n → 0 < B → B ≤ k →
      (2 : ℝ) ^ (c' * L / Real.sqrt (Real.logb 2 (2 + L / B))) ≤
        C * (2 : ℝ) ^ (C * rateS n) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hca : 0 ≤ c' * a := mul_nonneg hc'.le ha0
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (k : ℝ) + 1 := ⟨_, rfl⟩
  have hK1 : 2 ≤ K := by rw [hK]; linarith
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = c' * a * (K ^ 2 + 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hpM : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (2 : ℝ) ^ M + M + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; linarith
  refine ⟨C, hC0, fun n L B hnL hLa hB0 hBk => ?_⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hL0 : 0 ≤ L := by linarith
  -- `q = L / B`, `k q ≥ n`, and `X = 2 + q ≥ (n+4)/K`
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = L / B := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg hL0 hB0.le
  have hBq : (B : ℝ) * q = L := by rw [hq]; field_simp
  have hkq : (n : ℝ) ≤ k * q := by
    nlinarith [mul_le_mul_of_nonneg_right hBk hq0]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 + q := ⟨_, rfl⟩
  have hXq : Real.logb 2 (2 + q) = Real.logb 2 X := by rw [hX]
  rw [← hq, hXq]
  have hX2 : 2 ≤ X := by rw [hX]; linarith
  have hXK : ((n : ℝ) + 4) / K ≤ X := by
    rw [div_le_iff₀ (by linarith)]
    have : X * K = 2 * k + 2 + k * q + q := by rw [hX, hK]; ring
    rw [this]; linarith
  have hLX : 1 ≤ Real.logb 2 X := by
    have := Real.logb_le_logb_of_le (b := 2) (x := 2) (y := X) (by norm_num) (by norm_num) hX2
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hu1 : 1 ≤ Real.sqrt (Real.logb 2 X) := by
    have := Real.sqrt_le_sqrt hLX
    rwa [Real.sqrt_one] at this
  have hupos : 0 < Real.sqrt (Real.logb 2 X) := by linarith
  have hs0 : 0 ≤ rateS n := rateS_nonneg n
  have hE : c' * L / Real.sqrt (Real.logb 2 X) ≤ M + M * rateS n := by
    by_cases hY : K ^ 2 ≤ (n : ℝ) + 4
    · -- large `n`: `X ≥ √Y`, so `log₂ X ≥ log₂ Y / 2`
      have hY0 : 0 < (n : ℝ) + 4 := by linarith
      have hY1 : (1 : ℝ) < (n : ℝ) + 4 := by linarith
      have hKs : K ≤ Real.sqrt ((n : ℝ) + 4) := by
        have := Real.sqrt_le_sqrt hY
        rwa [Real.sqrt_sq hK0] at this
      have hsqY : Real.sqrt ((n : ℝ) + 4) ≤ ((n : ℝ) + 4) / K := by
        rw [le_div_iff₀ (by linarith)]
        calc Real.sqrt ((n : ℝ) + 4) * K
            ≤ Real.sqrt ((n : ℝ) + 4) * Real.sqrt ((n : ℝ) + 4) :=
              mul_le_mul_of_nonneg_left hKs (Real.sqrt_nonneg _)
          _ = (n : ℝ) + 4 := Real.mul_self_sqrt hY0.le
      have hlogX : Real.logb 2 ((n : ℝ) + 4) / 2 ≤ Real.logb 2 X := by
        have h1 : Real.logb 2 (Real.sqrt ((n : ℝ) + 4)) = Real.logb 2 ((n : ℝ) + 4) / 2 := by
          unfold Real.logb; rw [Real.log_sqrt hY0.le]; ring
        rw [← h1]
        exact Real.logb_le_logb_of_le (by norm_num) (Real.sqrt_pos.mpr hY0)
          (hsqY.trans hXK)
      have hT0 : 0 ≤ Real.logb 2 ((n : ℝ) + 4) :=
        Real.logb_nonneg (by norm_num) hY1.le
      have hTpos : 0 < Real.logb 2 ((n : ℝ) + 4) := Real.logb_pos (by norm_num) hY1
      have hv : Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) ≤ 2 * Real.sqrt (Real.logb 2 X) := by
        have h4 : Real.logb 2 ((n : ℝ) + 4) ≤ (2 * Real.sqrt (Real.logb 2 X)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
          linarith
        have := Real.sqrt_le_sqrt h4
        rwa [Real.sqrt_sq (by positivity)] at this
      have hvpos : 0 < Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := Real.sqrt_pos.mpr hTpos
      have e1 : c' * L / Real.sqrt (Real.logb 2 X) ≤ c' * a * n / Real.sqrt (Real.logb 2 X) :=
        div_le_div_of_nonneg_right (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hLa hc'.le)
          hupos.le
      have e2 : (n : ℝ) / Real.sqrt (Real.logb 2 X) ≤
          2 * ((n : ℝ) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) := by
        rw [show 2 * ((n : ℝ) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4)))
            = (2 * (n : ℝ)) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) by ring,
          div_le_div_iff₀ hupos hvpos]
        linarith [mul_le_mul_of_nonneg_left hv hn]
      have e3 : c' * a * n / Real.sqrt (Real.logb 2 X)
          ≤ c' * a * (2 * ((n : ℝ) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4)))) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left e2 hca
      have hM2 : 2 * (c' * a) ≤ M := by
        have hpos : (0 : ℝ) ≤ c' * a * K ^ 2 := by positivity
        have e : c' * a * (K ^ 2 + 2) = c' * a * K ^ 2 + 2 * (c' * a) := by ring
        rw [hM, e]; linarith
      have hs : rateS n = (n : ℝ) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := rfl
      rw [← hs] at e3
      have h6 : c' * a * (2 * rateS n) ≤ M * rateS n := by
        have := mul_le_mul_of_nonneg_right hM2 hs0
        linarith
      linarith
    · -- small `n`: `c' L / √(log₂ X) ≤ c' L ≤ c' a K²`
      have hnK : (n : ℝ) ≤ K ^ 2 := by linarith [not_le.mp hY]
      have e1 : c' * L / Real.sqrt (Real.logb 2 X) ≤ c' * L :=
        div_le_self (mul_nonneg hc'.le hL0) hu1
      have e2 : c' * L ≤ c' * a * K ^ 2 := by
        calc c' * L ≤ c' * (a * n) := mul_le_mul_of_nonneg_left hLa hc'.le
          _ ≤ c' * (a * K ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnK ha0) hc'.le
          _ = c' * a * K ^ 2 := by ring
      have hM3 : c' * a * K ^ 2 ≤ M := by
        have e : c' * a * (K ^ 2 + 2) = c' * a * K ^ 2 + 2 * (c' * a) := by ring
        rw [hM, e]; linarith [mul_nonneg hc'.le ha0]
      have hMs : 0 ≤ M * rateS n := mul_nonneg hM0 hs0
      linarith
  calc (2 : ℝ) ^ (c' * L / Real.sqrt (Real.logb 2 X))
      ≤ (2 : ℝ) ^ (M + M * rateS n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hE
    _ = (2 : ℝ) ^ M * (2 : ℝ) ^ (M * rateS n) := Real.rpow_add (by norm_num) _ _
    _ ≤ C * (2 : ℝ) ^ (C * rateS n) := by
        apply mul_le_mul
        · rw [hC]; linarith
        · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hs0)
        · positivity
        · exact hC0.le

end RingCSP.Par
