module

public import RingCSP.Par.ParDefs

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

private lemma two_le_L {x : ℝ} (hx : 0 ≤ x) : 2 ≤ Real.logb 2 (x + 4) := by
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]; simp
  have := Real.logb_le_logb_of_le (b := 2) (x := 4) (y := x + 4) (by norm_num) (by norm_num)
    (by linarith)
  linarith

private lemma one_le_LL {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.logb 2 (Real.logb 2 (x + 4)) := by
  rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (two_le_L hx)

private lemma logb_le_three_sqrt {y : ℝ} (hy : 0 < y) : Real.logb 2 y ≤ 3 * Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h1 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt hy.le]; ring
  have h2 := Real.log_le_sub_one_of_pos hs
  have hl := Real.log_two_gt_d9
  have hl0 : 0 < Real.log 2 := by linarith
  rw [Real.logb, div_le_iff₀ hl0]
  nlinarith

private lemma LL_div_le {x : ℝ} (hx : 0 ≤ x) :
    Real.logb 2 (Real.logb 2 (x + 4)) / Real.sqrt (Real.logb 2 (x + 4)) ≤ 3 := by
  have hL := two_le_L hx
  have hs : 0 < Real.sqrt (Real.logb 2 (x + 4)) := Real.sqrt_pos.mpr (by linarith)
  rw [div_le_iff₀ hs]
  exact logb_le_three_sqrt (by linarith)

/-- `x / √log₂(x+4)` is monotone on `[0, ∞)`. -/
private lemma div_sqrtL_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / Real.sqrt (Real.logb 2 (x + 4)) ≤ y / Real.sqrt (Real.logb 2 (y + 4)) := by
  have hy : 0 ≤ y := hx.trans hxy
  have hLx := two_le_L hx
  have hLy := two_le_L hy
  -- core: x² log(y+4) ≤ y² log(x+4)
  set a := Real.log (x + 4)
  have ha : 1 ≤ a := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h := Real.log_two_gt_d9
    have : Real.log 4 ≤ a := Real.log_le_log (by norm_num) (by linarith)
    linarith
  set d := Real.log (y + 4) - a
  have hd0 : 0 ≤ d := by
    have : a ≤ Real.log (y + 4) := Real.log_le_log (by linarith) (by linarith)
    simp only [d]; linarith
  have hd : d * (x + 4) ≤ y - x := by
    have h := Real.log_le_sub_one_of_pos (x := (y + 4) / (x + 4)) (by positivity)
    rw [Real.log_div (by linarith) (by linarith)] at h
    have : (y + 4) / (x + 4) - 1 = (y - x) / (x + 4) := by field_simp; ring
    rw [this, le_div_iff₀ (by linarith)] at h
    exact h
  have core : x ^ 2 * Real.log (y + 4) ≤ y ^ 2 * a := by
    have e : Real.log (y + 4) = a + d := by simp only [d]; ring
    rw [e]
    have h1 : x ^ 2 * d ≤ x * (y - x) := by nlinarith [mul_nonneg hx hd0]
    have h2 : 0 ≤ (y - x) * (x * (a - 1) + y * a) :=
      mul_nonneg (sub_nonneg.mpr hxy) (by nlinarith)
    nlinarith
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have core2 : x ^ 2 * Real.logb 2 (y + 4) ≤ y ^ 2 * Real.logb 2 (x + 4) := by
    simp only [Real.logb]
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right core hl0.le
  have sx : 0 < Real.sqrt (Real.logb 2 (x + 4)) := Real.sqrt_pos.mpr (by linarith)
  have sy : 0 < Real.sqrt (Real.logb 2 (y + 4)) := Real.sqrt_pos.mpr (by linarith)
  rw [div_le_div_iff₀ sx sy]
  have := Real.sqrt_le_sqrt core2
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hx,
    Real.sqrt_sq hy] at this
  exact this

private lemma L_mul_le (b n : ℕ) :
    Real.logb 2 (((b + 1) * n : ℕ) + 4 : ℝ) ≤
      (Real.logb 2 ((b : ℝ) + 1) + 1) * Real.logb 2 ((n : ℝ) + 4) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hL := two_le_L hn
  have hlb : 0 ≤ Real.logb 2 ((b : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have h1 : Real.logb 2 (((b + 1) * n : ℕ) + 4 : ℝ) ≤ Real.logb 2 (((b : ℝ) + 1) * ((n : ℝ) + 4)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by push_cast; nlinarith)
  rw [Real.logb_mul (by positivity) (by positivity)] at h1
  nlinarith

private lemma LL_mul_le (b n : ℕ) :
    Real.logb 2 (Real.logb 2 (((b + 1) * n : ℕ) + 4 : ℝ)) ≤
      (Real.logb 2 (Real.logb 2 ((b : ℝ) + 1) + 1) + 1) *
        Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hL := two_le_L hn
  have hLM := two_le_L (Nat.cast_nonneg (α := ℝ) ((b + 1) * n))
  have hLL := one_le_LL hn
  have hlb : 0 ≤ Real.logb 2 ((b : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have hA : 0 ≤ Real.logb 2 (Real.logb 2 ((b : ℝ) + 1) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) (L_mul_le b n)
  rw [Real.logb_mul (by positivity) (by positivity)] at h1
  nlinarith

private lemma n_le_two_rpow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ (10 * rateS n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp only [Nat.cast_zero]; positivity
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL := two_le_L (x := (n : ℝ)) (by linarith)
  have hL3 : Real.logb 2 ((n : ℝ) + 4) ≤ 15 * n := by
    have h := logb_le_three_sqrt (y := (n : ℝ) + 4) (by linarith)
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

theorem rateS_nonneg (n : ℕ) : 0 ≤ rateS n := by
  unfold rateS; positivity

theorem rateS_le_rateLL (n : ℕ) : rateS n ≤ rateLL n := by
  unfold rateS rateLL
  have h := one_le_LL (Nat.cast_nonneg (α := ℝ) n)
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem rate_wr (b : ℕ) (c' : ℝ) (hc' : 0 < c') :
    ∃ C : ℝ, 0 < C ∧ ∀ n N : ℕ, N ≤ (b + 1) * n →
      wrBound c' N 1 + 2 * n ≤ C * (2 : ℝ) ^ (C * rateLL n) := by
  set B : ℝ := Real.logb 2 (Real.logb 2 ((b : ℝ) + 1) + 1) + 1 with hB
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Real.logb 2 ((b : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by linarith)
    have : 0 ≤ Real.logb 2 (Real.logb 2 ((b : ℝ) + 1) + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  set K : ℝ := c' * ((b : ℝ) + 1) * B with hK
  set C : ℝ := max ((2 : ℝ) ^ (3 * c') + 2) (max K 10) with hC
  have hC1 : (2 : ℝ) ^ (3 * c') + 2 ≤ C := le_max_left _ _
  have hCK : K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC10 : (10 : ℝ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, by linarith, fun n N hNM => ?_⟩
  set r := rateLL n with hr
  have hr0 : 0 ≤ r := (rateS_nonneg n).trans (rateS_le_rateLL n)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set M : ℕ := (b + 1) * n with hMdef
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hMc : (M : ℝ) = ((b : ℝ) + 1) * n := by simp [hMdef]
  have hNMr : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hnM : (n : ℝ) ≤ M := by rw [hMc]; nlinarith
  have hLN := two_le_L hN
  have hLn := two_le_L hn
  have hLM := two_le_L hM
  have hLLN := one_le_LL hN
  have sN : 0 < Real.sqrt (Real.logb 2 ((N : ℝ) + 4)) := Real.sqrt_pos.mpr (by linarith)
  have sn : 0 < Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := Real.sqrt_pos.mpr (by linarith)
  -- the exponent
  have hE : c' * ((N : ℝ) + ((1 : ℕ) : ℝ)) * Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((N : ℝ) + 4)) ≤ 3 * c' + K * r := by
    have split : c' * ((N : ℝ) + ((1 : ℕ) : ℝ)) * Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((N : ℝ) + 4)) =
        c' * ((N : ℝ) / Real.sqrt (Real.logb 2 ((N : ℝ) + 4)) *
          Real.logb 2 (Real.logb 2 ((N : ℝ) + 4))) +
        c' * (Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) / Real.sqrt (Real.logb 2 ((N : ℝ) + 4))) := by
      push_cast; field_simp
    rw [split]
    have h3 := LL_div_le hN
    have hLLmono : Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) ≤
        Real.logb 2 (Real.logb 2 ((M : ℝ) + 4)) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith)
        (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith))
    have hdiv1 := div_sqrtL_mono hN hNMr
    have hdiv2 : (M : ℝ) / Real.sqrt (Real.logb 2 ((M : ℝ) + 4)) ≤
        ((b : ℝ) + 1) * ((n : ℝ) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) := by
      rw [← mul_div_assoc, ← hMc]
      apply div_le_div_of_nonneg_left hM sn
      exact Real.sqrt_le_sqrt (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith))
    have hLLM := LL_mul_le b n
    rw [← hMdef] at hLLM
    have hprod : (N : ℝ) / Real.sqrt (Real.logb 2 ((N : ℝ) + 4)) *
        Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) ≤
        (((b : ℝ) + 1) * ((n : ℝ) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4)))) *
          (B * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4))) := by
      apply mul_le_mul (hdiv1.trans hdiv2) (hLLmono.trans hLLM) (by linarith) (by positivity)
    have hreq : (((b : ℝ) + 1) * ((n : ℝ) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4)))) *
          (B * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4))) = ((b : ℝ) + 1) * B * r := by
      rw [hr, rateLL]; field_simp
    rw [hreq] at hprod
    have : c' * (N / Real.sqrt (Real.logb 2 (N + 4)) * Real.logb 2 (Real.logb 2 (N + 4))) ≤
        c' * (((b : ℝ) + 1) * B * r) := mul_le_mul_of_nonneg_left hprod hc'.le
    have : c' * (Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) / Real.sqrt (Real.logb 2 ((N : ℝ) + 4)))
        ≤ c' * 3 := mul_le_mul_of_nonneg_left h3 hc'.le
    rw [hK]; nlinarith
  have hW : wrBound c' N 1 ≤ (2 : ℝ) ^ (3 * c') * (2 : ℝ) ^ (C * r) := by
    rw [wrBound, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : K * r ≤ C * r := mul_le_mul_of_nonneg_right hCK hr0
    linarith
  have h2n : 2 * (n : ℝ) ≤ 2 * (2 : ℝ) ^ (C * r) := by
    have h1 := n_le_two_rpow n
    have h2 : (2 : ℝ) ^ (10 * rateS n) ≤ (2 : ℝ) ^ (C * r) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul hC10 (rateS_le_rateLL n) (rateS_nonneg n) (by linarith))
    linarith
  have hpos : 0 ≤ (2 : ℝ) ^ (C * r) := by positivity
  have : ((2 : ℝ) ^ (3 * c') + 2) * (2 : ℝ) ^ (C * r) ≤ C * (2 : ℝ) ^ (C * r) :=
    mul_le_mul_of_nonneg_right hC1 hpos
  nlinarith

end RingCSP.Par
