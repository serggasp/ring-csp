module

public import RingCSP.SpecSpaceLogW3
public import RingCSP.SpaceLogW.BetaFor
public import RingCSP.SpaceLogW2.KScale

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpecWRate RingCSPSpecSpaceLogW

/-- Helper (W3): `logb 2 y ≤ 2 y` for `y ≥ 1`. -/
theorem WideArith_logb_le2 {y : ℝ} (hy : 1 ≤ y) : Real.logb 2 y ≤ 2 * y := by
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  nlinarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < y), Real.log_two_gt_d9,
    mul_nonneg (by linarith : (0:ℝ) ≤ y) (by linarith [Real.log_two_gt_d9] : (0:ℝ) ≤ Real.log 2 - 69 / 100)]

/-- Helper (W3): with `q = (√ℓ)^{1/2}` (so `√ℓ = q²`, `ℓ = q⁴`), `logb 2 ℓ ≤ 6 q`. -/
theorem WideArith_loglog_ratio {ℓ : ℝ} (hℓ : 2 ≤ ℓ) :
    ∃ q : ℝ, 1 ≤ q ∧ Real.sqrt ℓ = q ^ 2 ∧ ℓ = q ^ 4 ∧ Real.logb 2 ℓ ≤ 6 * q := by
  have hr0 : 0 ≤ Real.sqrt ℓ := Real.sqrt_nonneg _
  have hr2 : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  have hq0 : 0 ≤ Real.sqrt (Real.sqrt ℓ) := Real.sqrt_nonneg _
  have hq2 : Real.sqrt (Real.sqrt ℓ) ^ 2 = Real.sqrt ℓ := Real.sq_sqrt hr0
  have hr1 : 1 ≤ Real.sqrt ℓ := by nlinarith
  have hq1 : 1 ≤ Real.sqrt (Real.sqrt ℓ) := by nlinarith
  obtain ⟨q, hqdef⟩ : ∃ q, q = Real.sqrt (Real.sqrt ℓ) := ⟨_, rfl⟩
  rw [← hqdef] at hq0 hq2 hq1
  have hsq : Real.sqrt ℓ = q ^ 2 := hq2.symm
  have hℓq : ℓ = q ^ 4 := by
    calc ℓ = Real.sqrt ℓ ^ 2 := hr2.symm
      _ = (q ^ 2) ^ 2 := by rw [hsq]
      _ = q ^ 4 := by ring
  refine ⟨q, hq1, hsq, hℓq, ?_⟩
  have hlog : Real.log ℓ ≤ 4 * q := by
    rw [hℓq, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < q)
    push_cast
    linarith
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  nlinarith [Real.log_two_gt_d9, mul_nonneg (by linarith : (0 : ℝ) ≤ q)
    (by linarith [Real.log_two_gt_d9] : (0 : ℝ) ≤ Real.log 2 - 2 / 3)]

/-- The rate of `cor:linear-constraints`(`it:linear-rate`) is below `2^{ε n}`. -/
theorem linBound_le_exp (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n W : ℕ, 1 ≤ W →
      linBound c n 1 W ≤ C * (2 : ℝ) ^ (ε * n) * ((n : ℝ) * W + 2) ^ c := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 12 * c / ε := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  have hεS : ε * S = 12 * c := by rw [hS]; field_simp
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (2 : ℝ) ^ (S ^ 4) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ε / 2 + 6 * c * A := ⟨_, rfl⟩
  refine ⟨(2 : ℝ) ^ K, by positivity, ?_⟩
  intro n W _hW
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hW' : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hnW : (0 : ℝ) ≤ (n : ℝ) * W := by positivity
  have hℓ : 2 ≤ Real.logb 2 ((n : ℝ) + 4) := RingCSP.SpaceLogW2.KScale_two_le_logb (by linarith)
  obtain ⟨q, hq1, hsq, hℓq, hLq⟩ := WideArith_loglog_ratio hℓ
  have hq0 : 0 < q := by linarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    rw [hR]
    exact div_nonneg (Real.logb_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
  have hRq : R * q ≤ 6 := by
    rw [hR, hsq, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hq0 2)]
    nlinarith [mul_le_mul_of_nonneg_right hLq hq0.le]
  have hE : c * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) = c * ((n : ℝ) + 1) * R := by
    rw [hR]; ring
  have hexp : c * ((n : ℝ) + 1) * R ≤ ε * n + K := by
    by_cases hqS : S ≤ q
    · have hεq : 12 * c ≤ ε * q := by nlinarith [mul_le_mul_of_nonneg_left hqS hε.le]
      have h2c : 2 * c * R ≤ ε := by
        nlinarith [mul_le_mul_of_nonneg_left hRq hc.le, hεq, hq0]
      have h3 : c * ((n : ℝ) + 1) * R ≤ ε / 2 * ((n : ℝ) + 1) := by
        nlinarith [mul_le_mul_of_nonneg_left h2c (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)]
      rw [hK]
      nlinarith [mul_nonneg hε.le hn, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hc.le) hA0.le]
    · have hqS' : q ≤ S := le_of_lt (not_le.mp hqS)
      have hℓS : Real.logb 2 ((n : ℝ) + 4) ≤ S ^ 4 := by
        rw [hℓq]; exact pow_le_pow_left₀ hq0.le hqS' 4
      have hnA : (n : ℝ) + 4 ≤ A := by
        have h1 : (2 : ℝ) ^ (Real.logb 2 ((n : ℝ) + 4)) = (n : ℝ) + 4 :=
          Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
        calc (n : ℝ) + 4 = (2 : ℝ) ^ (Real.logb 2 ((n : ℝ) + 4)) := h1.symm
          _ ≤ (2 : ℝ) ^ (S ^ 4) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hℓS
          _ = A := hA.symm
      have hR6 : R ≤ 6 := by nlinarith
      have h5 : (n : ℝ) + 1 ≤ A := by linarith
      have h6 : c * ((n : ℝ) + 1) * R ≤ c * A * 6 := by
        have := mul_le_mul h5 hR6 hR0 hA0.le
        nlinarith [mul_le_mul_of_nonneg_left this hc.le]
      rw [hK]
      nlinarith [mul_nonneg hε.le hn]
  have h2E : (2 : ℝ) ^ (c * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) ≤ (2 : ℝ) ^ (ε * n) * (2 : ℝ) ^ K := by
    rw [← Real.rpow_add (by norm_num), hE]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hL : linBound c n 1 W = (2 : ℝ) ^ (c * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) * ((n : ℝ) * W + 2) ^ c := by
    unfold linBound
    simp
  rw [hL]
  have hP : 0 ≤ ((n : ℝ) * W + 2) ^ c := Real.rpow_nonneg (by linarith) _
  calc _ ≤ ((2 : ℝ) ^ (ε * n) * (2 : ℝ) ^ K) * ((n : ℝ) * W + 2) ^ c :=
        mul_le_mul_of_nonneg_right h2E hP
    _ = (2 : ℝ) ^ K * (2 : ℝ) ^ (ε * n) * ((n : ℝ) * W + 2) ^ c := by ring

/-- The space bound `logSpace` is below `2^{ε n}` times a power of `nW + 2`. -/
theorem logSpace_le_exp (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n W : ℕ, 1 ≤ W →
      logSpace c n 1 W ≤ C * (2 : ℝ) ^ (ε * n) * ((n : ℝ) * W + 2) ^ C := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.log 2 * (ε / c) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]; exact mul_pos (Real.log_pos (by norm_num)) (div_pos hε hc)
  obtain ⟨ia, hia⟩ : ∃ ia : ℝ, ia = 1 / a := ⟨_, rfl⟩
  have hia0 : 0 < ia := by rw [hia]; exact one_div_pos.mpr ha0
  have hiaa : ia * a = 1 := by rw [hia]; exact one_div_mul_cancel ha0.ne'
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ia + 4 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hDc : 0 ≤ D ^ c := Real.rpow_nonneg hD0 c
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = c * D ^ c + c := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; nlinarith [mul_nonneg hc.le hDc]
  refine ⟨C, hC0, ?_⟩
  intro n W hW
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hnW : (0 : ℝ) ≤ (n : ℝ) * W := by positivity
  have hY1 : 1 ≤ (n : ℝ) * W + 2 := by linarith
  have hY0 : 0 ≤ (n : ℝ) * W + 2 := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (2 : ℝ) ^ (ε * n / c) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have htc : t ^ c = (2 : ℝ) ^ (ε * n) := by
    rw [ht, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hc.ne']
  have ht1 : 1 + a * n ≤ t := by
    have e : Real.log 2 * (ε * n / c) = a * n := by rw [ha]; ring
    have h := Real.add_one_le_exp (Real.log 2 * (ε * n / c))
    rw [e] at h
    rw [ht, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), e]
    linarith
  have ht_ge : 1 ≤ t := by linarith [mul_nonneg ha0.le hn]
  have hn2 : (n : ℝ) + 2 ≤ (ia + 2) * t := by
    have h1 : (ia + 2) * (1 + a * n) ≤ (ia + 2) * t :=
      mul_le_mul_of_nonneg_left ht1 (by linarith)
    have h2 : (ia + 2) * (1 + a * n) = ia + 2 + (ia * a) * n + 2 * a * n := by ring
    rw [hiaa] at h2
    nlinarith [mul_nonneg ha0.le hn]
  have hL := WideArith_logb_le2 hY1
  have hL0 : 0 ≤ Real.logb 2 ((n : ℝ) * W + 2) := Real.logb_nonneg (by norm_num) hY1
  have h3 : (ia + 2) * t ≤ (ia + 2) * t * ((n : ℝ) * W + 2) :=
    le_mul_of_one_le_right (mul_nonneg (by linarith) ht0.le) hY1
  have h4 : 2 * ((n : ℝ) * W + 2) ≤ 2 * t * ((n : ℝ) * W + 2) := by
    nlinarith [mul_le_mul_of_nonneg_right ht_ge hY0]
  have hX : (n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2 ≤ D * t * ((n : ℝ) * W + 2) := by
    rw [hD]; nlinarith
  have hX0 : 0 ≤ (n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2 := by linarith
  have hpow : ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c ≤
      (D * t * ((n : ℝ) * W + 2)) ^ c := Real.rpow_le_rpow hX0 hX hc.le
  rw [Real.mul_rpow (mul_nonneg hD0 ht0.le) hY0, Real.mul_rpow hD0 ht0.le, htc] at hpow
  have hYC : ((n : ℝ) * W + 2) ^ c ≤ ((n : ℝ) * W + 2) ^ C :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by rw [hC]; nlinarith [mul_nonneg hc.le hDc])
  have hcD : c * D ^ c ≤ C := by rw [hC]; linarith
  have hP : 0 ≤ (2 : ℝ) ^ (ε * n) := by positivity
  have hYc : 0 ≤ ((n : ℝ) * W + 2) ^ c := Real.rpow_nonneg hY0 c
  unfold logSpace
  simp only [Nat.cast_one, one_mul]
  calc c * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c
      ≤ c * (D ^ c * (2 : ℝ) ^ (ε * n) * ((n : ℝ) * W + 2) ^ c) :=
        mul_le_mul_of_nonneg_left hpow hc.le
    _ = (c * D ^ c) * (2 : ℝ) ^ (ε * n) * ((n : ℝ) * W + 2) ^ c := by ring
    _ ≤ C * (2 : ℝ) ^ (ε * n) * ((n : ℝ) * W + 2) ^ C :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcD hP) hYC hYc (mul_nonneg hC0.le hP)

/-- The bit length of an element of `𝔾_{2,n+1,β}`, `β = betaFor 1 (nW)`. -/
theorem gBits_le (n W : ℕ) (hW : 1 ≤ W) :
    ((gBits (n + 1) (betaFor 1 (n * W)) : ℕ) : ℝ) + 1 ≤ 4 * ((n : ℝ) + 2) * ((n : ℝ) * W + 2) := by
  have hb := RingCSP.SpaceLogW.betaFor_le_real 1 (n * W)
  push_cast at hb
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnW : (0 : ℝ) ≤ (n : ℝ) * W := by positivity
  have hY : (2 : ℝ) ≤ (n : ℝ) * W + 2 := by linarith
  have hlog := WideArith_logb_le2 (show (1 : ℝ) ≤ (n : ℝ) * W + 2 by linarith)
  have hβ : ((betaFor 1 (n * W) : ℕ) : ℝ) ≤ 2 * ((n : ℝ) * W + 2) + 2 := by linarith
  unfold gBits
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hβ (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1),
    mul_nonneg hn (sub_nonneg.2 hY)]

/-- The bit length is at least the precision: `logSpace` bounds the number of registers. -/
theorem one_le_gBits (n W : ℕ) : 1 ≤ gBits (n + 1) (betaFor 1 (n * W)) := by
  unfold gBits
  exact Nat.mul_pos (Nat.succ_pos n) (RingCSP.SpaceLogW.betaFor_pos 1 (n * W))

end RingCSP.SpaceLogW3
