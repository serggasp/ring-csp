module

public import RingCSP.Steps.HamDefs

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM

/-- `log 2 > 0`. -/
lemma F4_log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- `1 < log₂ 3`. -/
lemma F4_logb2_three : 1 < Real.logb 2 3 := by
  have h := Real.logb_lt_logb (b := 2) (by norm_num : (1:ℝ) < 2)
    (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3)
  rwa [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at h

/-- `log₂ x ≤ (9 / log 2) x^{1/9}` for `x > 0`. -/
lemma F4_logb_le_rpow (x : ℝ) (hx : 0 < x) :
    Real.logb 2 x ≤ (9 / Real.log 2) * x ^ (1/9 : ℝ) := by
  have h := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ) < 1/9)
  have e2 : x ^ (1/9 : ℝ) / (1/9) = 9 * x ^ (1/9 : ℝ) := by ring
  rw [e2] at h
  have e : (9 / Real.log 2) * x ^ (1/9 : ℝ) = (9 * x ^ (1/9 : ℝ)) / Real.log 2 := by ring
  rw [Real.logb, e]
  exact div_le_div_of_nonneg_right h F4_log2_pos.le

/-- `log₂ (x + 4) ≤ 3 log₂ x` for `x ≥ 3`. -/
lemma F4_logb_add_four (x : ℝ) (hx : 3 ≤ x) :
    Real.logb 2 (x + 4) ≤ 3 * Real.logb 2 x := by
  have h1 : x + 4 ≤ x ^ 3 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x) (by linarith : (0:ℝ) ≤ x - 3),
      mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ x) (by linarith : (0:ℝ) ≤ x))
        (by linarith : (0:ℝ) ≤ x - 3)]
  have h2 : Real.log (x + 4) ≤ Real.log (x ^ 3) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  push_cast at h2
  have e : 3 * Real.logb 2 x = (3 * Real.log x) / Real.log 2 := by
    rw [Real.logb]; ring
  rw [Real.logb, e]
  exact div_le_div_of_nonneg_right h2 F4_log2_pos.le

theorem arith_bounds : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n →
    (n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (n + 4) ^ 2 ≤ c * n / Real.logb 2 n ∧
    Real.logb 2 (Real.logb 2 (n + 4)) ^ 2 ≤ c * Real.logb 2 (Real.logb 2 n) ^ 2 ∧
    Real.logb 2 (n + 4) ^ 2 ≤ c * Real.logb 2 n ^ 2 := by
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = 9 / Real.log 2 := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hM_def]; exact div_pos (by norm_num) F4_log2_pos
  have hL3 : 0 < Real.logb 2 3 := by linarith [F4_logb2_three]
  have ha : 0 < Real.logb 2 (Real.logb 2 3) := Real.logb_pos (by norm_num) F4_logb2_three
  obtain ⟨K, hK_def⟩ : ∃ K : ℝ, K = 1 + Real.logb 2 3 / Real.logb 2 (Real.logb 2 3) :=
    ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK_def]; have := div_nonneg hL3.le ha.le; linarith
  have hKsq : K ^ 2 ≤ 9 * M ^ 3 + K ^ 2 + 9 := by linarith [pow_pos hM 3]
  refine ⟨9 * M ^ 3 + K ^ 2 + 9, by linarith [pow_pos hM 3, sq_nonneg K], ?_⟩
  intro n hn
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hA1 : 1 ≤ Real.logb 2 ((n:ℝ) + 4) := by
    have := (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by norm_num) (by linarith)).2
      (show (2:ℝ) ≤ n + 4 by linarith)
    rwa [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at this
  have hA_le : Real.logb 2 ((n:ℝ) + 4) ≤ 3 * Real.logb 2 n := F4_logb_add_four n hn3
  have hu_ge : Real.logb 2 3 ≤ Real.logb 2 n :=
    (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by norm_num) hn0).2 hn3
  have hu_pos : 0 < Real.logb 2 n := by linarith [F4_logb2_three]
  have hva : Real.logb 2 (Real.logb 2 3) ≤ Real.logb 2 (Real.logb 2 n) :=
    (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) hL3 hu_pos).2 hu_ge
  have hv0 : 0 ≤ Real.logb 2 (Real.logb 2 n) := by linarith
  -- Part 2 and 3 auxiliary bounds
  have hApos : 0 < Real.logb 2 ((n:ℝ) + 4) := by linarith
  have hB0 : 0 ≤ Real.logb 2 (Real.logb 2 ((n:ℝ) + 4)) := Real.logb_nonneg (by norm_num) hA1
  have hBle : Real.logb 2 (Real.logb 2 ((n:ℝ) + 4)) ≤
      Real.logb 2 3 + Real.logb 2 (Real.logb 2 n) := by
    have h2 : Real.logb 2 (Real.logb 2 ((n:ℝ) + 4)) ≤ Real.logb 2 (3 * Real.logb 2 n) :=
      (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) hApos (by linarith)).2 hA_le
    rw [Real.logb_mul (by norm_num) hu_pos.ne'] at h2
    exact h2
  have hKle : Real.logb 2 3 ≤ (Real.logb 2 3 / Real.logb 2 (Real.logb 2 3)) *
      Real.logb 2 (Real.logb 2 n) := by
    have := mul_le_mul_of_nonneg_left hva (div_nonneg hL3.le ha.le)
    rwa [div_mul_cancel₀ _ ha.ne'] at this
  have hBK : Real.logb 2 (Real.logb 2 ((n:ℝ) + 4)) ≤ K * Real.logb 2 (Real.logb 2 n) := by
    rw [hK_def, add_mul, one_mul]; linarith
  have hKv0 : 0 ≤ K * Real.logb 2 (Real.logb 2 n) := mul_nonneg hK0 hv0
  have hpart2 : Real.logb 2 (Real.logb 2 ((n:ℝ) + 4)) ^ 2 ≤
      K ^ 2 * Real.logb 2 (Real.logb 2 n) ^ 2 := by
    have := mul_le_mul hBK hBK hB0 hKv0
    calc Real.logb 2 (Real.logb 2 ((n:ℝ) + 4)) ^ 2
        = Real.logb 2 (Real.logb 2 ((n:ℝ) + 4)) * Real.logb 2 (Real.logb 2 ((n:ℝ) + 4)) := by ring
      _ ≤ (K * Real.logb 2 (Real.logb 2 n)) * (K * Real.logb 2 (Real.logb 2 n)) := this
      _ = K ^ 2 * Real.logb 2 (Real.logb 2 n) ^ 2 := by ring
  -- Part 3
  have hA2 : Real.logb 2 ((n:ℝ) + 4) ^ 2 ≤ 9 * Real.logb 2 n ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hA_le) (by linarith : (0:ℝ) ≤ 3 * Real.logb 2 n + Real.logb 2 ((n:ℝ) + 4))]
  have hc9 : (9:ℝ) ≤ 9 * M ^ 3 + K ^ 2 + 9 := by linarith [pow_pos hM 3, sq_nonneg K]
  have part3 : Real.logb 2 ((n:ℝ) + 4) ^ 2 ≤ (9 * M ^ 3 + K ^ 2 + 9) * Real.logb 2 n ^ 2 :=
    le_trans hA2 (mul_le_mul_of_nonneg_right hc9 (sq_nonneg _))
  -- Part 1
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = (n:ℝ) ^ (1/9 : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht_def]; positivity
  have ht9 : t ^ 9 = (n:ℝ) := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hpow6 : (n:ℝ) ^ (2 / 3 : ℝ) = t ^ 6 := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have huM : Real.logb 2 n ≤ M * t := by
    rw [hM_def, ht_def]; exact F4_logb_le_rpow n hn0
  have hu3 : Real.logb 2 n ^ 3 ≤ (M * t) ^ 3 :=
    pow_le_pow_left₀ hu_pos.le huM 3
  have part1 : (n:ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 ((n:ℝ) + 4) ^ 2 ≤
      (9 * M ^ 3 + K ^ 2 + 9) * n / Real.logb 2 n := by
    rw [hpow6, le_div_iff₀ hu_pos]
    calc t ^ 6 * Real.logb 2 ((n:ℝ) + 4) ^ 2 * Real.logb 2 n
        ≤ t ^ 6 * (9 * Real.logb 2 n ^ 2) * Real.logb 2 n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hA2 (by positivity)) hu_pos.le
      _ = 9 * t ^ 6 * Real.logb 2 n ^ 3 := by ring
      _ ≤ 9 * t ^ 6 * (M * t) ^ 3 := mul_le_mul_of_nonneg_left hu3 (by positivity)
      _ = 9 * M ^ 3 * t ^ 9 := by ring
      _ = 9 * M ^ 3 * n := by rw [ht9]
      _ ≤ (9 * M ^ 3 + K ^ 2 + 9) * n :=
          mul_le_mul_of_nonneg_right (by linarith [sq_nonneg K]) hn0.le
  exact ⟨part1, le_trans hpart2 (mul_le_mul_of_nonneg_right hKsq (sq_nonneg _)), part3⟩

end RingCSP.Steps
