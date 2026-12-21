module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RScope

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

theorem allLists_length (k B : ℕ) : (allLists k B).length = (B + 1) ^ k := by
  induction k with
  | zero => simp [allLists]
  | succ k ih => simp [allLists, List.length_flatMap, ih, pow_succ, mul_comm]

/-- **S09.** -/
theorem guess_rate : ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, 2 ≤ n →
    ((n : ℝ) + 1) ^ (tZ n * tZ n) ≤ (2 : ℝ) ^ (a * RingCSPSpecTspRand.trRate n) := by
  refine ⟨3200, by norm_num, fun n hn => ?_⟩
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2pos : 0 < Real.log 2 := by linarith
  have hZ := tZ_spec n (by omega)
  have hZ' : 2 ≤ tZ n ∧ tZ n ^ 3 ≤ 8 * n := by
    obtain ⟨hz1, hz3, hzl⟩ := hZ
    generalize tZ n = z at hz1 hz3 hzl ⊢
    have hz2 : 2 ≤ z := by
      by_contra h
      push Not at h
      interval_cases z
      norm_num at hz3
      omega
    refine ⟨hz2, ?_⟩
    obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
    have hw : w ^ 3 < n := by simpa using hzl
    have h1 : (w + 1) ^ 3 ≤ (2 * w) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (2 * w) ^ 3 = 8 * w ^ 3 := by ring
    linarith
  obtain ⟨hz2, hz8⟩ := hZ'
  have hz3 := hZ.2.1
  generalize tZ n = z at hz2 hz3 hz8 ⊢
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnz : (n : ℝ) ≤ (z : ℝ) ^ 3 := by exact_mod_cast hz3
  have hz8r : (z : ℝ) ^ 3 ≤ 8 * (n : ℝ) := by exact_mod_cast hz8
  have hz2r : (2 : ℝ) ≤ z := by exact_mod_cast hz2
  have hz1r : (1 : ℝ) ≤ z := by linarith
  have hzpos : (0 : ℝ) < z := by linarith
  -- logarithmic quantities
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have := Real.log_pow 2 (2 : ℕ)
    norm_num at this
    linarith
  have hLnn : (0 : ℝ) ≤ Real.log ((n : ℝ) + 4) := Real.log_nonneg (by linarith)
  have hLge2 : (2 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 4) := by
    unfold Real.logb
    rw [le_div_iff₀ hl2pos]
    have := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ (n : ℝ) + 4 by linarith)
    linarith
  have hLpos : (0 : ℝ) < Real.logb 2 ((n : ℝ) + 4) := by linarith
  have hM1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) := by
    unfold Real.logb
    rw [le_div_iff₀ hl2pos, one_mul]
    exact Real.log_le_log (by norm_num) hLge2
  have hs : 0 < Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := Real.sqrt_pos.2 hLpos
  have hsL : Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) ≤ Real.logb 2 ((n : ℝ) + 4) := by
    nlinarith [Real.sq_sqrt hLpos.le, Real.sqrt_nonneg (Real.logb 2 ((n : ℝ) + 4))]
  have hℓL : Real.logb 2 ((n : ℝ) + 1) ≤ Real.logb 2 ((n : ℝ) + 4) := by
    unfold Real.logb
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith) (by linarith)) hl2pos.le
  have hℓnn : 0 ≤ Real.logb 2 ((n : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  -- L ≤ 20 √z
  have hsz1 : (1 : ℝ) ≤ Real.sqrt z := by
    nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ z), Real.sqrt_nonneg (z : ℝ)]
  have hlogz : Real.log (z : ℝ) ≤ 2 * Real.sqrt z := by
    have h1 : Real.log (Real.sqrt z) = Real.log z / 2 := Real.log_sqrt (by linarith)
    have h2 : Real.log (Real.sqrt z) ≤ Real.sqrt z - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hzpos)
    linarith
  have hlog5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have hlogn : Real.log ((n : ℝ) + 4) ≤ 10 * Real.sqrt z := by
    have h5 : (n : ℝ) + 4 ≤ 5 * (z : ℝ) ^ 3 := by linarith
    have := Real.log_le_log (by linarith) h5
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    push_cast at this
    linarith
  have hLbound : Real.logb 2 ((n : ℝ) + 4) ≤ 20 * Real.sqrt z := by
    unfold Real.logb
    rw [div_le_iff₀ hl2pos]
    nlinarith [Real.sqrt_nonneg (z : ℝ)]
  have hL2 : (Real.logb 2 ((n : ℝ) + 4)) ^ 2 ≤ 400 * z := by
    have h := pow_le_pow_left₀ hLpos.le hLbound 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at h
    linarith
  -- the core estimate
  have hcore : Real.logb 2 ((n : ℝ) + 1) * ((z : ℝ) * z) * Real.sqrt (Real.logb 2 ((n : ℝ) + 4))
      ≤ 3200 * n := by
    have A : Real.logb 2 ((n : ℝ) + 1) * Real.sqrt (Real.logb 2 ((n : ℝ) + 4))
        ≤ Real.logb 2 ((n : ℝ) + 4) * Real.logb 2 ((n : ℝ) + 4) :=
      mul_le_mul hℓL hsL hs.le hLpos.le
    have B : Real.logb 2 ((n : ℝ) + 1) * ((z : ℝ) * z) * Real.sqrt (Real.logb 2 ((n : ℝ) + 4))
        ≤ Real.logb 2 ((n : ℝ) + 4) * Real.logb 2 ((n : ℝ) + 4) * ((z : ℝ) * z) := by
      calc Real.logb 2 ((n : ℝ) + 1) * ((z : ℝ) * z) * Real.sqrt (Real.logb 2 ((n : ℝ) + 4))
          = (Real.logb 2 ((n : ℝ) + 1) * Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) * ((z : ℝ) * z) := by
            ring
        _ ≤ (Real.logb 2 ((n : ℝ) + 4) * Real.logb 2 ((n : ℝ) + 4)) * ((z : ℝ) * z) :=
            mul_le_mul_of_nonneg_right A (by positivity)
    have C : Real.logb 2 ((n : ℝ) + 4) * Real.logb 2 ((n : ℝ) + 4) * ((z : ℝ) * z)
        ≤ 400 * (z : ℝ) ^ 3 := by
      calc Real.logb 2 ((n : ℝ) + 4) * Real.logb 2 ((n : ℝ) + 4) * ((z : ℝ) * z)
          = (Real.logb 2 ((n : ℝ) + 4)) ^ 2 * ((z : ℝ) * z) := by ring
        _ ≤ (400 * (z : ℝ)) * ((z : ℝ) * z) := mul_le_mul_of_nonneg_right hL2 (by positivity)
        _ = 400 * (z : ℝ) ^ 3 := by ring
    linarith
  -- the exponent
  have hτ : (n : ℝ) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4))
      ≤ (n : ℝ) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := by
    apply div_le_div_of_nonneg_right _ hs.le
    have := mul_le_mul_of_nonneg_left hM1 (by linarith : (0 : ℝ) ≤ n)
    linarith
  have hD : Real.logb 2 ((n : ℝ) + 1) * ((z : ℝ) * z)
      ≤ 3200 * n / Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := by
    rw [le_div_iff₀ hs]
    linarith
  have hexp : Real.logb 2 ((n : ℝ) + 1) * ((z * z : ℕ) : ℝ)
      ≤ 3200 * ((n : ℝ) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) := by
    push_cast
    calc Real.logb 2 ((n : ℝ) + 1) * ((z : ℝ) * z)
        ≤ 3200 * n / Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := hD
      _ = 3200 * ((n : ℝ) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) := by ring
      _ ≤ 3200 * ((n : ℝ) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) :=
          mul_le_mul_of_nonneg_left hτ (by norm_num)
  -- rewrite the base
  have key : (2 : ℝ) ^ (Real.logb 2 ((n : ℝ) + 1) * ((z * z : ℕ) : ℝ)) = ((n : ℝ) + 1) ^ (z * z) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast,
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  rw [← key]
  unfold RingCSPSpecTspRand.trRate
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

end RingCSP.TspRand
