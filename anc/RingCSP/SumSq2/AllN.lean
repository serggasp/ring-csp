module

public import RingCSP.SpecSumSquares2
public import RingCSP.SumSq2.Polylog2
public import RingCSP.SumSq2.Restrict

@[expose] public section

namespace RingCSP.SumSq2

open RingCSPSpecA3 RingCSPSpecSumSquares2

/-- For `N ≥ 1` there is `λ ≥ 1` with `N ≤ 2^λ ≤ 2N` and `λ ≤ log₂ N + 1`. -/
theorem AllN_lam (N : ℕ) (hN : 1 ≤ N) :
    ∃ lam : ℕ, 1 ≤ lam ∧ N ≤ 2 ^ lam ∧ 2 ^ lam ≤ 2 * N ∧
      (lam : ℝ) ≤ Real.logb 2 (N : ℝ) + 1 := by
  rcases Nat.lt_or_ge N 2 with h1 | h2
  · have hN1 : N = 1 := by omega
    subst hN1
    refine ⟨1, le_rfl, by norm_num, by norm_num, ?_⟩
    simp
  · have hle := Nat.le_pow_clog (b := 2) (by norm_num) N
    have hlt := Nat.pow_pred_clog_lt_self 2 (x := N) (by omega)
    obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 N = k := ⟨_, rfl⟩
    rw [hk] at hle hlt
    rw [Nat.pred_eq_sub_one] at hlt
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0] at hle
        simp at hle
        omega
      · exact h0
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm : 2 ^ m < N := by simpa using hlt
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h3 : (m : ℝ) < Real.logb 2 (N : ℝ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) hNpos, Real.rpow_natCast]
      exact_mod_cast hm
    refine ⟨m + 1, by omega, hle, ?_, ?_⟩
    · rw [pow_succ]
      linarith
    · push_cast
      linarith

/-- The extension of `thm:sum-squares`(`it:sos-poly`) to every `N ≥ 1`. -/
theorem thm_sum_squares_all_n : ThmSumSquaresAllN := by
  have hpc : 0 < polyC 1 300000 := by
    unfold polyC polyK
    positivity
  have h2s : (0 : ℝ) < (2 : ℝ) ^ Real.sqrt 2 := by positivity
  have h32 : (0 : ℝ) < (3 / 2 : ℝ) ^ (2 + 2 * Real.sqrt 2) := by positivity
  refine ⟨polyC 1 300000 * (2 : ℝ) ^ Real.sqrt 2 * (3 / 2 : ℝ) ^ (2 + 2 * Real.sqrt 2),
    mul_pos (mul_pos hpc h2s) h32, ?_⟩
  intro N hN
  obtain ⟨lam, hlam1, hNle, h2le, hlamlog⟩ := AllN_lam N hN
  obtain ⟨r, F, F', hid, hr⟩ := thm_sum_squares_polylog2_explicit lam hlam1
  refine ⟨r, fun i x y => F i (Fin.castLE hNle x) (Fin.castLE hNle y),
    fun i x y => F' i (Fin.castLE hNle x) (Fin.castLE hNle y),
    sos_restrict hNle F F' hid, ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) ≤ N := by positivity
  have hL0 : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) hN1
  have hpc' : 0 ≤ polyC 1 300000 := hpc.le
  have hA : (2 : ℝ) ^ (Real.sqrt 2 * (lam : ℝ)) ≤ (2 : ℝ) ^ Real.sqrt 2 * (N : ℝ) ^ Real.sqrt 2 := by
    rw [mul_comm (Real.sqrt 2), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hmul : (2 : ℝ) ^ Real.sqrt 2 * (N : ℝ) ^ Real.sqrt 2 = (2 * (N : ℝ)) ^ Real.sqrt 2 :=
      (Real.mul_rpow (by norm_num) hNpos).symm
    rw [hmul]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2le) (Real.sqrt_nonneg 2)
  have hB : ((lam : ℝ) + 2) ^ (2 + 2 * Real.sqrt 2) ≤
      (3 / 2 : ℝ) ^ (2 + 2 * Real.sqrt 2) * (Real.logb 2 (N : ℝ) + 2) ^ (2 + 2 * Real.sqrt 2) := by
    have hlam' : (lam : ℝ) + 2 ≤ 3 / 2 * (Real.logb 2 (N : ℝ) + 2) := by linarith
    calc ((lam : ℝ) + 2) ^ (2 + 2 * Real.sqrt 2)
        ≤ (3 / 2 * (Real.logb 2 (N : ℝ) + 2)) ^ (2 + 2 * Real.sqrt 2) :=
          Real.rpow_le_rpow (by positivity) hlam' (by positivity)
      _ = (3 / 2 : ℝ) ^ (2 + 2 * Real.sqrt 2) * (Real.logb 2 (N : ℝ) + 2) ^ (2 + 2 * Real.sqrt 2) :=
          Real.mul_rpow (by norm_num) (by linarith)
  calc (r : ℝ) ≤ polyC 1 300000 * (2 : ℝ) ^ (Real.sqrt 2 * (lam : ℝ)) *
          ((lam : ℝ) + 2) ^ (2 + 2 * Real.sqrt 2) := hr
    _ ≤ polyC 1 300000 * ((2 : ℝ) ^ Real.sqrt 2 * (N : ℝ) ^ Real.sqrt 2) *
          ((3 / 2 : ℝ) ^ (2 + 2 * Real.sqrt 2) * (Real.logb 2 (N : ℝ) + 2) ^ (2 + 2 * Real.sqrt 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA hpc')
            hB (by positivity) (mul_nonneg hpc' (by positivity))
    _ = polyC 1 300000 * (2 : ℝ) ^ Real.sqrt 2 * (3 / 2 : ℝ) ^ (2 + 2 * Real.sqrt 2) *
          (N : ℝ) ^ Real.sqrt 2 * (Real.logb 2 (N : ℝ) + 2) ^ (2 + 2 * Real.sqrt 2) := by ring

end RingCSP.SumSq2
