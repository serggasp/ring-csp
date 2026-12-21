module

public import RingCSP.SpecSumSquares3
public import RingCSP.SumSq2.AllN
public import RingCSP.SumSq3.Polylog3

@[expose] public section

namespace RingCSP.SumSq3

open RingCSPSpecA3 RingCSPSpecSumSquares3 RingCSP.SumSq2

/-- The extension of `thm:sum-squares`(`it:sos-poly`), exponent `1 + 2√2`, to every `N ≥ 1`. -/
theorem thm_sum_squares_all_n3 : ThmSumSquaresAllN3 := by
  have hpc : 0 < polyC3 := polyC3_pos
  have h2s : (0 : ℝ) < (2 : ℝ) ^ Real.sqrt 2 := by positivity
  have h32 : (0 : ℝ) < (3 / 2 : ℝ) ^ (1 + 2 * Real.sqrt 2) := by positivity
  refine ⟨polyC3 * (2 : ℝ) ^ Real.sqrt 2 * (3 / 2 : ℝ) ^ (1 + 2 * Real.sqrt 2),
    mul_pos (mul_pos hpc h2s) h32, ?_⟩
  intro N hN
  obtain ⟨lam, hlam1, hNle, h2le, hlamlog⟩ := AllN_lam N hN
  obtain ⟨r, F, F', hid, hr⟩ := thm_sum_squares_polylog3_explicit lam hlam1
  refine ⟨r, fun i x y => F i (Fin.castLE hNle x) (Fin.castLE hNle y),
    fun i x y => F' i (Fin.castLE hNle x) (Fin.castLE hNle y),
    sos_restrict hNle F F' hid, ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) ≤ N := by positivity
  have hL0 : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) hN1
  have hpc' : 0 ≤ polyC3 := hpc.le
  have hA : (2 : ℝ) ^ (Real.sqrt 2 * (lam : ℝ)) ≤ (2 : ℝ) ^ Real.sqrt 2 * (N : ℝ) ^ Real.sqrt 2 := by
    rw [mul_comm (Real.sqrt 2), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hmul : (2 : ℝ) ^ Real.sqrt 2 * (N : ℝ) ^ Real.sqrt 2 = (2 * (N : ℝ)) ^ Real.sqrt 2 :=
      (Real.mul_rpow (by norm_num) hNpos).symm
    rw [hmul]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2le) (Real.sqrt_nonneg 2)
  have hB : ((lam : ℝ) + 2) ^ (1 + 2 * Real.sqrt 2) ≤
      (3 / 2 : ℝ) ^ (1 + 2 * Real.sqrt 2) * (Real.logb 2 (N : ℝ) + 2) ^ (1 + 2 * Real.sqrt 2) := by
    have hlam' : (lam : ℝ) + 2 ≤ 3 / 2 * (Real.logb 2 (N : ℝ) + 2) := by linarith
    calc ((lam : ℝ) + 2) ^ (1 + 2 * Real.sqrt 2)
        ≤ (3 / 2 * (Real.logb 2 (N : ℝ) + 2)) ^ (1 + 2 * Real.sqrt 2) :=
          Real.rpow_le_rpow (by positivity) hlam' (by positivity)
      _ = (3 / 2 : ℝ) ^ (1 + 2 * Real.sqrt 2) * (Real.logb 2 (N : ℝ) + 2) ^ (1 + 2 * Real.sqrt 2) :=
          Real.mul_rpow (by norm_num) (by linarith)
  calc (r : ℝ) ≤ polyC3 * (2 : ℝ) ^ (Real.sqrt 2 * (lam : ℝ)) *
          ((lam : ℝ) + 2) ^ (1 + 2 * Real.sqrt 2) := hr
    _ ≤ polyC3 * ((2 : ℝ) ^ Real.sqrt 2 * (N : ℝ) ^ Real.sqrt 2) *
          ((3 / 2 : ℝ) ^ (1 + 2 * Real.sqrt 2) * (Real.logb 2 (N : ℝ) + 2) ^ (1 + 2 * Real.sqrt 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA hpc')
            hB (by positivity) (mul_nonneg hpc' (by positivity))
    _ = polyC3 * (2 : ℝ) ^ Real.sqrt 2 * (3 / 2 : ℝ) ^ (1 + 2 * Real.sqrt 2) *
          (N : ℝ) ^ Real.sqrt 2 * (Real.logb 2 (N : ℝ) + 2) ^ (1 + 2 * Real.sqrt 2) := by ring

end RingCSP.SumSq3
