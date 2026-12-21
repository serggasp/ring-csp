module

public import RingCSP.TspRand.RDefs

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

theorem choose_le_three_pow (N k : ℕ) (hk : 1 ≤ k) :
    ((N.choose k : ℕ) : ℝ) ≤ (3 * N / k : ℝ) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp k :=
    Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
  have he1 : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hepow : Real.exp (k : ℝ) ≤ 3 ^ k := by
    rw [he1]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he3 k
  have hkk : (k : ℝ) ^ k ≤ 3 ^ k * (k.factorial : ℝ) := by
    have h1 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ 3 ^ k := hexp.trans hepow
    rwa [div_le_iff₀ hfac] at h1
  have hc : ((N.choose k : ℕ) : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) :=
    Nat.choose_le_pow_div (α := ℝ) k N
  calc ((N.choose k : ℕ) : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) := hc
    _ ≤ (3 * N / k : ℝ) ^ k := by
        rw [div_pow, mul_pow, div_le_div_iff₀ hfac (by positivity)]
        have h2 := mul_le_mul_of_nonneg_left hkk (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ k)
        linarith [h2]

end RingCSP.TspRand
