module

public import RingCSP.A3.PartEuler
public import RingCSP.Rcsp.PartHRU
public import RingCSP.SumSq2.UpStep

@[expose] public section

namespace RingCSP.SumSq2

open RingCSPSpecA3 RingCSP.A3

/-- `p(m) ≤ 1000 · e^{c√m}/√(m+1)` for every `m ≥ 0`, `c = π√(2/3)`. -/
theorem part_upper (m : ℕ) :
    (Fintype.card (Nat.Partition m) : ℝ) ≤
      1000 * (Real.exp (cHR * Real.sqrt m) / Real.sqrt ((m : ℝ) + 1)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hcard : (1 : ℝ) ≤ Fintype.card (Nat.Partition m) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete m⟩
  have hpos : (0 : ℝ) < Fintype.card (Nat.Partition m) := by linarith
  have hs1 : (0 : ℝ) < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  by_cases hm : m < 10 ^ 6
  · -- base case: `p(m) ≤ e^{c√m} ≤ 1000 e^{c√m}/√(m+1)`
    have hlog := RingCSP.Rcsp.hr_upper m
    have hcm : cHR * Real.sqrt m = Real.pi * Real.sqrt (2 * (m : ℝ) / 3) := by
      unfold cHR
      rw [mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
        show (2 : ℝ) / 3 * m = 2 * m / 3 by ring]
    have hp_le : (Fintype.card (Nat.Partition m) : ℝ) ≤ Real.exp (cHR * Real.sqrt m) := by
      rw [hcm]
      exact (Real.log_le_iff_le_exp hpos).mp hlog
    have hm' : (m : ℝ) + 1 ≤ 10 ^ 6 := by
      have : m + 1 ≤ 10 ^ 6 := by omega
      exact_mod_cast this
    have hsq : Real.sqrt ((m : ℝ) + 1) ≤ 1000 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity),
        Real.sqrt_nonneg ((m : ℝ) + 1)]
    rw [← mul_div_assoc, le_div_iff₀ hs1]
    nlinarith [mul_le_mul_of_nonneg_left hsq hpos.le]
  · -- induction step: `m p(m) = Σ σ(k) p(m−k) ≤ 1000 Σ σ(k) f(m−k) ≤ 1000 m f(m)`
    push Not at hm
    have heR : (m : ℝ) * (Fintype.card (Nat.Partition m) : ℝ) =
        ∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 k : ℝ) *
          (Fintype.card (Nat.Partition (m - k)) : ℝ) := by
      exact_mod_cast part_euler m
    have hsum : ∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 k : ℝ) *
          (Fintype.card (Nat.Partition (m - k)) : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 k : ℝ) *
          (1000 * (Real.exp (cHR * Real.sqrt ((m - k : ℕ) : ℝ)) /
            Real.sqrt (((m - k : ℕ) : ℝ) + 1))) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk1 := Finset.mem_Icc.mp hk
      exact mul_le_mul_of_nonneg_left (ih (m - k) (by omega)) (by positivity)
    have hscale : ∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 k : ℝ) *
          (1000 * (Real.exp (cHR * Real.sqrt ((m - k : ℕ) : ℝ)) /
            Real.sqrt (((m - k : ℕ) : ℝ) + 1))) =
        1000 * ∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 k : ℝ) *
          (Real.exp (cHR * Real.sqrt ((m - k : ℕ) : ℝ)) /
            Real.sqrt (((m - k : ℕ) : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hstep := up_step m (by omega)
    have hmpos : (0 : ℝ) < m := by
      have : (10 ^ 6 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have key : (m : ℝ) * (Fintype.card (Nat.Partition m) : ℝ) ≤
        (m : ℝ) * (1000 * (Real.exp (cHR * Real.sqrt m) / Real.sqrt ((m : ℝ) + 1))) := by
      rw [heR]
      calc _ ≤ _ := hsum
        _ = _ := hscale
        _ ≤ 1000 * ((m : ℝ) * (Real.exp (cHR * Real.sqrt m) / Real.sqrt ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = _ := by ring
    exact le_of_mul_le_mul_left key hmpos

end RingCSP.SumSq2
