module

public import RingCSP.Steps.LinkDefs

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont

/-- Private helper: `x^r · Σ_{j≤r} C(D,j) ≤ exp (D x)` for `0 < x ≤ 1`, `r ≤ D`. -/
theorem FILE_pow_mul_sum_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {r D : ℕ} (hr : r ≤ D) :
    x ^ r * ((∑ j ∈ range (r + 1), D.choose j : ℕ) : ℝ) ≤ Real.exp ((D : ℝ) * x) := by
  calc x ^ r * ((∑ j ∈ range (r + 1), D.choose j : ℕ) : ℝ)
      = ∑ j ∈ range (r + 1), x ^ r * (D.choose j : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ ∑ j ∈ range (r + 1), x ^ j * 1 ^ (D - j) * (D.choose j : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [one_pow, mul_one]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0.le hx1 hj') (Nat.cast_nonneg _)
    _ ≤ ∑ j ∈ range (D + 1), x ^ j * 1 ^ (D - j) * (D.choose j : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (Nat.succ_le_succ hr)) fun j _ _ => ?_
        positivity
    _ = (x + 1) ^ D := (add_pow x 1 D).symm
    _ ≤ Real.exp x ^ D := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) D
    _ = Real.exp ((D : ℝ) * x) := (Real.exp_nat_mul x D).symm

theorem sum_choose_le (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    ((∑ j ∈ range (ℓ + 1), n.choose j : ℕ) : ℝ) ≤ (Real.exp 1 * n / ℓ) ^ ℓ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hx0 : (0 : ℝ) < (ℓ : ℝ) / n := div_pos hℓR hnR
  have hx1 : (ℓ : ℝ) / n ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hℓn)
  have key := FILE_pow_mul_sum_le hx0 hx1 (r := ℓ) (D := n) hℓn
  have hexp : (n : ℝ) * ((ℓ : ℝ) / n) = ℓ := by field_simp
  rw [hexp] at key
  have h3 : (Real.exp 1 * n / ℓ) * ((ℓ : ℝ) / n) = Real.exp 1 := by field_simp
  have h2 : (Real.exp 1 * n / ℓ) ^ ℓ * ((ℓ : ℝ) / n) ^ ℓ = Real.exp ℓ := by
    rw [← mul_pow, h3, ← Real.exp_nat_mul, mul_one]
  have hpos : (0 : ℝ) < ((ℓ : ℝ) / n) ^ ℓ := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  have hab : ((ℓ : ℝ) / n) ^ ℓ * (Real.exp 1 * n / ℓ) ^ ℓ = Real.exp ℓ := by
    rw [mul_comm]; exact h2
  rw [hab]
  exact key

end RingCSP.Steps
