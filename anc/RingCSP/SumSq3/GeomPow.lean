module

public import RingCSP.A3.A3Defs

@[expose] public section

namespace RingCSP.SumSq3

/-- `k^j ≤ j! · C(k+j, j)` in `ℝ`. -/
theorem GeomPow_pow_le_choose (j k : ℕ) :
    (k : ℝ) ^ j ≤ (j.factorial : ℝ) * ((k + j).choose j : ℝ) := by
  have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h1 := Nat.pow_le_choose (α := ℝ) j (k + j)
  have h2 : k + j + 1 - j = k + 1 := by omega
  rw [h2] at h1
  push_cast at h1
  have h3 : ((k : ℝ) + 1) ^ j ≤ ((k + j).choose j : ℝ) * (j.factorial : ℝ) :=
    (div_le_iff₀ hfac).1 h1
  have h4 : (k : ℝ) ^ j ≤ ((k : ℝ) + 1) ^ j :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) j
  calc (k : ℝ) ^ j ≤ ((k : ℝ) + 1) ^ j := h4
    _ ≤ ((k + j).choose j : ℝ) * (j.factorial : ℝ) := h3
    _ = (j.factorial : ℝ) * ((k + j).choose j : ℝ) := mul_comm _ _

/-- `Σ_{k<N} k^j e^{−bk} ≤ j! ((1+b)/b)^{j+1}` for `b > 0`. -/
theorem geom_pow_le (b : ℝ) (hb : 0 < b) (j N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) ^ j * Real.exp (-(b * k)) ≤
      (j.factorial : ℝ) * ((1 + b) / b) ^ (j + 1) := by
  have hr0 : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hr1 : Real.exp (-b) < 1 := by
    have h := Real.exp_lt_exp.2 (show -b < 0 by linarith)
    simpa using h
  have hnorm : ‖Real.exp (-b)‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]; exact hr1
  have hterm : ∀ k : ℕ, Real.exp (-(b * k)) = Real.exp (-b) ^ k := by
    intro k
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsum : ∑ k ∈ Finset.range N, (k : ℝ) ^ j * Real.exp (-(b * k)) ≤
      ∑ k ∈ Finset.range N, (j.factorial : ℝ) *
        (((k + j).choose j : ℝ) * Real.exp (-b) ^ k) := by
    apply Finset.sum_le_sum
    intro k _
    rw [hterm k, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right (GeomPow_pow_le_choose j k)
    exact pow_nonneg hr0 k
  have htsum : ∑ k ∈ Finset.range N, ((k + j).choose j : ℝ) * Real.exp (-b) ^ k ≤
      1 / (1 - Real.exp (-b)) ^ (j + 1) := by
    rw [← tsum_choose_mul_geometric_of_norm_lt_one j hnorm]
    exact (summable_choose_mul_geometric_of_norm_lt_one j hnorm).sum_le_tsum _
      (fun i _ => by positivity)
  have hmul : Real.exp (-b) * Real.exp b = 1 := by
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos b).ne']
  have hexp : b + 1 ≤ Real.exp b := by
    linarith [Real.add_one_le_exp b]
  have hrb : Real.exp (-b) * (1 + b) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show 1 + b ≤ Real.exp b by linarith) hr0
    linarith
  have hone : 1 / (1 - Real.exp (-b)) ≤ (1 + b) / b := by
    rw [div_le_div_iff₀ (by linarith) hb]
    nlinarith
  have hpow : 1 / (1 - Real.exp (-b)) ^ (j + 1) ≤ ((1 + b) / b) ^ (j + 1) := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (le_of_lt (one_div_pos.2 (by linarith))) hone (j + 1)
  calc ∑ k ∈ Finset.range N, (k : ℝ) ^ j * Real.exp (-(b * k))
      ≤ ∑ k ∈ Finset.range N, (j.factorial : ℝ) *
        (((k + j).choose j : ℝ) * Real.exp (-b) ^ k) := hsum
    _ = (j.factorial : ℝ) * ∑ k ∈ Finset.range N, ((k + j).choose j : ℝ) * Real.exp (-b) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ (j.factorial : ℝ) * (1 / (1 - Real.exp (-b)) ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left htsum (Nat.cast_nonneg _)
    _ ≤ (j.factorial : ℝ) * ((1 + b) / b) ^ (j + 1) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)

end RingCSP.SumSq3
