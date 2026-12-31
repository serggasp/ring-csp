module

public import RingCSP.SumSq2.PartUpper

@[expose] public section

namespace RingCSP.SumSq2

open RingCSPSpecA3 RingCSP.A3

/-- One telescoping step: `e^{cx}/y ≤ (2/c)(e^{cy} − e^{cx})` when `y² − x² = 1`. -/
private theorem PartSum_telescope (c x y : ℝ) (hc : 0 < c)
    (hy : 0 < y) (h2 : y ^ 2 - x ^ 2 = 1) :
    Real.exp (c * x) / y ≤ 2 / c * (Real.exp (c * y) - Real.exp (c * x)) := by
  have hd : 1 ≤ (y - x) * (2 * y) := by nlinarith [sq_nonneg (y - x)]
  have hexp : Real.exp (c * y) = Real.exp (c * x) * Real.exp (c * (y - x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : c * (y - x) + 1 ≤ Real.exp (c * (y - x)) := Real.add_one_le_exp _
  have hE : 0 < Real.exp (c * x) := Real.exp_pos _
  have h3 : Real.exp (c * x) * (c * (y - x)) ≤ Real.exp (c * y) - Real.exp (c * x) := by
    rw [hexp]
    nlinarith [mul_le_mul_of_nonneg_left h1 hE.le]
  have h4 : Real.exp (c * x) / y ≤ Real.exp (c * x) * (2 * (y - x)) := by
    rw [div_le_iff₀ hy]
    nlinarith [mul_nonneg hE.le (sub_nonneg.mpr hd)]
  have h5 : Real.exp (c * x) * (2 * (y - x)) ≤ 2 / c * (Real.exp (c * y) - Real.exp (c * x)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [h3, hc]
  linarith

/-- Induction form: `Σ_{j ≤ m} e^{c√j}/√(j+1) ≤ (2/c)(e^{c√(m+1)} − 1)` for every `c > 0`. -/
private theorem PartSum_sum_le (c : ℝ) (hc : 0 < c) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), Real.exp (c * Real.sqrt j) / Real.sqrt ((j : ℝ) + 1) ≤
      2 / c * (Real.exp (c * Real.sqrt ((m : ℝ) + 1)) - 1) := by
  induction m with
  | zero =>
    have h1 : c ≤ Real.exp c - 1 := by linarith [Real.add_one_le_exp c]
    have h2 : (1 : ℝ) ≤ 2 / c * (Real.exp c - 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; nlinarith
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, Real.sqrt_zero, mul_zero,
      Real.exp_zero, Real.sqrt_one, mul_one, div_one]
    exact h2
  | succ m ih =>
    have hy : 0 < Real.sqrt ((m : ℝ) + 1 + 1) := Real.sqrt_pos.mpr (by positivity)
    have e1 : Real.sqrt ((m : ℝ) + 1 + 1) ^ 2 = (m : ℝ) + 1 + 1 := Real.sq_sqrt (by positivity)
    have e2 : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt ((m : ℝ) + 1 + 1) ^ 2 - Real.sqrt ((m : ℝ) + 1) ^ 2 = 1 := by
      rw [e1, e2]; ring
    have ht := PartSum_telescope c _ _ hc hy h2
    have hsplit : 2 / c * (Real.exp (c * Real.sqrt ((m : ℝ) + 1 + 1)) - 1) =
        2 / c * (Real.exp (c * Real.sqrt ((m : ℝ) + 1)) - 1) +
          2 / c * (Real.exp (c * Real.sqrt ((m : ℝ) + 1 + 1)) - Real.exp (c * Real.sqrt ((m : ℝ) + 1))) := by
      ring
    rw [Finset.sum_range_succ]
    push_cast
    linarith [ih, ht, hsplit]

/-- `Σ_{j ≤ m} e^{c√j}/√(j+1) ≤ (2/c) e^{c√(m+1)}`, `c = π√(2/3)`. -/
theorem sum_exp_sqrt_le (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), Real.exp (cHR * Real.sqrt j) / Real.sqrt ((j : ℝ) + 1) ≤
      2 / cHR * Real.exp (cHR * Real.sqrt ((m : ℝ) + 1)) := by
  have hc : 0 < cHR := by unfold cHR; positivity
  have h := PartSum_sum_le cHR hc m
  have hpos : 0 < 2 / cHR := by positivity
  have h2 : 2 / cHR * (Real.exp (cHR * Real.sqrt ((m : ℝ) + 1)) - 1) ≤
      2 / cHR * Real.exp (cHR * Real.sqrt ((m : ℝ) + 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    linarith [Real.exp_pos (cHR * Real.sqrt ((m : ℝ) + 1))]
  exact h.trans h2

/-- `Σ_{j ≤ m} p(j) ≤ (2000/c) e^{c√(m+1)}`. -/
theorem sum_pcount_le (m : ℕ) :
    ((∑ j ∈ Finset.range (m + 1), Fintype.card (Nat.Partition j) : ℕ) : ℝ) ≤
      2000 / cHR * Real.exp (cHR * Real.sqrt ((m : ℝ) + 1)) := by
  have hs := sum_exp_sqrt_le m
  rw [Nat.cast_sum]
  calc ∑ j ∈ Finset.range (m + 1), ((Fintype.card (Nat.Partition j) : ℕ) : ℝ)
      ≤ ∑ j ∈ Finset.range (m + 1),
          1000 * (Real.exp (cHR * Real.sqrt (j : ℝ)) / Real.sqrt ((j : ℝ) + 1)) :=
        Finset.sum_le_sum (fun j _ => part_upper j)
    _ = 1000 * ∑ j ∈ Finset.range (m + 1),
          Real.exp (cHR * Real.sqrt (j : ℝ)) / Real.sqrt ((j : ℝ) + 1) := by
        rw [Finset.mul_sum]
    _ ≤ 1000 * (2 / cHR * Real.exp (cHR * Real.sqrt ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = 2000 / cHR * Real.exp (cHR * Real.sqrt ((m : ℝ) + 1)) := by ring

end RingCSP.SumSq2
