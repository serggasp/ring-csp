module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem LopBinom_le (a c : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) :
    ((((Icc 1 c).powerset.filter fun C => C.card ≤ a).card : ℕ) : ℝ) ≤
      (Real.exp 1 * c / a) ^ a := by
  set S := (Icc 1 c).powerset.filter fun C => C.card ≤ a with hSdef
  have hc : 1 ≤ c := le_trans ha hac
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  set x : ℝ := (a : ℝ) / c with hx
  have hx0 : 0 < x := div_pos hapos hcpos
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hcpos]
    exact_mod_cast hac
  have hcard : (Icc 1 c).card = c := by simp
  have hxa : 0 < x ^ a := pow_pos hx0 a
  -- the sets of size at most `a` carry weight at least `x ^ a`
  have h1 : x ^ a * (S.card : ℝ) ≤ ∑ C ∈ (Icc 1 c).powerset, x ^ C.card := by
    have hS : ∑ C ∈ S, x ^ a ≤ ∑ C ∈ S, x ^ C.card := Finset.sum_le_sum fun C hC => by
      have hCa : C.card ≤ a := (Finset.mem_filter.mp hC).2
      exact pow_le_pow_of_le_one hx0.le hx1 hCa
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hS
    calc x ^ a * (S.card : ℝ) ≤ ∑ C ∈ S, x ^ C.card := hS
      _ ≤ ∑ C ∈ (Icc 1 c).powerset, x ^ C.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
  -- the full weighted sum is (1 + x) ^ c
  have h2 : ∑ C ∈ (Icc 1 c).powerset, x ^ C.card = (x + 1) ^ c := by
    have h := Finset.sum_pow_mul_eq_add_pow x 1 (Icc 1 c)
    simp only [one_pow, mul_one, hcard] at h
    exact h
  -- 1 + x ≤ exp x and x * c = a
  have h3 : (x + 1) ^ c ≤ Real.exp a := by
    have h := Real.add_one_le_exp x
    calc (x + 1) ^ c ≤ (Real.exp x) ^ c := pow_le_pow_left₀ (by positivity) (by linarith) c
      _ = Real.exp (c * x) := (Real.exp_nat_mul x c).symm
      _ = Real.exp a := by
        congr 1
        rw [hx]
        field_simp
  have h4 : Real.exp a = Real.exp 1 ^ a := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hfin : (S.card : ℝ) * x ^ a ≤ Real.exp 1 ^ a := by
    linarith [h1, h2, h3, h4, mul_comm (S.card : ℝ) (x ^ a)]
  have hdiv : Real.exp 1 * c / a = Real.exp 1 / x := by
    rw [hx]
    field_simp
  rw [hdiv, div_pow, le_div_iff₀ hxa]
  exact hfin

end RingCSP.Sparse
