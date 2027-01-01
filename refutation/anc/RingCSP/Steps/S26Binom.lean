module

public import RingCSP.Steps.ProfDefs

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps

/-- `C(t,x) ≤ (e t / x)^x` for `x ≥ 1`. -/
private theorem S26_choose_le (t x : ℕ) (hx : 1 ≤ x) :
    ((t.choose x : ℕ) : ℝ) ≤ (Real.exp 1 * t / x) ^ x := by
  have hxpos : (0:ℝ) < x := by exact_mod_cast hx
  have hfac : (0:ℝ) < (x.factorial : ℝ) := by exact_mod_cast x.factorial_pos
  have h1 : ((t.choose x : ℕ) : ℝ) ≤ (t:ℝ)^x / (x.factorial : ℝ) :=
    Nat.choose_le_pow_div (α := ℝ) x t
  have h2 : (x:ℝ)^x / (x.factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp (x := (x:ℝ)) (Nat.cast_nonneg x) x
  have he : Real.exp (x:ℝ) = Real.exp 1 ^ x := by rw [← Real.exp_nat_mul, mul_one]
  have h3 : (x:ℝ)^x ≤ Real.exp 1 ^ x * (x.factorial : ℝ) := by
    rw [div_le_iff₀ hfac, he] at h2
    exact h2
  calc ((t.choose x : ℕ) : ℝ) ≤ (t:ℝ)^x / (x.factorial : ℝ) := h1
    _ ≤ (Real.exp 1 * t / x) ^ x := by
      rw [div_pow, mul_pow, div_le_div_iff₀ hfac (pow_pos hxpos x)]
      have ht : (0:ℝ) ≤ (t:ℝ)^x := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 ht]

/-- The logarithmic monotonicity `x (1 + log t - log x) ≤ y (1 + log t - log y)` for
`1 ≤ x ≤ y ≤ t`. -/
private theorem S26_mono (t x y : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y) (hyt : y ≤ t) :
    (x:ℝ) * (1 + Real.log t - Real.log x) ≤ (y:ℝ) * (1 + Real.log t - Real.log y) := by
  have ha : (0:ℝ) < x := by exact_mod_cast hx
  have hb : (0:ℝ) < y := by exact_mod_cast (le_trans hx hxy)
  have hT : (0:ℝ) < t := by exact_mod_cast (le_trans (le_trans hx hxy) hyt)
  have hab : (x:ℝ) ≤ y := by exact_mod_cast hxy
  have hbT : (y:ℝ) ≤ t := by exact_mod_cast hyt
  have hlog1 : Real.log ((y:ℝ) / x) ≤ (y:ℝ) / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hb ha)
  have hlog2 : Real.log ((y:ℝ) / x) = Real.log y - Real.log x :=
    Real.log_div hb.ne' ha.ne'
  have hA : (x:ℝ) * (Real.log y - Real.log x) ≤ (y:ℝ) - x := by
    have e1 : (x:ℝ) * ((y:ℝ) / x - 1) = (y:ℝ) - x := by field_simp
    rw [← hlog2]
    nlinarith [mul_le_mul_of_nonneg_left hlog1 ha.le]
  have hB : (y:ℝ) * Real.log y - (x:ℝ) * Real.log x ≤ ((y:ℝ) - x) * (Real.log y + 1) := by
    nlinarith [hA]
  have hC : ((y:ℝ) - x) * (Real.log y + 1) ≤ ((y:ℝ) - x) * (Real.log t + 1) := by
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.2 hab)
    linarith [Real.log_le_log hb hbT]
  nlinarith [hB, hC]

/-- `1 ≤ log 3`. -/
private theorem S26_log3 : 1 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  linarith [Real.exp_one_lt_d9]

theorem logb_choose_width (t x y : ℕ) (hxy : x ≤ y) (hy : 1 ≤ y) :
    Real.logb 2 (t.choose x) ≤ y * max 1 (Real.logb 2 (3 * t / y)) := by
  have hM1 : (1:ℝ) ≤ max 1 (Real.logb 2 (3 * (t:ℝ) / y)) := le_max_left _ _
  have hMlog : Real.logb 2 (3 * (t:ℝ) / y) ≤ max 1 (Real.logb 2 (3 * (t:ℝ) / y)) :=
    le_max_right _ _
  have hy0 : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnn : 0 ≤ (y:ℝ) * max 1 (Real.logb 2 (3 * (t:ℝ) / y)) * Real.log 2 :=
    mul_nonneg (mul_nonneg hy0.le (by linarith)) hl2.le
  have hMlog' : Real.log (3 * (t:ℝ) / y) ≤ max 1 (Real.logb 2 (3 * (t:ℝ) / y)) * Real.log 2 :=
    (div_le_iff₀ hl2).1 hMlog
  rw [Real.logb, div_le_iff₀ hl2]
  rcases Nat.eq_zero_or_pos (t.choose x) with hC | hC
  · rw [hC]
    simpa using hnn
  rcases Nat.eq_zero_or_pos x with hx0 | hx1
  · rw [hx0, Nat.choose_zero_right]
    simpa using hnn
  have hCr : (0:ℝ) < (t.choose x : ℕ) := by exact_mod_cast hC
  by_cases hyt : t ≤ y
  · -- `y ≥ t`: `C(t,x) ≤ 2^t ≤ 2^y`
    have hC2 : ((t.choose x : ℕ) : ℝ) ≤ 2 ^ y := by
      exact_mod_cast (Nat.choose_le_two_pow t x).trans (Nat.pow_le_pow_right (by norm_num) hyt)
    have h := Real.log_le_log hCr hC2
    rw [Real.log_pow] at h
    nlinarith [mul_nonneg (mul_nonneg hy0.le hl2.le) (sub_nonneg.2 hM1)]
  · -- `y < t`
    have hyt' : y ≤ t := by omega
    have hxt : x ≤ t := le_trans hxy hyt'
    have hA := S26_choose_le t x hx1
    have hTr : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have hlogE : Real.log (Real.exp 1 * t / x) = 1 + Real.log t - Real.log x := by
      rw [Real.log_div (mul_pos (Real.exp_pos 1) hTr).ne' (by positivity),
        Real.log_mul (Real.exp_pos 1).ne' hTr.ne', Real.log_exp]
    have hlogC : Real.log (t.choose x : ℕ) ≤ (x:ℝ) * (1 + Real.log t - Real.log x) := by
      have h := Real.log_le_log hCr hA
      rw [Real.log_pow, hlogE] at h
      exact h
    have hlogY : Real.log (3 * (t:ℝ) / y) = Real.log 3 + Real.log t - Real.log y := by
      rw [Real.log_div (by positivity) hy0.ne', Real.log_mul (by norm_num) hTr.ne']
    calc Real.log (t.choose x : ℕ) ≤ (x:ℝ) * (1 + Real.log t - Real.log x) := hlogC
      _ ≤ (y:ℝ) * (1 + Real.log t - Real.log y) := S26_mono t x y hx1 hxy hyt'
      _ ≤ (y:ℝ) * (Real.log 3 + Real.log t - Real.log y) :=
          mul_le_mul_of_nonneg_left (by linarith [S26_log3]) hy0.le
      _ = (y:ℝ) * Real.log (3 * (t:ℝ) / y) := by rw [hlogY]
      _ ≤ (y:ℝ) * (max 1 (Real.logb 2 (3 * (t:ℝ) / y)) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hMlog' hy0.le
      _ = (y:ℝ) * max 1 (Real.logb 2 (3 * (t:ℝ) / y)) * Real.log 2 := by ring

/-- `C(a,b) C(c,d) ≤ C(a+c, b+d)` (Vandermonde). -/
private theorem S26_vand (a b c d : ℕ) : a.choose b * c.choose d ≤ (a + c).choose (b + d) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => a.choose ij.1 * c.choose ij.2)
    (a := (b, d)) (fun _ _ => Nat.zero_le _) (by simp)

theorem prod_choose_le {ι : Type} (s : Finset ι) (t x : ι → ℕ) :
    ∏ i ∈ s, (t i).choose (x i) ≤ (∑ i ∈ s, t i).choose (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    calc (t a).choose (x a) * ∏ i ∈ s, (t i).choose (x i)
        ≤ (t a).choose (x a) * (∑ i ∈ s, t i).choose (∑ i ∈ s, x i) := Nat.mul_le_mul le_rfl ih
      _ ≤ (t a + ∑ i ∈ s, t i).choose (x a + ∑ i ∈ s, x i) := S26_vand _ _ _ _

end RingCSP.Steps
