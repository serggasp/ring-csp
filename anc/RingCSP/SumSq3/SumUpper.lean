module

public import RingCSP.Rcsp.PartHRU
public import RingCSP.SumSq3.SumEuler
public import RingCSP.SumSq3.Step3

@[expose] public section

namespace RingCSP.SumSq3

open RingCSPSpecA3 RingCSP.A3

/-- Algebra for the base case: `S ≤ (x+1) E`, `t = √(x+1)`, `E/t · 1/2 ≤ g` give `(x+1) E ≤ 2·10⁹ g`. -/
private lemma SumUpper_alg (x E t g : ℝ) (hE : 0 < E) (ht : 0 < t) (ht2 : t ^ 2 = x + 1)
    (ht1000 : t ≤ 1000) (hg : E / t * (1 / 2) ≤ g) :
    (x + 1) * E ≤ 2 * 10 ^ 9 * g := by
  have ht3 : t ^ 3 ≤ 10 ^ 9 := by
    have := pow_le_pow_left₀ ht.le ht1000 3
    norm_num at this ⊢
    linarith
  have e1 : (x + 1) * E * t = E * t ^ 3 := by rw [← ht2]; ring
  have h1 : (x + 1) * E * t ≤ 10 ^ 9 * E := by
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_left ht3 hE.le]
  have h2 : (x + 1) * E ≤ 10 ^ 9 * (E / t) := by
    rw [← mul_div_assoc, le_div_iff₀ ht]
    exact h1
  linarith

/-- `S(m) = Σ_{j ≤ m} p(j) ≤ 2·10⁹ · gS m`. -/
theorem sum_upper (m : ℕ) :
    ((∑ j ∈ Finset.range (m + 1), Fintype.card (Nat.Partition j) : ℕ) : ℝ) ≤ 2 * 10 ^ 9 * gS m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  by_cases hm : m < 10 ^ 6
  · -- base case: `S(m) ≤ (m+1) e^{c√m}` and `gS m ≥ e^{c√m}/(2√(m+1))`
    have hpoint : ∀ j ∈ Finset.range (m + 1),
        (Fintype.card (Nat.Partition j) : ℝ) ≤ Real.exp (cHR * Real.sqrt m) := by
      intro j hj
      have hjm : j ≤ m := by
        simp only [Finset.mem_range] at hj
        omega
      have hlog := RingCSP.Rcsp.hr_upper j
      have hpos : (0 : ℝ) < Fintype.card (Nat.Partition j) := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete j⟩
      have hcj : cHR * Real.sqrt j = Real.pi * Real.sqrt (2 * (j : ℝ) / 3) := by
        unfold cHR
        rw [mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
          show (2 : ℝ) / 3 * j = 2 * j / 3 by ring]
      have hle : (Fintype.card (Nat.Partition j) : ℝ) ≤ Real.exp (cHR * Real.sqrt j) := by
        rw [hcj]
        exact (Real.log_le_iff_le_exp hpos).mp hlog
      refine hle.trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hjm))
        (by unfold cHR; positivity)
    have hS : ((∑ j ∈ Finset.range (m + 1), Fintype.card (Nat.Partition j) : ℕ) : ℝ) ≤
        ((m : ℝ) + 1) * Real.exp (cHR * Real.sqrt m) := by
      push_cast
      calc _ ≤ ∑ j ∈ Finset.range (m + 1), Real.exp (cHR * Real.sqrt m) :=
            Finset.sum_le_sum hpoint
        _ = ((m : ℝ) + 1) * Real.exp (cHR * Real.sqrt m) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
    have hm' : (m : ℝ) + 1 ≤ 10 ^ 6 := by
      have : m + 1 ≤ 10 ^ 6 := by omega
      exact_mod_cast this
    have ht2 : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 :=
      Real.sq_sqrt (by positivity)
    have ht1000 : Real.sqrt ((m : ℝ) + 1) ≤ 1000 := by
      nlinarith [Real.sqrt_nonneg ((m : ℝ) + 1)]
    have ht : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hE : 0 < Real.exp (cHR * Real.sqrt m) := Real.exp_pos _
    have hg : Real.exp (cHR * Real.sqrt m) / Real.sqrt ((m : ℝ) + 1) * (1 / 2) ≤ gS m := by
      unfold gS
      exact mul_le_mul_of_nonneg_left (phiS_ge (m : ℝ) (by positivity))
        (by positivity)
    exact le_trans hS (SumUpper_alg (m : ℝ) _ _ _ hE ht ht2 ht1000 hg)
  · -- induction step: `m S(m) = Σ_k (σ(k)+1) S(m−k) ≤ 2·10⁹ Σ_k (σ(k)+1) g(m−k) ≤ 2·10⁹ m g(m)`
    push Not at hm
    have hmpos : (0 : ℝ) < m := by
      have : (10 ^ 6 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have heR : (m : ℝ) * ((∑ j ∈ Finset.range (m + 1), Fintype.card (Nat.Partition j) : ℕ) : ℝ) =
        ∑ k ∈ Finset.Icc 1 m, ((ArithmeticFunction.sigma 1 k : ℝ) + 1) *
          ((∑ j ∈ Finset.range (m - k + 1), Fintype.card (Nat.Partition j) : ℕ) : ℝ) := by
      exact_mod_cast sum_euler m
    have hsum : ∑ k ∈ Finset.Icc 1 m, ((ArithmeticFunction.sigma 1 k : ℝ) + 1) *
          ((∑ j ∈ Finset.range (m - k + 1), Fintype.card (Nat.Partition j) : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 m, ((ArithmeticFunction.sigma 1 k : ℝ) + 1) *
          (2 * 10 ^ 9 * gS ((m - k : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk1 := Finset.mem_Icc.mp hk
      exact mul_le_mul_of_nonneg_left (ih (m - k) (by omega)) (by positivity)
    have hscale : ∑ k ∈ Finset.Icc 1 m, ((ArithmeticFunction.sigma 1 k : ℝ) + 1) *
          (2 * 10 ^ 9 * gS ((m - k : ℕ) : ℝ)) =
        2 * 10 ^ 9 * ∑ k ∈ Finset.Icc 1 m, ((ArithmeticFunction.sigma 1 k : ℝ) + 1) *
          gS ((m - k : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hstep := step3 m (by omega)
    have key : (m : ℝ) * ((∑ j ∈ Finset.range (m + 1), Fintype.card (Nat.Partition j) : ℕ) : ℝ) ≤
        (m : ℝ) * (2 * 10 ^ 9 * gS m) := by
      rw [heR]
      calc _ ≤ _ := hsum
        _ = _ := hscale
        _ ≤ 2 * 10 ^ 9 * ((m : ℝ) * gS m) := mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = _ := by ring
    exact le_of_mul_le_mul_left key hmpos

/-- `Σ_{j ≤ m} p(j) ≤ 2·10⁹ · e^{c√m}/√(m+1)`, `c = π√(2/3)`. -/
theorem sum_pcount_le3 (m : ℕ) :
    ((∑ j ∈ Finset.range (m + 1), Fintype.card (Nat.Partition j) : ℕ) : ℝ) ≤
      2 * 10 ^ 9 * (Real.exp (cHR * Real.sqrt m) / Real.sqrt ((m : ℝ) + 1)) := by
  refine le_trans (sum_upper m) ?_
  have hm : (0 : ℝ) ≤ m := by positivity
  have hG : 0 ≤ Real.exp (cHR * Real.sqrt m) / Real.sqrt ((m : ℝ) + 1) := by positivity
  unfold gS
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hG (phiS_le_one m hm))
    (by norm_num)

end RingCSP.SumSq3
