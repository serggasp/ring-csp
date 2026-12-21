module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.PartEuler
public import RingCSP.A3.PartLowerSharpStep
public import RingCSP.A3.SosPolylogOfU

/-!
# The sharp Hardy–Ramanujan lower bound `log p(n) ≥ c√n − log(n+2) − b`, and the sum-of-squares
count with the paper's exponent `4 + 2√2`

`p(m) ≥ e^{c√m − 300000}/(m+2)` by strong induction: for `m < 10^10`, `c√m ≤ 300000`; for
`n ≥ 10^10`, `n p(n) = Σ σ(k) p(n−k)` (`part_euler`) and `sharp_step`. Then `PartLower 1 300000`,
and `sos_polylog_of 1 300000` gives `r ≤ C · 2^{√2 λ} · (λ+2)^{4 + 2√2}`.
-/

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

private lemma plsh_c_sq : cHR ^ 2 = 2 * Real.pi ^ 2 / 3 := by
  unfold cHR; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

private lemma plsh_base (m : ℕ) (hm : m < 10 ^ 10) :
    Real.exp (-300000) * (Real.exp (cHR * Real.sqrt m) / ((m : ℝ) + 2)) ≤ 1 := by
  have hc0 : 0 ≤ cHR := by unfold cHR; positivity
  have hp2 := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have hmr : (m : ℝ) ≤ 10 ^ 10 := by exact_mod_cast hm.le
  have hx : cHR * Real.sqrt m ≤ 300000 := by
    have hsq : (cHR * Real.sqrt m) ^ 2 ≤ 300000 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), plsh_c_sq]
      have : Real.pi ^ 2 ≤ 3.15 ^ 2 := by nlinarith
      nlinarith
    have : 0 ≤ cHR * Real.sqrt m := by positivity
    nlinarith
  rw [← mul_div_assoc, ← Real.exp_add, div_le_one (by positivity)]
  have h1 : Real.exp (-300000 + cHR * Real.sqrt m) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have h2 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  linarith

private lemma plsh_main (m : ℕ) :
    Real.exp (-300000) * (Real.exp (cHR * Real.sqrt m) / ((m : ℝ) + 2)) ≤
      (Fintype.card (Nat.Partition m) : ℝ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hcard : (1 : ℝ) ≤ Fintype.card (Nat.Partition m) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete m⟩
  by_cases hm : m < 10 ^ 10
  · exact (plsh_base m hm).trans hcard
  · push Not at hm
    have heR : (m : ℝ) * (Fintype.card (Nat.Partition m) : ℝ) =
        ∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 k : ℝ) *
          (Fintype.card (Nat.Partition (m - k)) : ℝ) := by
      exact_mod_cast part_euler m
    have hstep := sharp_step m hm
    have hsum : ∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 k : ℝ) *
          (Real.exp (-300000) * (Real.exp (cHR * Real.sqrt ((m - k : ℕ) : ℝ)) /
            (((m - k : ℕ) : ℝ) + 2))) ≤
        ∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 k : ℝ) *
          (Fintype.card (Nat.Partition (m - k)) : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      exact mul_le_mul_of_nonneg_left (ih (m - k) (by omega)) (by positivity)
    have hmpos : (0 : ℝ) < m := by
      have : (10 ^ 10 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have key : (m : ℝ) * (Real.exp (-300000) * (Real.exp (cHR * Real.sqrt m) / ((m : ℝ) + 2))) ≤
        (m : ℝ) * (Fintype.card (Nat.Partition m) : ℝ) := by
      calc (m : ℝ) * (Real.exp (-300000) * (Real.exp (cHR * Real.sqrt m) / ((m : ℝ) + 2)))
          = Real.exp (-300000) * ((m : ℝ) * (Real.exp (cHR * Real.sqrt m) / ((m : ℝ) + 2))) := by
            ring
        _ ≤ Real.exp (-300000) * ∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 k : ℝ) *
            (Real.exp (cHR * Real.sqrt ((m - k : ℕ) : ℝ)) / (((m - k : ℕ) : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
        _ = ∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 k : ℝ) *
            (Real.exp (-300000) * (Real.exp (cHR * Real.sqrt ((m - k : ℕ) : ℝ)) /
              (((m - k : ℕ) : ℝ) + 2))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ _ := hsum
        _ = _ := heR.symm
    exact le_of_mul_le_mul_left key hmpos

/-- The sharp Hardy–Ramanujan order: `log p(n) ≥ c√n − log(n+2) − b`. -/
theorem thm_part_lower_sharp : ∃ b : ℝ, 0 ≤ b ∧ PartLower 1 b := by
  refine ⟨300000, by norm_num, ?_⟩
  intro n
  have h := plsh_main n
  have hpos : 0 < Real.exp (-300000) * (Real.exp (cHR * Real.sqrt n) / ((n : ℝ) + 2)) := by
    positivity
  have hl := Real.log_le_log hpos h
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_div (Real.exp_pos _).ne'
    hn2.ne', Real.log_exp, Real.log_exp] at hl
  linarith

/-- The sum-of-squares count with the paper's exponent:
`r ≤ C · N^{√2} · (log₂ N + 2)^{4 + 2√2}`, `N = 2^λ`. -/
theorem thm_sum_squares_hr : ∃ C : ℝ, 0 < C ∧ ∀ lam : ℕ, 1 ≤ lam →
    ∃ (r : ℕ) (F F' : Fin r → Fin (2 ^ lam) → Fin (2 ^ lam) → ℤ),
      SosIdentity (2 ^ lam) r F F' ∧
      (r : ℝ) ≤ C * (2 : ℝ) ^ (Real.sqrt 2 * lam) * ((lam : ℝ) + 2) ^ (4 + 2 * Real.sqrt 2) := by
  obtain ⟨b, hb, hP⟩ := thm_part_lower_sharp
  refine ⟨polyC 1 b, ?_, fun lam hlam => ?_⟩
  · unfold polyC
    have hK : 0 < polyK 1 b := by unfold polyK; positivity
    have := Real.rpow_pos_of_pos hK (2 + Real.sqrt 2 * 1)
    positivity
  · obtain ⟨r, F, F', hF, hr⟩ := sos_polylog_of 1 b (by norm_num) hb hP lam hlam
    refine ⟨r, F, F', hF, ?_⟩
    simpa only [mul_one] using hr

/-- `lem:part-lower`(i) with its explicit constant: `log p(n) ≥ c√n − log(n+2) − 3·10^5`. -/
theorem thm_part_lower_sharp_explicit : PartLower 1 300000 := by
  intro n
  have h := plsh_main n
  have hpos : 0 < Real.exp (-300000) * (Real.exp (cHR * Real.sqrt n) / ((n : ℝ) + 2)) := by
    positivity
  have hl := Real.log_le_log hpos h
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_div (Real.exp_pos _).ne'
    hn2.ne', Real.log_exp, Real.log_exp] at hl
  linarith

/-- `thm:sum-squares`(ii) with the paper's explicit constant `C = C_{1, 3·10^5}` (`polyC 1 300000`). -/
theorem thm_sum_squares_hr_explicit : ∀ lam : ℕ, 1 ≤ lam →
    ∃ (r : ℕ) (F F' : Fin r → Fin (2 ^ lam) → Fin (2 ^ lam) → ℤ),
      SosIdentity (2 ^ lam) r F F' ∧
      (r : ℝ) ≤ polyC 1 300000 * (2 : ℝ) ^ (Real.sqrt 2 * lam) *
        ((lam : ℝ) + 2) ^ (4 + 2 * Real.sqrt 2) := by
  intro lam hlam
  obtain ⟨r, F, F', hF, hr⟩ :=
    sos_polylog_of 1 300000 (by norm_num) (by norm_num) thm_part_lower_sharp_explicit lam hlam
  exact ⟨r, F, F', hF, by simpa only [mul_one] using hr⟩

end RingCSP.A3
