module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.PartEuler
public import RingCSP.A3.PartStep

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

private lemma pl_c_sq : cHR ^ 2 = 2 * Real.pi ^ 2 / 3 := by
  unfold cHR; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

private lemma pl_base (m : ℕ) (hm : m < 2500000) :
    Real.exp (-4096) * (Real.exp (cHR * Real.sqrt m) / ((m : ℝ) + 2) ^ 2) ≤ 1 := by
  have hc0 : 0 ≤ cHR := by unfold cHR; positivity
  have hp2 := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have hmr : (m : ℝ) ≤ 2500000 := by exact_mod_cast hm.le
  have hx : cHR * Real.sqrt m ≤ 4096 := by
    have hsq : (cHR * Real.sqrt m) ^ 2 ≤ 4096 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), pl_c_sq]
      have : Real.pi ^ 2 ≤ 3.15 ^ 2 := by nlinarith
      nlinarith
    have : 0 ≤ cHR * Real.sqrt m := by positivity
    nlinarith
  rw [← mul_div_assoc, ← Real.exp_add, div_le_one (by positivity)]
  have h1 : Real.exp (-4096 + cHR * Real.sqrt m) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have h2 : (1 : ℝ) ≤ ((m : ℝ) + 2) ^ 2 := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  linarith

private lemma pl_main (m : ℕ) :
    Real.exp (-4096) * (Real.exp (cHR * Real.sqrt m) / ((m : ℝ) + 2) ^ 2) ≤
      (Fintype.card (Nat.Partition m) : ℝ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hcard : (1 : ℝ) ≤ Fintype.card (Nat.Partition m) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete m⟩
  by_cases hm : m < 2500000
  · exact (pl_base m hm).trans hcard
  · push Not at hm
    have heR : (m : ℝ) * (Fintype.card (Nat.Partition m) : ℝ) =
        ∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 k : ℝ) *
          (Fintype.card (Nat.Partition (m - k)) : ℝ) := by
      exact_mod_cast part_euler m
    have hstep := part_step m hm
    have hsum : ∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 k : ℝ) *
          (Real.exp (-4096) * (Real.exp (cHR * Real.sqrt ((m - k : ℕ) : ℝ)) /
            (((m - k : ℕ) : ℝ) + 2) ^ 2)) ≤
        ∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 k : ℝ) *
          (Fintype.card (Nat.Partition (m - k)) : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      exact mul_le_mul_of_nonneg_left (ih (m - k) (by omega)) (by positivity)
    have hmpos : (0 : ℝ) < m := by
      have : (2500000 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have key : (m : ℝ) * (Real.exp (-4096) * (Real.exp (cHR * Real.sqrt m) / ((m : ℝ) + 2) ^ 2)) ≤
        (m : ℝ) * (Fintype.card (Nat.Partition m) : ℝ) := by
      calc (m : ℝ) * (Real.exp (-4096) * (Real.exp (cHR * Real.sqrt m) / ((m : ℝ) + 2) ^ 2))
          = Real.exp (-4096) * ((m : ℝ) * (Real.exp (cHR * Real.sqrt m) / ((m : ℝ) + 2) ^ 2)) := by
            ring
        _ ≤ Real.exp (-4096) * ∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 k : ℝ) *
            (Real.exp (cHR * Real.sqrt ((m - k : ℕ) : ℝ)) / (((m - k : ℕ) : ℝ) + 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
        _ = ∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 k : ℝ) *
            (Real.exp (-4096) * (Real.exp (cHR * Real.sqrt ((m - k : ℕ) : ℝ)) /
              (((m - k : ℕ) : ℝ) + 2) ^ 2)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ _ := hsum
        _ = _ := heR.symm
    exact le_of_mul_le_mul_left key hmpos

theorem thm_part_lower : ThmPartLower := by
  intro n
  have h := pl_main n
  have hpos : 0 < Real.exp (-4096) * (Real.exp (cHR * Real.sqrt n) / ((n : ℝ) + 2) ^ 2) := by
    positivity
  have hl := Real.log_le_log hpos h
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_div (Real.exp_pos _).ne'
    (by positivity), Real.log_exp, Real.log_exp, Real.log_pow] at hl
  push_cast at hl ⊢
  linarith

end RingCSP.A3
