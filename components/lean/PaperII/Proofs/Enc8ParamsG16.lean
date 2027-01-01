/-
Paper II, Appendix A, Part G, `enc:parameters`: the parameter facts used by "the number `s`":
`4^h̄ ≤ 4λ`, `4^h ≤ 128 P_h̄`, the geometric sums of the array levels, and the record sums
`Σ_{i<h} (i+1)(t_i+2)⌊n/P_i⌋4^i = O(n)` of `enc:locality` (iii).
-/
import PaperII.Proofs.Enc8ParamsG15

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.multiGoal false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

/-! ### `2^h`, `4^h̄` and `4^h` -/

lemma two_pow_h_le : 2 ^ (params x).h ≤ 4 * lam x.Ngen := by
  have hl : 1 ≤ lam x.Ngen := Enc8Final.lam_pos x.Ngen
  rcases Nat.eq_zero_or_pos (params x).h with h0 | h0
  · rw [h0, pow_zero]; omega
  · by_cases hN : 1 ≤ x.Ngen
    · have hph : (params x).h = hStd (ell x.Ngen) := rfl
      have := Enc8Numbers.two_pow_lt_h (N := x.Ngen) hN (i := (params x).h - 1) (by omega)
      have e : 2 ^ (params x).h = 2 * 2 ^ ((params x).h - 1) := by
        conv_lhs => rw [show (params x).h = ((params x).h - 1) + 1 by omega]
        rw [pow_succ]; ring
      omega
    · have hN0 : x.Ngen = 0 := by omega
      exfalso
      have : (params x).h = 0 := by
        show hStd (ell x.Ngen) = 0
        rw [hN0, Enc8Final.ell0, Enc8Final.hStd1]
      omega

lemma four_pow_hbar_le : 4 ^ (params x).hbar ≤ 4 * lam x.Ngen := by
  have h1 : (4 : ℕ) ^ (params x).hbar = 2 ^ (2 * (params x).hbar) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have h2 : 2 * (params x).hbar ≤ (params x).h := by
    have : (params x).hbar = (params x).h / 2 := rfl
    omega
  calc 4 ^ (params x).hbar = 2 ^ (2 * (params x).hbar) := h1
    _ ≤ 2 ^ (params x).h := Nat.pow_le_pow_right (by norm_num) h2
    _ ≤ 4 * lam x.Ngen := two_pow_h_le

/-- `P_k ≥ 2^{2^k - 1}`. -/
lemma PStd_ge (k : ℕ) : 2 ^ (2 ^ k) ≤ 2 * PStd k := Enc8Numbers.two_pow_two_pow_le k

lemma pow_arith (k : ℕ) : 4 * k + 3 ≤ 2 ^ k + 7 := by
  rcases Nat.lt_or_ge k 5 with hk | hk
  · interval_cases k <;> norm_num
  · induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      have h1 : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
      have h2 : 32 ≤ 2 ^ j := by
        calc (32 : ℕ) = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      omega

/-- `4^h ≤ 128 P_h̄`. -/
lemma four_pow_h_le : 4 ^ (params x).h ≤ 128 * (params x).Pp (params x).hbar := by
  set k := (params x).hbar with hk
  have hh : (params x).h ≤ 2 * k + 1 := by
    have : k = (params x).h / 2 := rfl
    omega
  have hP : (params x).Pp k = PStd k := rfl
  have h1 : (4 : ℕ) ^ (params x).h ≤ 4 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) hh
  have h2 : (4 : ℕ) ^ (2 * k + 1) = 2 ^ (4 * k + 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1; ring
  have h3 := PStd_ge k
  have h4 : 2 ^ (4 * k + 2) ≤ 2 ^ (2 ^ k + 6) :=
    Nat.pow_le_pow_right (by norm_num) (by have := pow_arith k; omega)
  have h5 : 2 ^ (2 ^ k + 6) = 2 ^ (2 ^ k) * 64 := by rw [pow_add]; norm_num
  have h6 : 2 ^ (2 ^ k) * 64 ≤ (2 * PStd k) * 64 := Nat.mul_le_mul_right _ h3
  rw [hP]
  omega

/-! ### Geometric sums of the array levels -/

lemma geom_four (k : ℕ) : ∑ j ∈ range (k + 1), 4 ^ j ≤ 2 * 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have : (4 : ℕ) ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
    omega

/-! ### The record sums -/

lemma nP_mul_le (i : ℕ) :
    nP (keyData x C) (params x) i * (params x).Pp i ≤ (keyData x C).n :=
  Nat.div_mul_le_self _ _

/-- `Σ_{i<h} (i+1)(t_i+2)⌊n/P_i⌋4^i ≤ 2^16 n`. -/
lemma rec_sum_le :
    ((∑ i ∈ range (params x).h,
      (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i * 4 ^ i : ℕ) : ℝ) ≤
      2 ^ 16 * (keyData x C).n := by
  have hn : (0 : ℝ) ≤ ((keyData x C).n : ℝ) := by positivity
  push_cast
  calc ∑ i ∈ range (params x).h,
        ((i : ℝ) + 1) * (((params x).t i : ℝ) + 2) * (nP (keyData x C) (params x) i : ℝ) * 4 ^ i
      ≤ ∑ i ∈ range (params x).h, (3 * 2 ^ 13 * ((keyData x C).n : ℝ)) * ((1 : ℝ) / 2) ^ i := by
        refine sum_le_sum fun i _ => ?_
        have hts : (params x).t i = tStd i := rfl
        have hPs : (params x).Pp i = PStd i := rfl
        have hnP : (nP (keyData x C) (params x) i : ℝ) ≤ ((keyData x C).n : ℝ) / PStd i := by
          have : nP (keyData x C) (params x) i = (keyData x C).n / PStd i := rfl
          rw [this]; exact Nat.cast_div_le
        have hP : (0 : ℝ) < PStd i := by exact_mod_cast Enc8Numbers.PStd_pos i
        have ht1 : (1 : ℝ) ≤ tStd i := by exact_mod_cast Nat.one_le_two_pow
        have hratio := Enc8Numbers.ratio_sq i
        have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ i := by positivity
        have hnP0 : (0 : ℝ) ≤ (nP (keyData x C) (params x) i : ℝ) := by positivity
        have hstep : ((i : ℝ) + 1) * (((params x).t i : ℝ) + 2) *
            (nP (keyData x C) (params x) i : ℝ) * 4 ^ i ≤
            3 * (((i : ℝ) + 1) ^ 2 * 4 ^ i * tStd i) * (((keyData x C).n : ℝ) / PStd i) := by
          rw [hts]
          have h1 : ((tStd i : ℝ)) + 2 ≤ 3 * tStd i := by linarith
          have h2 : ((i : ℝ) + 1) ≤ ((i : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
          have hA : ((i : ℝ) + 1) * ((tStd i : ℝ) + 2) * 4 ^ i ≤
              3 * (((i : ℝ) + 1) ^ 2 * 4 ^ i * tStd i) := by
            have hi0 : (0 : ℝ) ≤ (i : ℝ) := by positivity
            have e1 : ((i : ℝ) + 1) * ((tStd i : ℝ) + 2) * 4 ^ i ≤
                ((i : ℝ) + 1) ^ 2 * (3 * (tStd i : ℝ)) * 4 ^ i := by
              refine mul_le_mul_of_nonneg_right ?_ h4
              exact mul_le_mul h2 h1 (by linarith) (by positivity)
            have e2 : ((i : ℝ) + 1) ^ 2 * (3 * (tStd i : ℝ)) * 4 ^ i =
                3 * (((i : ℝ) + 1) ^ 2 * 4 ^ i * tStd i) := by ring
            linarith
          calc ((i : ℝ) + 1) * ((tStd i : ℝ) + 2) * (nP (keyData x C) (params x) i : ℝ) * 4 ^ i
              = (((i : ℝ) + 1) * ((tStd i : ℝ) + 2) * 4 ^ i) *
                  (nP (keyData x C) (params x) i : ℝ) := by ring
            _ ≤ (3 * (((i : ℝ) + 1) ^ 2 * 4 ^ i * tStd i)) *
                  (nP (keyData x C) (params x) i : ℝ) := mul_le_mul_of_nonneg_right hA hnP0
            _ ≤ (3 * (((i : ℝ) + 1) ^ 2 * 4 ^ i * tStd i)) * (((keyData x C).n : ℝ) / PStd i) :=
                mul_le_mul_of_nonneg_left hnP (by positivity)
        refine hstep.trans ?_
        calc 3 * (((i : ℝ) + 1) ^ 2 * 4 ^ i * tStd i) * (((keyData x C).n : ℝ) / PStd i)
            = 3 * ((keyData x C).n : ℝ) *
                ((((i : ℝ) + 1) ^ 2 * 4 ^ i * tStd i) / PStd i) := by ring
          _ ≤ 3 * ((keyData x C).n : ℝ) * (2 ^ 13 * (1 / 2) ^ i) :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = (3 * 2 ^ 13 * ((keyData x C).n : ℝ)) * ((1 : ℝ) / 2) ^ i := by ring
    _ ≤ 2 * (3 * 2 ^ 13 * ((keyData x C).n : ℝ)) := Enc8Numbers.geom_mul _ _ (by positivity)
    _ ≤ 2 ^ 16 * (keyData x C).n := by nlinarith

end

end Enc8ParamsG

end G

end PaperII.Batch8
