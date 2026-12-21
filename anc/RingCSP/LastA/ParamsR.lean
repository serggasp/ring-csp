module

public import RingCSP.LastA.ParamsQ

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp RingCSPSpecLastA

/-! ### Numeric facts about `√2` -/

/-- `1.414 < √2 < 1.4143`. -/
private lemma P3_sqrt2_lt : Real.sqrt 2 < 1.4143 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

private lemma P3_sqrt2_gt : (1.4142 : ℝ) < Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

private lemma P3_sqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by
  linarith [P3_sqrt2_gt]

/-- `1/√2 ≤ 0.7072`. -/
private lemma P3_inv_sqrt2_le : 1 / Real.sqrt 2 ≤ 0.7072 := by
  rw [div_le_iff₀ P3_sqrt2_pos]
  nlinarith [P3_sqrt2_gt]

/-! ### The two sums -/

private lemma P3_zeta_sum (n : ℕ) :
    ∑ l ∈ Finset.range n, zeta l = 1 / 16 - 1 / 2 ^ (n + 4) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, zeta]
    have h : (2 : ℝ) ^ (n + 4) ≠ 0 := by positivity
    rw [show n + 1 + 4 = (n + 4) + 1 by ring, show n + 5 = (n + 4) + 1 by ring, pow_succ]
    field_simp
    ring

private lemma P3_zeta_sum_le (n : ℕ) : ∑ l ∈ Finset.range n, zeta l ≤ 1 / 16 := by
  rw [P3_zeta_sum]
  have : (0 : ℝ) < 1 / 2 ^ (n + 4) := by positivity
  linarith

/-- The total weight `∑_{l=i}^{j-1} (3ζ_l + q_l)` is at most `0.1876`. -/
private lemma P3_sum_le (c₀ x0 : ℕ) (hx : 18 ≤ x0) (hc : c₀ + 5 ≤ 2 ^ x0) (i j : ℕ) :
    ∑ l ∈ Finset.Ico i j, (3 * zeta l + qP c₀ x0 l) ≤ 0.1876 := by
  have hsub : Finset.Ico i j ⊆ Finset.range j := by
    intro l hl
    simp only [Finset.mem_Ico] at hl
    simp [Finset.mem_range, hl.2]
  have hnn : ∀ l ∈ Finset.range j, l ∉ Finset.Ico i j → 0 ≤ 3 * zeta l + qP c₀ x0 l := by
    intro l _ _
    have := (zeta_pos l).le
    have := qP_nonneg c₀ x0 l
    linarith
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub hnn) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (3 : ℝ) * ∑ l ∈ Finset.range j, zeta l ≤ 3 * (1 / 16) :=
    mul_le_mul_of_nonneg_left (P3_zeta_sum_le j) (by norm_num)
  have h2 := qP_sum_le c₀ x0 j hx hc
  norm_num
  linarith

/-! ### The factors -/

theorem rP_lt (c₀ x0 j : ℕ) (hx : 18 ≤ x0) (hc : c₀ + 5 ≤ 2 ^ x0) :
    1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j < 0.81 := by
  have h1 := P3_inv_sqrt2_le
  have h2 := zeta_le j
  have h3 := qP_small c₀ x0 j hx hc
  linarith

theorem rP_prod_le (c₀ x0 : ℕ) (hx : 18 ≤ x0) (hc : c₀ + 5 ≤ 2 ^ x0) (i j : ℕ) (hij : i ≤ j) :
    ∏ l ∈ Finset.Ico i j, (1 / Real.sqrt 2 + 3 * zeta l + qP c₀ x0 l) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 2 - ((j : ℝ) - (i : ℝ)) / 2) := by
  have hs2 := P3_sqrt2_pos
  -- rewrite each factor as `(1/√2) (1 + √2 (3ζ_l + q_l))`
  have hfac : ∀ l ∈ Finset.Ico i j,
      1 / Real.sqrt 2 + 3 * zeta l + qP c₀ x0 l
        = (1 / Real.sqrt 2) * (1 + Real.sqrt 2 * (3 * zeta l + qP c₀ x0 l)) := by
    intro l _
    field_simp
    ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Ico]
  -- the second product is at most `√2`
  have hexp : ∏ l ∈ Finset.Ico i j, (1 + Real.sqrt 2 * (3 * zeta l + qP c₀ x0 l)) ≤
      Real.exp (∑ l ∈ Finset.Ico i j, Real.sqrt 2 * (3 * zeta l + qP c₀ x0 l)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun l _ => ?_) (fun l _ => ?_)
    · have := (zeta_pos l).le
      have := qP_nonneg c₀ x0 l
      have : 0 ≤ Real.sqrt 2 * (3 * zeta l + qP c₀ x0 l) := by positivity
      linarith
    · have := Real.add_one_le_exp (Real.sqrt 2 * (3 * zeta l + qP c₀ x0 l))
      linarith
  have hsum : ∑ l ∈ Finset.Ico i j, Real.sqrt 2 * (3 * zeta l + qP c₀ x0 l) ≤
      Real.log 2 * ((1 : ℝ) / 2) := by
    rw [← Finset.mul_sum]
    have h1 := P3_sum_le c₀ x0 hx hc i j
    have h0 : 0 ≤ ∑ l ∈ Finset.Ico i j, (3 * zeta l + qP c₀ x0 l) := by
      refine Finset.sum_nonneg fun l _ => ?_
      have := (zeta_pos l).le
      have := qP_nonneg c₀ x0 l
      linarith
    have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    nlinarith [P3_sqrt2_lt, hs2]
  have hroot : Real.exp (Real.log 2 * ((1 : ℝ) / 2)) = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
  have hprod2 : ∏ l ∈ Finset.Ico i j, (1 + Real.sqrt 2 * (3 * zeta l + qP c₀ x0 l)) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 2) := by
    refine hexp.trans ?_
    rw [← hroot]
    exact Real.exp_le_exp.2 hsum
  -- the first product is `2 ^ (-(j-i)/2)`
  have hpow : (1 / Real.sqrt 2) ^ (j - i)
      = (2 : ℝ) ^ (-(((j : ℝ) - (i : ℝ)) / 2)) := by
    have hb : (1 / Real.sqrt 2) = (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, one_div]
    rw [hb, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 2)) (j - i), ← Real.rpow_mul (by norm_num)]
    congr 1
    have : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := by
      push_cast [Nat.cast_sub hij]; ring
    rw [this]
    ring
  rw [hpow]
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(((j : ℝ) - (i : ℝ)) / 2)) := by positivity
  calc (2 : ℝ) ^ (-(((j : ℝ) - (i : ℝ)) / 2)) *
        ∏ l ∈ Finset.Ico i j, (1 + Real.sqrt 2 * (3 * zeta l + qP c₀ x0 l))
      ≤ (2 : ℝ) ^ (-(((j : ℝ) - (i : ℝ)) / 2)) * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
        exact mul_le_mul_of_nonneg_left hprod2 hnn
    _ = (2 : ℝ) ^ ((1 : ℝ) / 2 - ((j : ℝ) - (i : ℝ)) / 2) := by
        rw [← Real.rpow_add (by norm_num)]
        ring_nf

end RingCSP.LastA
