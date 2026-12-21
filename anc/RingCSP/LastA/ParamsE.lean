module

public import RingCSP.LastA.ParamsR

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp RingCSPSpecLastA

/-! ### Numeric preliminaries -/

private lemma P4_sqrt2_lt : Real.sqrt 2 < 1.4143 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

private lemma P4_sqrt2_gt : (1.4142 : ℝ) < Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

private lemma P4_sqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by linarith [P4_sqrt2_gt]

private lemma P4_inv_sqrt2_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by
  positivity

/-- `2^{n/2} = (√2)^n`. -/
private lemma P4_rpow_half (n : ℕ) : (2 : ℝ) ^ ((n : ℝ) / 2) = Real.sqrt 2 ^ n := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) n,
    ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- `(1/√2)^n 2^{n/2} = 1`. -/
private lemma P4_weight_cancel (n : ℕ) :
    (1 / Real.sqrt 2) ^ n * (2 : ℝ) ^ ((n : ℝ) / 2) = 1 := by
  rw [P4_rpow_half, div_pow, one_pow, div_mul_cancel₀]
  positivity

/-- `2^{18} ≤ K̂_j` for `x₀ ≥ 18`. -/
private lemma P4_Khat_ge (x0 j : ℕ) (hx : 18 ≤ x0) : (262144 : ℝ) ≤ (Khat x0 j : ℝ) := by
  have h1 : 18 ≤ x0 * 2 ^ j := by
    have : (1 : ℕ) ≤ 2 ^ j := Nat.one_le_two_pow
    nlinarith
  have h2 : (2 : ℕ) ^ 18 ≤ Khat x0 j := by
    rw [Khat_eq]
    exact Nat.pow_le_pow_right (by norm_num) (h1.trans (kk_lower x0 j))
  have h3 : ((2 ^ 18 : ℕ) : ℝ) ≤ (Khat x0 j : ℝ) := by exact_mod_cast h2
  refine le_trans (le_of_eq ?_) h3
  norm_num

private lemma P4_Khat_pos (x0 j : ℕ) (hx : 18 ≤ x0) : (0 : ℝ) < (Khat x0 j : ℝ) :=
  lt_of_lt_of_le (by norm_num) (P4_Khat_ge x0 j hx)

private lemma P4_Khat_term_le (x0 j : ℕ) (hx : 18 ≤ x0) : 3 / (Khat x0 j : ℝ) ≤ 1 / 10000 := by
  rw [div_le_div_iff₀ (P4_Khat_pos x0 j hx) (by norm_num)]
  linarith [P4_Khat_ge x0 j hx]

/-! ### Positivity and the bound `ê_j ≤ 1/2` -/

private lemma P4_pos (c₀ x0 : ℕ) (hx : 18 ≤ x0) (j : ℕ) : 0 < ehatP c₀ x0 j := by
  induction j with
  | zero => norm_num [ehatP]
  | succ j ih =>
    simp only [ehatP]
    have hr : 0 < 1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j := by
      have := zeta_pos j
      have := qP_nonneg c₀ x0 j
      have := P4_inv_sqrt2_pos
      linarith
    have h1 : 0 < (1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j) * ehatP c₀ x0 j := mul_pos hr ih
    have h2 : 0 ≤ qP c₀ x0 j := qP_nonneg c₀ x0 j
    have h3 : 0 < 3 / (Khat x0 j : ℝ) := by
      have := P4_Khat_pos x0 j hx
      positivity
    linarith

private lemma P4_le_half (c₀ x0 : ℕ) (hx : 18 ≤ x0) (hc : c₀ + 5 ≤ 2 ^ x0) (j : ℕ) :
    ehatP c₀ x0 j ≤ 1 / 2 := by
  induction j with
  | zero => norm_num [ehatP]
  | succ j ih =>
    simp only [ehatP]
    have hpos := (P4_pos c₀ x0 hx j).le
    have hr := rP_lt c₀ x0 j hx hc
    have hr0 : 0 < 1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j := by
      have := zeta_pos j
      have := qP_nonneg c₀ x0 j
      have := P4_inv_sqrt2_pos
      linarith
    have hq := qP_small c₀ x0 j hx hc
    have hK := P4_Khat_term_le x0 j hx
    nlinarith [mul_le_mul_of_nonneg_left ih hr0.le]

/-! ### The unrolled recursion -/

/-- The invariant of the unrolled recursion: `ê_j ≤ (∏_{l<j} r̂_l)(1/2 + ∑_{i<j}(q_i+3/K̂_i)
2^{(i+1)/2})`. -/
private lemma P4_unroll (c₀ x0 : ℕ) (hx : 18 ≤ x0) (j : ℕ) :
    ehatP c₀ x0 j ≤
      (∏ l ∈ Finset.range j, (1 / Real.sqrt 2 + 3 * zeta l + qP c₀ x0 l)) *
        (1 / 2 + ∑ i ∈ Finset.range j,
          (qP c₀ x0 i + 3 / (Khat x0 i : ℝ)) * (2 : ℝ) ^ (((i : ℝ) + 1) / 2)) := by
  have hrpos : ∀ l : ℕ, 0 < 1 / Real.sqrt 2 + 3 * zeta l + qP c₀ x0 l := by
    intro l
    have := zeta_pos l
    have := qP_nonneg c₀ x0 l
    have := P4_inv_sqrt2_pos
    linarith
  -- a lower bound on the products
  have hprod_low : ∀ n : ℕ,
      (1 / Real.sqrt 2) ^ n ≤ ∏ l ∈ Finset.range n, (1 / Real.sqrt 2 + 3 * zeta l + qP c₀ x0 l) := by
    intro n
    calc (1 / Real.sqrt 2) ^ n = ∏ _l ∈ Finset.range n, (1 / Real.sqrt 2) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ _ := by
          refine Finset.prod_le_prod₀ (fun l _ => P4_inv_sqrt2_pos.le) (fun l _ => ?_)
          have := (zeta_pos l).le
          have := qP_nonneg c₀ x0 l
          linarith
  induction j with
  | zero => norm_num [ehatP]
  | succ j ih =>
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range j,
        (qP c₀ x0 i + 3 / (Khat x0 i : ℝ)) * (2 : ℝ) ^ (((i : ℝ) + 1) / 2) := by
      refine Finset.sum_nonneg fun i _ => ?_
      have := qP_nonneg c₀ x0 i
      have := (P4_Khat_pos x0 i hx).le
      positivity
    have hterm0 : 0 ≤ qP c₀ x0 j + 3 / (Khat x0 j : ℝ) := by
      have := qP_nonneg c₀ x0 j
      have := (P4_Khat_pos x0 j hx).le
      positivity
    -- the key cancellation `1 ≤ (∏_{l<j+1} r̂_l) 2^{(j+1)/2}`
    have hcancel : (1 : ℝ) ≤
        (∏ l ∈ Finset.range (j + 1), (1 / Real.sqrt 2 + 3 * zeta l + qP c₀ x0 l)) *
          (2 : ℝ) ^ (((j : ℝ) + 1) / 2) := by
      have hw : (2 : ℝ) ^ (((j : ℝ) + 1) / 2) = (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) := by
        push_cast; ring_nf
      have h1 := P4_weight_cancel (j + 1)
      have h2 := hprod_low (j + 1)
      have hwpos : (0 : ℝ) < (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) := by positivity
      rw [hw]
      calc (1 : ℝ) = (1 / Real.sqrt 2) ^ (j + 1) * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) := h1.symm
        _ ≤ _ := by exact mul_le_mul_of_nonneg_right h2 hwpos.le
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hstep : ehatP c₀ x0 (j + 1)
        = (1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j) * ehatP c₀ x0 j
          + (qP c₀ x0 j + 3 / (Khat x0 j : ℝ)) := by
      simp only [ehatP]; ring
    rw [hstep]
    have h1 : (1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j) * ehatP c₀ x0 j ≤
        (1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j) *
          ((∏ l ∈ Finset.range j, (1 / Real.sqrt 2 + 3 * zeta l + qP c₀ x0 l)) *
            (1 / 2 + ∑ i ∈ Finset.range j,
              (qP c₀ x0 i + 3 / (Khat x0 i : ℝ)) * (2 : ℝ) ^ (((i : ℝ) + 1) / 2))) :=
      mul_le_mul_of_nonneg_left ih (hrpos j).le
    have h2 : (qP c₀ x0 j + 3 / (Khat x0 j : ℝ)) ≤
        ((∏ l ∈ Finset.range (j + 1), (1 / Real.sqrt 2 + 3 * zeta l + qP c₀ x0 l)) *
          (2 : ℝ) ^ (((j : ℝ) + 1) / 2)) * (qP c₀ x0 j + 3 / (Khat x0 j : ℝ)) := by
      nlinarith [hcancel, hterm0]
    rw [Finset.prod_range_succ] at h2
    nlinarith [h1, h2]

/-! ### `params_e` -/

private lemma P4_rpow_split (a : ℝ) (j : ℕ) :
    (2 : ℝ) ^ (a - (j : ℝ) / 2) = (2 : ℝ) ^ a * (2 : ℝ) ^ (-((j : ℝ) / 2)) := by
  rw [← Real.rpow_add (by norm_num)]
  ring_nf

private lemma P4_rpow_neg_pos (j : ℕ) : (0 : ℝ) < (2 : ℝ) ^ (-((j : ℝ) / 2)) := by positivity

/-- `ê_j ≤ 2^{4-j/2}`. -/
private lemma P4_le_rpow (c₀ x0 : ℕ) (hx : 18 ≤ x0) (hc : c₀ + 5 ≤ 2 ^ x0) (j : ℕ) :
    ehatP c₀ x0 j ≤ (2 : ℝ) ^ (4 - (j : ℝ) / 2) := by
  have hunroll := P4_unroll c₀ x0 hx j
  have hprod : (∏ l ∈ Finset.range j, (1 / Real.sqrt 2 + 3 * zeta l + qP c₀ x0 l)) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 2 - (j : ℝ) / 2) := by
    have h := rP_prod_le c₀ x0 hx hc 0 j (Nat.zero_le j)
    rw [Finset.range_eq_Ico]
    simpa using h
  have hprod0 : 0 ≤ ∏ l ∈ Finset.range j, (1 / Real.sqrt 2 + 3 * zeta l + qP c₀ x0 l) := by
    refine Finset.prod_nonneg fun l _ => ?_
    have := (zeta_pos l).le
    have := qP_nonneg c₀ x0 l
    have := P4_inv_sqrt2_pos
    linarith
  have hsum := qP_wsum_le c₀ x0 j hx hc
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range j,
      (qP c₀ x0 i + 3 / (Khat x0 i : ℝ)) * (2 : ℝ) ^ (((i : ℝ) + 1) / 2) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have := qP_nonneg c₀ x0 i
    have := (P4_Khat_pos x0 i hx).le
    positivity
  -- combine
  have hb : (1 / 2 + ∑ i ∈ Finset.range j,
      (qP c₀ x0 i + 3 / (Khat x0 i : ℝ)) * (2 : ℝ) ^ (((i : ℝ) + 1) / 2)) ≤ 51 / 100 := by
    linarith
  have hstep : ehatP c₀ x0 j ≤ (2 : ℝ) ^ ((1 : ℝ) / 2 - (j : ℝ) / 2) * (51 / 100) := by
    refine hunroll.trans ?_
    refine mul_le_mul hprod hb (by linarith) ?_
    positivity
  refine hstep.trans ?_
  rw [P4_rpow_split (4 : ℝ) j, P4_rpow_split ((1 : ℝ) / 2) j]
  have h4 : (2 : ℝ) ^ (4 : ℝ) = 16 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hh : (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
  have hpos := P4_rpow_neg_pos j
  rw [h4, hh]
  nlinarith [P4_sqrt2_lt, hpos]

theorem params_e (c₀ x0 : ℕ) (hx : 18 ≤ x0) (hc : c₀ + 5 ≤ 2 ^ x0) (j : ℕ) :
    0 < ehatP c₀ x0 j ∧ ehatP c₀ x0 j ≤ 1 / 2 ∧ ehatP c₀ x0 j ≤ (2 : ℝ) ^ (4 - (j : ℝ) / 2) ∧
      ehatP c₀ x0 j ≤ 16 * Real.sqrt ((3 * (x0 : ℝ) + 6) / (kk x0 j : ℝ)) := by
  refine ⟨P4_pos c₀ x0 hx j, P4_le_half c₀ x0 hx hc j, P4_le_rpow c₀ x0 hx hc j, ?_⟩
  -- `2^{-j/2} ≤ √((3x₀+6)/k̂_j)` from `k̂_j ≤ (3x₀+6)2^j`
  have hkk_pos : 0 < kk x0 j := by
    have h1 : 0 < x0 * 2 ^ j := Nat.mul_pos (by omega) (by positivity)
    exact lt_of_lt_of_le h1 (kk_lower x0 j)
  have hkkR : (0 : ℝ) < (kk x0 j : ℝ) := by exact_mod_cast hkk_pos
  have hupper : ((kk x0 j : ℕ) : ℝ) ≤ (3 * (x0 : ℝ) + 6) * 2 ^ j := by
    have h := kk_upper x0 j
    have h' : ((kk x0 j : ℕ) : ℝ) ≤ (((3 * x0 + 6) * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have hge : ((1 : ℝ) / 2) ^ j ≤ (3 * (x0 : ℝ) + 6) / (kk x0 j : ℝ) := by
    rw [le_div_iff₀ hkkR, div_pow, one_pow, div_mul_eq_mul_div,
      div_le_iff₀ (show (0:ℝ) < 2 ^ j by positivity)]
    linarith [hupper]
  have hsqrt : (2 : ℝ) ^ (-((j : ℝ) / 2)) ≤ Real.sqrt ((3 * (x0 : ℝ) + 6) / (kk x0 j : ℝ)) := by
    have h1 : Real.sqrt (((1 : ℝ) / 2) ^ j) ≤ Real.sqrt ((3 * (x0 : ℝ) + 6) / (kk x0 j : ℝ)) :=
      Real.sqrt_le_sqrt hge
    have h2 : Real.sqrt (((1 : ℝ) / 2) ^ j) = (2 : ℝ) ^ (-((j : ℝ) / 2)) := by
      have hb : ((1 : ℝ) / 2) ^ j = (1 / Real.sqrt 2) ^ j * (1 / Real.sqrt 2) ^ j := by
        rw [← mul_pow]
        congr 1
        rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
        norm_num
      rw [hb, Real.sqrt_mul_self (by positivity)]
      rw [div_pow, one_pow, ← P4_rpow_half j, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), one_div]
    rw [← h2]
    exact h1
  have hmain := P4_le_rpow c₀ x0 hx hc j
  have hsplit : (2 : ℝ) ^ (4 - (j : ℝ) / 2) = 16 * (2 : ℝ) ^ (-((j : ℝ) / 2)) := by
    rw [P4_rpow_split (4 : ℝ) j]
    congr 1
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hsplit] at hmain
  nlinarith [hmain, hsqrt, P4_rpow_neg_pos j]

end RingCSP.LastA
