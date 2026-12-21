module

public import RingCSP.SpecLastA
public import RingCSP.Rcsp.SqrtParams

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp RingCSPSpecLastA

/-! ### Arithmetic helpers -/

/-- `t + 1 ≤ 2 ^ t`. -/
private lemma P2_succ_le_pow (t : ℕ) : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self

/-- The base numeric estimate: `10000 (x₀ + 1) ≤ 2^{x₀}` for `x₀ ≥ 18`. -/
private lemma P2_base (x0 : ℕ) (hx : 18 ≤ x0) : 10000 * (x0 + 1) ≤ 2 ^ x0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hx
  have ht : t + 1 ≤ 2 ^ t := P2_succ_le_pow t
  have h : (2 : ℕ) ^ (18 + t) = 262144 * 2 ^ t := by
    rw [pow_add]; norm_num
  rw [h]
  nlinarith [ht]

/-- `1000 (3x₀ + 6) ≤ 2^{x₀}` for `x₀ ≥ 18`. -/
private lemma P2_base' (x0 : ℕ) (hx : 18 ≤ x0) : 1000 * (3 * x0 + 6) ≤ 2 ^ x0 := by
  have := P2_base x0 hx
  omega

/-- `10000 (2x₀ + j + 1) ≤ 2^{x₀+j+2}` for `x₀ ≥ 18`. -/
private lemma P2_base_j (x0 j : ℕ) (hx : 18 ≤ x0) :
    10000 * (2 * x0 + j + 1) ≤ 2 ^ (x0 + j + 2) := by
  have hb := P2_base x0 hx
  have hj : j + 1 ≤ 2 ^ j := P2_succ_le_pow j
  have h : (2 : ℕ) ^ (x0 + j + 2) = 4 * (2 ^ x0 * 2 ^ j) := by
    rw [pow_add, pow_add]; ring
  rw [h]
  nlinarith [hb, hj, Nat.one_le_two_pow (n := j), Nat.one_le_two_pow (n := x0)]

/-! ### The closed form of `q_j` -/

private lemma P2_qP_eq (c₀ x0 j : ℕ) :
    qP c₀ x0 j = (c₀ : ℝ) * ((2 * x0 + j + 1 : ℕ) : ℝ) / 2 ^ (2 * x0 + j + 2) := by
  have hlam : ((lam0P x0 j : ℕ) : ℝ) = 2 ^ (2 * x0 + j) := by
    simp [lam0P]
  have hlog : Real.logb 2 (2 * ((lam0P x0 j : ℕ) : ℝ)) = ((2 * x0 + j + 1 : ℕ) : ℝ) := by
    rw [hlam, show (2 : ℝ) * 2 ^ (2 * x0 + j) = 2 ^ (2 * x0 + j + 1) by ring,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    push_cast
    ring
  rw [qP, hlog, hlam, show (4 : ℝ) * 2 ^ (2 * x0 + j) = 2 ^ (2 * x0 + j + 2) by ring]

theorem qP_nonneg (c₀ x0 j : ℕ) : 0 ≤ qP c₀ x0 j := by
  rw [P2_qP_eq]
  positivity

theorem qP_le (c₀ x0 j : ℕ) (hc : c₀ + 5 ≤ 2 ^ x0) :
    qP c₀ x0 j ≤ ((2 * x0 + j + 1 : ℕ) : ℝ) / 2 ^ (x0 + j + 2) := by
  have hc' : (c₀ : ℝ) ≤ 2 ^ x0 := by
    have : (c₀ : ℝ) ≤ ((2 ^ x0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_add_right_le hc
    simpa using this
  have hsplit : (2 : ℝ) ^ (2 * x0 + j + 2) = 2 ^ x0 * 2 ^ (x0 + j + 2) := by
    rw [← pow_add]; ring_nf
  rw [P2_qP_eq, hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
  have hA : (0 : ℝ) ≤ ((2 * x0 + j + 1 : ℕ) : ℝ) := by positivity
  have hP : (0 : ℝ) < 2 ^ (x0 + j + 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hc' (mul_nonneg hA hP.le)]

theorem qP_small (c₀ x0 j : ℕ) (hx : 18 ≤ x0) (hc : c₀ + 5 ≤ 2 ^ x0) :
    qP c₀ x0 j ≤ 1 / 10000 := by
  refine (qP_le c₀ x0 j hc).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have := P2_base_j x0 j hx
  have : (10000 * (2 * x0 + j + 1) : ℕ) ≤ ((2 ^ (x0 + j + 2) : ℕ)) := this
  have h' : ((10000 * (2 * x0 + j + 1) : ℕ) : ℝ) ≤ ((2 ^ (x0 + j + 2) : ℕ) : ℝ) := by
    exact_mod_cast this
  push_cast at h' ⊢
  linarith

/-! ### Two geometric sums -/

private lemma P2_sum_half (a j : ℕ) :
    ∑ i ∈ Finset.range j, ((a : ℝ) + i) / 2 ^ i = 2 * a + 2 - (2 * a + 2 * j + 2) / 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma P2_sum_half_le (a j : ℕ) :
    ∑ i ∈ Finset.range j, ((a : ℝ) + i) / 2 ^ i ≤ 2 * a + 2 := by
  rw [P2_sum_half]
  have : (0 : ℝ) ≤ (2 * a + 2 * j + 2) / 2 ^ j := by positivity
  linarith

private lemma P2_sum_34 (a j : ℕ) :
    ∑ i ∈ Finset.range j, ((a : ℝ) + i) * (3 / 4) ^ i =
      4 * a + 12 - (4 * a + 4 * j + 12) * (3 / 4) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma P2_sum_34_le (a j : ℕ) :
    ∑ i ∈ Finset.range j, ((a : ℝ) + i) * (3 / 4) ^ i ≤ 4 * a + 12 := by
  rw [P2_sum_34]
  have : (0 : ℝ) ≤ (4 * a + 4 * j + 12) * (3 / 4) ^ j := by positivity
  linarith

private lemma P2_geom_half (j : ℕ) : ∑ i ∈ Finset.range j, ((1 : ℝ) / 2) ^ i ≤ 2 := by
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [key]
  have : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  linarith

/-! ### The weight `2^{(i+1)/2}` -/

private lemma P2_rpow_le (i : ℕ) : (2 : ℝ) ^ (((i : ℝ) + 1) / 2) ≤ (3 / 2) ^ (i + 1) := by
  have h1 : (((i : ℝ) + 1) / 2) = (1 / 2 : ℝ) * ((i : ℝ) + 1) := by ring
  have h2 : (2 : ℝ) ^ (((i : ℝ) + 1) / 2) = ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ ((i : ℕ) + 1) := by
    rw [h1, Real.rpow_mul (by norm_num)]
    rw [show ((i : ℝ) + 1) = (((i + 1 : ℕ) : ℕ) : ℝ) by push_cast; ring]
    rw [Real.rpow_natCast]
  rw [h2]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [← Real.sqrt_eq_rpow]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- `2^{18(i+1)} ≤ K̂_i` for `x₀ ≥ 18`. -/
private lemma P2_Khat_ge (x0 i : ℕ) (hx : 18 ≤ x0) : (262144 : ℝ) ^ (i + 1) ≤ (Khat x0 i : ℝ) := by
  have hi : i + 1 ≤ 2 ^ i := P2_succ_le_pow i
  have h1 : 18 * (i + 1) ≤ x0 * 2 ^ i := by nlinarith [hi]
  have h2 : (2 : ℕ) ^ (18 * (i + 1)) ≤ Khat x0 i := by
    rw [Khat_eq]
    exact Nat.pow_le_pow_right (by norm_num) (h1.trans (kk_lower x0 i))
  have h3 : ((2 : ℕ) ^ (18 * (i + 1)) : ℝ) ≤ (Khat x0 i : ℝ) := by exact_mod_cast h2
  refine le_trans (le_of_eq ?_) h3
  rw [pow_mul]
  norm_num

private lemma P2_Khat_term (x0 i : ℕ) (hx : 18 ≤ x0) :
    3 / (Khat x0 i : ℝ) * (3 / 2) ^ (i + 1) ≤ 1 / 10000 * ((1 : ℝ) / 2) ^ i := by
  have hK := P2_Khat_ge x0 i hx
  have hpos : (0 : ℝ) < (262144 : ℝ) ^ (i + 1) := by positivity
  have hKpos : (0 : ℝ) < (Khat x0 i : ℝ) := lt_of_lt_of_le hpos hK
  have step : 3 / (Khat x0 i : ℝ) * (3 / 2) ^ (i + 1) ≤
      3 / (262144 : ℝ) ^ (i + 1) * (3 / 2) ^ (i + 1) := by
    gcongr
  refine step.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have e1 : 1 / 10000 * ((1 : ℝ) / 2) ^ i * (262144 : ℝ) ^ (i + 1)
      = 262144 / 10000 * (131072 : ℝ) ^ i := by
    have hp : ((1 : ℝ) / 2) ^ i * (262144 : ℝ) ^ i = (131072 : ℝ) ^ i := by
      rw [← mul_pow]; norm_num
    rw [pow_succ]
    linear_combination (262144 / 10000 : ℝ) * hp
  have hmono : ((3 : ℝ) / 2) ^ i ≤ (131072 : ℝ) ^ i := by
    refine pow_le_pow_left₀ (by norm_num) (by norm_num) i
  have hnn : (0 : ℝ) ≤ ((3 : ℝ) / 2) ^ i := by positivity
  rw [e1, pow_succ]
  nlinarith [hmono, hnn]

/-! ### The sums -/

theorem qP_sum_le (c₀ x0 j : ℕ) (hx : 18 ≤ x0) (hc : c₀ + 5 ≤ 2 ^ x0) :
    ∑ i ∈ Finset.range j, qP c₀ x0 i ≤ 1 / 10000 := by
  have hc' : (c₀ : ℝ) ≤ 2 ^ x0 := by
    have h : (c₀ : ℝ) ≤ ((2 ^ x0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_add_right_le hc
    simpa using h
  have hb : (10000 : ℝ) * ((x0 : ℝ) + 1) ≤ 2 ^ x0 := by
    have h := P2_base x0 hx
    have h' : ((10000 * (x0 + 1) : ℕ) : ℝ) ≤ ((2 ^ x0 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  set A : ℝ := (c₀ : ℝ) / 2 ^ (2 * x0 + 2) with hA
  have hApos : 0 ≤ A := by rw [hA]; positivity
  have hsum : ∑ i ∈ Finset.range j, qP c₀ x0 i
      = A * ∑ i ∈ Finset.range j, (((2 * x0 + 1 : ℕ) : ℝ) + i) / 2 ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [P2_qP_eq, hA, show (2 : ℝ) ^ (2 * x0 + i + 2) = 2 ^ (2 * x0 + 2) * 2 ^ i by
      rw [← pow_add]; ring_nf]
    push_cast
    field_simp
    ring
  rw [hsum]
  refine le_trans (mul_le_mul_of_nonneg_left (P2_sum_half_le (2 * x0 + 1) j) hApos) ?_
  rw [hA]
  have hsplit : (2 : ℝ) ^ (2 * x0 + 2) = 4 * (2 ^ x0 * 2 ^ x0) := by
    rw [show 2 * x0 + 2 = x0 + x0 + 2 by ring, pow_add, pow_add]; ring
  rw [hsplit, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  push_cast
  nlinarith [mul_le_mul hc' hb (by positivity) (by positivity),
    pow_pos (show (0:ℝ) < 2 by norm_num) x0, Nat.cast_nonneg (α := ℝ) x0, hc', hb]

theorem qP_wsum_le (c₀ x0 j : ℕ) (hx : 18 ≤ x0) (hc : c₀ + 5 ≤ 2 ^ x0) :
    ∑ i ∈ Finset.range j, (qP c₀ x0 i + 3 / (Khat x0 i : ℝ)) * (2 : ℝ) ^ (((i : ℝ) + 1) / 2) ≤
      1 / 100 := by
  have hc' : (c₀ : ℝ) ≤ 2 ^ x0 := by
    have h : (c₀ : ℝ) ≤ ((2 ^ x0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_add_right_le hc
    simpa using h
  have hb : (1000 : ℝ) * (3 * (x0 : ℝ) + 6) ≤ 2 ^ x0 := by
    have h := P2_base' x0 hx
    have h' : ((1000 * (3 * x0 + 6) : ℕ) : ℝ) ≤ ((2 ^ x0 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  set A : ℝ := (c₀ : ℝ) / 2 ^ (2 * x0 + 2) with hA
  have hApos : 0 ≤ A := by rw [hA]; positivity
  have key : ∀ i ∈ Finset.range j,
      (qP c₀ x0 i + 3 / (Khat x0 i : ℝ)) * (2 : ℝ) ^ (((i : ℝ) + 1) / 2) ≤
        (A * (3 / 2)) * ((((2 * x0 + 1 : ℕ) : ℝ) + i) * (3 / 4) ^ i) +
          1 / 10000 * ((1 : ℝ) / 2) ^ i := by
    intro i _
    have hq : 0 ≤ qP c₀ x0 i := qP_nonneg c₀ x0 i
    have hKpos : (0 : ℝ) < (Khat x0 i : ℝ) :=
      lt_of_lt_of_le (by positivity) (P2_Khat_ge x0 i hx)
    have hnn : 0 ≤ qP c₀ x0 i + 3 / (Khat x0 i : ℝ) := by positivity
    have hw : (2 : ℝ) ^ (((i : ℝ) + 1) / 2) ≤ (3 / 2) ^ (i + 1) := P2_rpow_le i
    refine le_trans (mul_le_mul_of_nonneg_left hw hnn) ?_
    rw [add_mul]
    gcongr ?_ + ?_
    · have hpow : ((3 : ℝ) / 2) ^ i / (2 : ℝ) ^ i = ((3 : ℝ) / 4) ^ i := by
        rw [← div_pow]; norm_num
      refine le_of_eq ?_
      rw [P2_qP_eq, hA, show (2 : ℝ) ^ (2 * x0 + i + 2) = 2 ^ (2 * x0 + 2) * 2 ^ i by
        rw [← pow_add]; ring_nf, ← hpow, pow_succ]
      have h2 : (2 : ℝ) ^ (2 * x0 + 2) ≠ 0 := by positivity
      have h3 : (2 : ℝ) ^ i ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · exact P2_Khat_term x0 i hx
  refine le_trans (Finset.sum_le_sum key) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : (A * (3 / 2)) * ∑ i ∈ Finset.range j, (((2 * x0 + 1 : ℕ) : ℝ) + i) * (3 / 4) ^ i
      ≤ (A * (3 / 2)) * (4 * ((2 * x0 + 1 : ℕ) : ℝ) + 12) :=
    mul_le_mul_of_nonneg_left (P2_sum_34_le (2 * x0 + 1) j) (by positivity)
  have h2 : (1 / 10000 : ℝ) * ∑ i ∈ Finset.range j, ((1 : ℝ) / 2) ^ i ≤ 1 / 10000 * 2 :=
    mul_le_mul_of_nonneg_left (P2_geom_half j) (by norm_num)
  have h3 : (A * (3 / 2)) * (4 * ((2 * x0 + 1 : ℕ) : ℝ) + 12) ≤ 1 / 1000 := by
    rw [hA]
    have hsplit : (2 : ℝ) ^ (2 * x0 + 2) = 4 * (2 ^ x0 * 2 ^ x0) := by
      rw [show 2 * x0 + 2 = x0 + x0 + 2 by ring, pow_add, pow_add]; ring
    rw [hsplit]
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hc' hb (by positivity) (by positivity),
      pow_pos (show (0:ℝ) < 2 by norm_num) x0, Nat.cast_nonneg (α := ℝ) x0, hc', hb]
  linarith

end RingCSP.LastA
