module

public import RingCSP.Rcsp.PartLogL

@[expose] public section

namespace RingCSP.Rcsp

/-- Pointwise form of `hr_upper`: `p(k) ≤ exp(π √(2/3) √k)`. -/
private lemma gf_tail_pc_le (k : ℕ) :
    (pcount k : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt k) := by
  have h := hr_upper k
  have hsq : Real.sqrt (2 * (k : ℝ) / 3) = Real.sqrt (2 / 3) * Real.sqrt k := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 2 / 3 by norm_num)]
    congr 1
    ring
  rw [hsq, ← mul_assoc] at h
  rcases Nat.eq_zero_or_pos (pcount k) with h0 | h0
  · rw [h0, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · have hpos : (0 : ℝ) < pcount k := by exact_mod_cast h0
    calc (pcount k : ℝ) = Real.exp (Real.log (pcount k)) := (Real.exp_log hpos).symm
      _ ≤ _ := Real.exp_le_exp.mpr h

/-- Small helper: `0 ≤ a → 0 ≤ b → a² ≤ b² → a ≤ b`. -/
private lemma gf_tail_le_of_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  nlinarith

/-- Small helper: `0 ≤ a → a < b → a² < b²`. -/
private lemma gf_tail_sq_lt (a b : ℝ) (ha : 0 ≤ a) (h : a < b) : a ^ 2 < b ^ 2 := by
  nlinarith

/-- The window estimate: if `100 s³ L < (r² − s²)²` and `0 ≤ r ≤ 2s`, then
`3L ≤ c (r − s)² / (2s)`. -/
private lemma gf_tail_win (s r L c : ℝ) (hs : 0 < s) (hr0 : 0 ≤ r) (hL : 0 ≤ L)
    (hc : 2.4 ≤ c) (hrle : r ≤ 2 * s) (hD : 100 * s ^ 3 * L < (r ^ 2 - s ^ 2) ^ 2) :
    3 * L ≤ c * (r - s) ^ 2 / (2 * s) := by
  have hsum : (r + s) ^ 2 ≤ 9 * s ^ 2 := by
    have h3 : r + s ≤ 3 * s := by linarith
    have := pow_le_pow_left₀ (by linarith) h3 2
    linarith [this]
  have hfac : (r ^ 2 - s ^ 2) ^ 2 = (r - s) ^ 2 * (r + s) ^ 2 := by ring
  have h9 : (r - s) ^ 2 * (r + s) ^ 2 ≤ (r - s) ^ 2 * (9 * s ^ 2) :=
    mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  have hq : 100 * s * L / 9 < (r - s) ^ 2 := by
    by_contra hcon
    push_neg at hcon
    have h10 := mul_le_mul_of_nonneg_right hcon (by positivity : (0 : ℝ) ≤ 9 * s ^ 2)
    linarith [hD, hfac, h9, h10]
  rw [le_div_iff₀ (by linarith)]
  linarith [mul_nonneg (sub_nonneg.2 hc) (sq_nonneg (r - s)), mul_nonneg hs.le hL, hq]

/-- `e² ≤ 7.4`. -/
private lemma gf_tail_e2 : Real.exp 2 ≤ 7.4 := by
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_lt_d9
  rw [h2]
  nlinarith [Real.exp_pos 1]

/-- `1 - q ≥ t/8` when `q (1 + t/4) ≤ 1` and `0 < t ≤ 4`. -/
private lemma gf_tail_q (t q : ℝ) (ht0 : 0 < t) (ht4 : t ≤ 4) (hq : q * (1 + t / 4) ≤ 1) :
    t / 8 ≤ 1 - q := by
  by_contra h
  push_neg at h
  nlinarith [mul_pos ht0 ht0, mul_nonneg ht0.le (by linarith : (0 : ℝ) ≤ 4 - t)]

/-- Numerical closing estimate (`s = √n ≥ 1000`, `c = π√(2/3) ∈ [2.4, 4]`). -/
private lemma gf_tail_num (s c E2 : ℝ) (hs : 1000 ≤ s) (hc1 : 2.4 ≤ c) (hE2pos : 0 < E2)
    (hE2 : E2 ≤ 7.4) :
    5 * s ^ 2 * (s ^ 6)⁻¹ + 768 / (c ^ 4 * s ^ 2) ≤ c / (2 * s) / (2 * E2) := by
  have hs0 : 0 < s := by linarith
  have hc0 : 0 < c := by linarith
  have hc4 : (2.4 : ℝ) ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ (by norm_num) hc1 4
  have h1 : 5 * s ^ 2 * (s ^ 6)⁻¹ ≤ 0.001 / s := by
    have e : 5 * s ^ 2 * (s ^ 6)⁻¹ = 5 / s ^ 4 := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) hs0]
    nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ s ^ 3)]
  have h2 : 768 / (c ^ 4 * s ^ 2) ≤ 0.025 / s := by
    rw [div_le_div_iff₀ (by positivity) hs0]
    nlinarith [mul_le_mul_of_nonneg_right (show (33 : ℝ) ≤ c ^ 4 by norm_num at hc4; linarith)
      (by positivity : (0:ℝ) ≤ s ^ 2 * s)]
  have h3 : 0.08 / s ≤ c / (2 * s) / (2 * E2) := by
    rw [div_div, div_le_div_iff₀ hs0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hE2 hs0.le]
  have h4 : 0.001 / s + 0.025 / s = 0.026 / s := by ring
  have h5 : 0.026 / s ≤ 0.08 / s := by
    apply div_le_div_of_nonneg_right _ hs0.le
    norm_num
  linarith

theorem gf_tail : ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∑' k : ℕ, (if ⌈(n : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * Real.log (n + 2))⌉₊ <
          ((k : ℤ) - n).natAbs then
        (pcount k : ℝ) *
          Real.exp (-(Real.pi * Real.sqrt (2 / 3) / (2 * Real.sqrt n) * k)) else 0) ≤
      Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt n / 2) *
        (Real.pi * Real.sqrt (2 / 3) / (2 * Real.sqrt n)) / (2 * Real.exp 2) := by
  refine ⟨100, by norm_num, 1000000, ?_⟩
  intro n hn
  have hn6 : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hsq23 : (0.8 : ℝ) ≤ Real.sqrt (2 / 3) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 / 3 by norm_num), Real.sqrt_nonneg (2 / 3 : ℝ)]
  have hy1 : Real.sqrt (2 / 3) ≤ 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 / 3 by norm_num), Real.sqrt_nonneg (2 / 3 : ℝ)]
  set c : ℝ := Real.pi * Real.sqrt (2 / 3) with hc_def
  have hc_lo : (2.4 : ℝ) ≤ c := by
    rw [hc_def]; nlinarith [Real.pi_gt_three]
  have hc_hi : c ≤ 4 := by
    rw [hc_def]; nlinarith [Real.pi_le_four, Real.pi_pos]
  have hc0 : 0 < c := by linarith
  set s : ℝ := Real.sqrt (n : ℝ) with hs_def
  have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1000 : (1000 : ℝ) ≤ s :=
    gf_tail_le_of_sq 1000 s (by norm_num) hs0 (by rw [hs2]; linarith)
  have hspos : 0 < s := by linarith
  have hsne : s ≠ 0 := hspos.ne'
  set t : ℝ := c / (2 * s) with ht_def
  set L : ℝ := Real.log ((n : ℝ) + 2) with hL_def
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hexpL : Real.exp L = (n : ℝ) + 2 := Real.exp_log (by linarith)
  have ht0 : 0 < t := div_pos hc0 (by linarith)
  have htS : t * s = c / 2 := by rw [ht_def]; field_simp
  have ht_le : t ≤ 1 := by
    by_contra h
    push_neg at h
    have := mul_le_mul_of_nonneg_right h.le hspos.le
    linarith
  have ht4 : t ≤ 4 := by linarith
  have htn : t * (n : ℝ) = c * s / 2 := by
    rw [← hs2]; linear_combination s * htS
  -- the window
  have hn32 : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = (n : ℝ) * s := by
    have h1 : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      norm_num
    have h2 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * s := by
      rw [hs_def, Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add hn0, Real.rpow_one]
    rw [h1, h2]
  have hXsq : ((n : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (100 * L)) ^ 2 = (n : ℝ) * s * (100 * L) := by
    rw [mul_pow, hn32, Real.sq_sqrt (by linarith)]
  have hX0 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (100 * L) := by positivity
  set X : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (100 * L) with hX_def
  -- the bound `b`
  obtain ⟨b, hb_def⟩ : ∃ b : ℕ → ℝ, b = fun k : ℕ =>
      if k < 4 * n + 1 then Real.exp (-(3 * L)) else Real.exp (-(t * (k : ℝ) / 4)) :=
    ⟨_, rfl⟩
  have hbval : ∀ k : ℕ, b k = if k < 4 * n + 1 then Real.exp (-(3 * L))
      else Real.exp (-(t * (k : ℝ) / 4)) := by
    intro k; rw [hb_def]
  have hb0 : ∀ k : ℕ, 0 ≤ b k := by
    intro k
    rw [hbval]
    split_ifs <;> exact (Real.exp_pos _).le
  -- pointwise bound
  have hpoint : ∀ k : ℕ,
      (if ⌈X⌉₊ < ((k : ℤ) - n).natAbs then (pcount k : ℝ) * Real.exp (-(t * k)) else 0)
        ≤ Real.exp (c * s / 2) * b k := by
    intro k
    by_cases hI : ⌈X⌉₊ < ((k : ℤ) - n).natAbs
    · rw [if_pos hI]
      have hXlt : X < (((k : ℤ) - n).natAbs : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil X) (Nat.cast_lt.mpr hI)
      have habs : (((k : ℤ) - n).natAbs : ℝ) = |(k : ℝ) - n| := by
        rw [Nat.cast_natAbs]
        push_cast
        rfl
      have hD : (n : ℝ) * s * (100 * L) < ((k : ℝ) - n) ^ 2 := by
        have h1 : X ^ 2 < (((k : ℤ) - n).natAbs : ℝ) ^ 2 :=
          gf_tail_sq_lt X _ hX0 hXlt
        rw [hXsq, habs, sq_abs] at h1
        exact h1
      have hpc : (pcount k : ℝ) ≤ Real.exp (c * Real.sqrt k) := by
        rw [hc_def]; exact gf_tail_pc_le k
      have hid : c * s / 2 - c * (Real.sqrt k - s) ^ 2 / (2 * s)
          = c * Real.sqrt k - c * (Real.sqrt k) ^ 2 / (2 * s) := by
        field_simp
        ring
      have htk : t * (k : ℝ) = c * (Real.sqrt k) ^ 2 / (2 * s) := by
        rw [Real.sq_sqrt (Nat.cast_nonneg k), ht_def]
        ring
      have hr2 : (Real.sqrt k) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
      have hr0 : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
      by_cases hk : k < 4 * n + 1
      · -- window `k ≤ 4n`
        rw [hbval, if_pos hk]
        have hk' : (k : ℝ) ≤ 4 * n := by
          have : k ≤ 4 * n := by omega
          exact_mod_cast this
        have hrle : Real.sqrt k ≤ 2 * s :=
          gf_tail_le_of_sq _ _ hr0 (by linarith) (by rw [hr2, mul_pow, hs2]; linarith)
        have hexp1 : 3 * L ≤ c * (Real.sqrt k - s) ^ 2 / (2 * s) := by
          apply gf_tail_win s (Real.sqrt k) L c hspos hr0 hL0 hc_lo hrle
          rw [hr2, hs2]
          have e1 : (n : ℝ) * s * (100 * L) = 100 * s ^ 3 * L := by
            rw [← hs2]; ring
          linarith [hD, e1]
        calc (pcount k : ℝ) * Real.exp (-(t * k))
            ≤ Real.exp (c * Real.sqrt k) * Real.exp (-(t * k)) :=
              mul_le_mul_of_nonneg_right hpc (Real.exp_pos _).le
          _ = Real.exp (c * Real.sqrt k + -(t * k)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (c * s / 2 + -(3 * L)) := Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (c * s / 2) * Real.exp (-(3 * L)) := Real.exp_add _ _
      · -- window `k > 4n`
        rw [hbval, if_neg hk]
        have hk' : 4 * (n : ℝ) ≤ k := by
          have : 4 * n ≤ k := by omega
          exact_mod_cast this
        have hr2s : 2 * s ≤ Real.sqrt k :=
          gf_tail_le_of_sq _ _ (by linarith) hr0 (by rw [hr2, mul_pow, hs2]; linarith)
        have hrs : Real.sqrt k / 2 ≤ Real.sqrt k - s := by linarith
        have hsq4 : (k : ℝ) / 4 ≤ (Real.sqrt k - s) ^ 2 := by
          have hm := mul_le_mul hrs hrs (by linarith) (by linarith)
          linarith [hm, hr2]
        have hexp2 : t * (k : ℝ) / 4 ≤ c * (Real.sqrt k - s) ^ 2 / (2 * s) := by
          have e : t * (k : ℝ) / 4 = c * ((k : ℝ) / 4) / (2 * s) := by
            rw [ht_def]; ring
          rw [e]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq4 hc0.le)
            (by linarith)
        calc (pcount k : ℝ) * Real.exp (-(t * k))
            ≤ Real.exp (c * Real.sqrt k) * Real.exp (-(t * k)) :=
              mul_le_mul_of_nonneg_right hpc (Real.exp_pos _).le
          _ = Real.exp (c * Real.sqrt k + -(t * k)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (c * s / 2 + -(t * k / 4)) := Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (c * s / 2) * Real.exp (-(t * k / 4)) := Real.exp_add _ _
    · rw [if_neg hI]
      exact mul_nonneg (Real.exp_pos _).le (hb0 k)
  -- summability and the sum of the majorant
  have hq_lt1 : Real.exp (-(t / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfun : (fun i : ℕ => b (i + (4 * n + 1))) = fun i : ℕ =>
      Real.exp (-(t / 4)) ^ i * Real.exp (-(t * ((4 * n + 1 : ℕ) : ℝ) / 4)) := by
    funext i
    rw [hbval, if_neg (show ¬ (i + (4 * n + 1) < 4 * n + 1) by omega), ← Real.exp_nat_mul,
      ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hgeo_summ : Summable (fun i : ℕ => b (i + (4 * n + 1))) := by
    rw [hfun]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt1).mul_right _
  have hbsum : Summable b := (summable_nat_add_iff (f := b) (4 * n + 1)).mp hgeo_summ
  have hfin : ∑ i ∈ Finset.range (4 * n + 1), b i
      = ∑ i ∈ Finset.range (4 * n + 1), Real.exp (-(3 * L)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hbval, if_pos (Finset.mem_range.mp hi)]
  have hsplit := hbsum.sum_add_tsum_nat_add (4 * n + 1)
  rw [hfin, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsplit
  have hgeo_tsum : ∑' i : ℕ, b (i + (4 * n + 1)) =
      Real.exp (-(t * ((4 * n + 1 : ℕ) : ℝ) / 4)) * (1 - Real.exp (-(t / 4)))⁻¹ := by
    rw [hfun, tsum_mul_right, tsum_geometric_of_lt_one (Real.exp_pos _).le hq_lt1]
    ring
  have hbtsum : ∑' i, b i = ((4 * n + 1 : ℕ) : ℝ) * Real.exp (-(3 * L))
      + Real.exp (-(t * ((4 * n + 1 : ℕ) : ℝ) / 4)) * (1 - Real.exp (-(t / 4)))⁻¹ := by
    linarith [hsplit, hgeo_tsum]
  -- estimates of the three pieces
  have hδ_le : Real.exp (-(3 * L)) ≤ (s ^ 6)⁻¹ := by
    rw [Real.exp_neg]
    apply inv_anti₀ (pow_pos hspos 6)
    have h3L : Real.exp (3 * L) = ((n : ℝ) + 2) ^ 3 := by
      rw [show 3 * L = L + L + L by ring, Real.exp_add, Real.exp_add, hexpL]
      ring
    have e6 : s ^ 6 = (n : ℝ) ^ 3 := by rw [← hs2]; ring
    rw [h3L, e6]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hN5 : ((4 * n + 1 : ℕ) : ℝ) ≤ 5 * s ^ 2 := by
    rw [hs2]; push_cast; linarith
  have hNδ : ((4 * n + 1 : ℕ) : ℝ) * Real.exp (-(3 * L)) ≤ 5 * s ^ 2 * (s ^ 6)⁻¹ :=
    mul_le_mul hN5 hδ_le (Real.exp_pos _).le (by positivity)
  have hE_le : Real.exp (-(t * ((4 * n + 1 : ℕ) : ℝ) / 4)) ≤ Real.exp (-(c * s / 2)) :=
    Real.exp_le_exp.mpr (by push_cast; linarith [htn, ht0])
  have hq1 : Real.exp (-(t / 4)) * (1 + t / 4) ≤ 1 := by
    have hmul : Real.exp (-(t / 4)) * Real.exp (t / 4) = 1 := by
      rw [← Real.exp_add]; simp
    have hge : 1 + t / 4 ≤ Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
    have := mul_le_mul_of_nonneg_left hge (Real.exp_pos (-(t / 4))).le
    linarith
  have h1q : t / 8 ≤ 1 - Real.exp (-(t / 4)) := gf_tail_q t _ ht0 ht4 hq1
  have hpos1q : 0 < 1 - Real.exp (-(t / 4)) := by linarith
  have hinv : (1 - Real.exp (-(t / 4)))⁻¹ ≤ 8 / t := by
    have := inv_anti₀ (by linarith : (0 : ℝ) < t / 8) h1q
    rw [inv_div] at this
    exact this
  have hexp_le : Real.exp (-(c * s / 2)) ≤ 48 / (c ^ 3 * s ^ 3) := by
    have hx3 : (c * s / 2) ^ 3 / 6 ≤ Real.exp (c * s / 2) := by
      have := Real.pow_div_factorial_le_exp (x := c * s / 2)
        (by have := mul_pos hc0 hspos; linarith) 3
      have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [h6] at this
      exact this
    have hp : 0 < c ^ 3 * s ^ 3 / 48 :=
      div_pos (mul_pos (pow_pos hc0 3) (pow_pos hspos 3)) (by norm_num)
    have hle : c ^ 3 * s ^ 3 / 48 ≤ Real.exp (c * s / 2) := by
      linarith [hx3]
    rw [Real.exp_neg]
    calc (Real.exp (c * s / 2))⁻¹ ≤ (c ^ 3 * s ^ 3 / 48)⁻¹ := inv_anti₀ hp hle
      _ = 48 / (c ^ 3 * s ^ 3) := by rw [inv_div]
  have hcne : c ≠ 0 := hc0.ne'
  have hC : 48 / (c ^ 3 * s ^ 3) * (8 / t) = 768 / (c ^ 4 * s ^ 2) := by
    rw [ht_def]
    field_simp
    ring
  have hEpart : Real.exp (-(t * ((4 * n + 1 : ℕ) : ℝ) / 4)) * (1 - Real.exp (-(t / 4)))⁻¹
      ≤ 768 / (c ^ 4 * s ^ 2) := by
    calc Real.exp (-(t * ((4 * n + 1 : ℕ) : ℝ) / 4)) * (1 - Real.exp (-(t / 4)))⁻¹
        ≤ Real.exp (-(c * s / 2)) * (8 / t) :=
          mul_le_mul hE_le hinv (inv_nonneg.mpr hpos1q.le) (Real.exp_pos _).le
      _ ≤ 48 / (c ^ 3 * s ^ 3) * (8 / t) :=
          mul_le_mul_of_nonneg_right hexp_le (div_nonneg (by norm_num) ht0.le)
      _ = 768 / (c ^ 4 * s ^ 2) := hC
  -- the numeric bound for `∑ b`
  have hE2 : Real.exp 2 ≤ 7.4 := gf_tail_e2
  have hE2pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hnum : ∑' i, b i ≤ t / (2 * Real.exp 2) := by
    have hsum := gf_tail_num s c (Real.exp 2) hs1000 hc_lo hE2pos hE2
    rw [← ht_def] at hsum
    rw [hbtsum]
    linarith [hNδ, hEpart, hsum]
  -- summability of the summand and the comparison
  have hsumm_B : Summable (fun k : ℕ => Real.exp (c * s / 2) * b k) := hbsum.mul_left _
  have hsumm_F : Summable (fun k : ℕ =>
      if ⌈X⌉₊ < ((k : ℤ) - n).natAbs then (pcount k : ℝ) * Real.exp (-(t * k)) else 0) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) hpoint hsumm_B
    by_cases h : ⌈X⌉₊ < ((k : ℤ) - n).natAbs
    · rw [if_pos h]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    · rw [if_neg h]
  refine le_trans (Summable.tsum_le_tsum hpoint hsumm_F hsumm_B) ?_
  rw [tsum_mul_left]
  calc Real.exp (c * s / 2) * ∑' i, b i ≤ Real.exp (c * s / 2) * (t / (2 * Real.exp 2)) :=
        mul_le_mul_of_nonneg_left hnum (Real.exp_pos _).le
    _ = Real.exp (c * s / 2) * t / (2 * Real.exp 2) := by ring

end RingCSP.Rcsp
