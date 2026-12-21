module

public import RingCSP.Rcsp.PartTail

@[expose] public section

namespace RingCSP.Rcsp

private lemma PartHRL_q (N : ℕ) (hN : 1 ≤ N) :
    ∃ q : ℝ, 1 ≤ q ∧ (N : ℝ) ^ ((1 : ℝ) / 4) = q ∧ q ^ 4 = (N : ℝ) ∧
      (N : ℝ) ^ ((3 : ℝ) / 4) = q ^ 3 ∧ Real.sqrt (N : ℝ) = q ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (N : ℝ) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_rpow hN1 (by norm_num)
  have hq4 : q ^ 4 = (N : ℝ) := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  have h3 : (N : ℝ) ^ ((3 : ℝ) / 4) = q ^ 3 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  have hsq : Real.sqrt (N : ℝ) = q ^ 2 := by
    rw [show (N : ℝ) = (q ^ 2) ^ 2 by rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, hq4]]
    exact Real.sqrt_sq (by positivity)
  exact ⟨q, hq1, hq.symm, hq4, h3, hsq⟩

private lemma PartHRL_W_le (A : ℝ) (hA : 0 ≤ A) (N : ℕ) (hN : 1 ≤ N) :
    (⌈(N : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * Real.log ((N : ℝ) + 2))⌉₊ : ℝ) ≤
      Real.sqrt A * Real.sqrt (N : ℝ) *
        ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((N : ℝ) + 2))) + 1 := by
  obtain ⟨q, _, hq1, _, h3, hsq⟩ := PartHRL_q N hN
  have hx : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * Real.log ((N : ℝ) + 2)) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.sqrt_nonneg _)
  have h := Nat.ceil_lt_add_one hx
  have heq : (N : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * Real.log ((N : ℝ) + 2)) =
      Real.sqrt A * Real.sqrt (N : ℝ) *
        ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((N : ℝ) + 2))) := by
    rw [Real.sqrt_mul hA, h3, hq1, hsq]; ring
  linarith [heq]

private lemma PartHRL_W_mono (A : ℝ) (hA : 0 ≤ A) {m N : ℕ} (hmN : m ≤ N) :
    ⌈(m : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * Real.log ((m : ℝ) + 2))⌉₊ ≤
      ⌈(N : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * Real.log ((N : ℝ) + 2))⌉₊ := by
  apply Nat.ceil_mono
  have hm : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact mul_le_mul (Real.rpow_le_rpow hm0 hm (by norm_num))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by linarith)) hA))
    (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

private lemma PartHRL_R_mono {m N : ℕ} (hmN : m ≤ N) :
    (m : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((m : ℝ) + 2)) ≤
      (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((N : ℝ) + 2)) := by
  have hm : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact mul_le_mul (Real.rpow_le_rpow hm0 hm (by norm_num))
    (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith)))
    (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

private lemma PartHRL_R_one (N : ℕ) (hN : 1 ≤ N) :
    1 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((N : ℝ) + 2)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
  have hL : (1 : ℝ) ≤ Real.log ((N : ℝ) + 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hs : (1 : ℝ) ≤ Real.sqrt (Real.log ((N : ℝ) + 2)) := by
    have := Real.sqrt_le_sqrt hL
    rwa [Real.sqrt_one] at this
  nlinarith

private lemma PartHRL_main (A : ℝ) (hA : 0 < A) :
    ∃ D₁ : ℝ, 0 ≤ D₁ ∧ ∀ n : ℕ, 2 ≤ n →
      (∑' k : ℕ, (if ⌈(n : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * Real.log (n + 2))⌉₊ <
          ((k : ℤ) - n).natAbs then
        (pcount k : ℝ) *
          Real.exp (-(Real.pi * Real.sqrt (2 / 3) / (2 * Real.sqrt n) * k)) else 0)) ≤
        Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt n / 2) *
          (Real.pi * Real.sqrt (2 / 3) / (2 * Real.sqrt n)) / (2 * Real.exp 2) →
      Real.pi * Real.sqrt (2 / 3) * Real.sqrt n -
          D₁ * ((n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (n + 2))) ≤
        Real.log (pcount (n + ⌈(n : ℝ) ^ ((3 : ℝ) / 4) *
          Real.sqrt (A * Real.log (n + 2))⌉₊) : ℝ) := by
  have hpi := Real.pi_pos
  have hpi3 : Real.pi < 3.15 := Real.pi_lt_d2
  have hc0 : 0 < Real.pi * Real.sqrt (2 / 3) := mul_pos hpi (Real.sqrt_pos.2 (by norm_num))
  have hcsq : (Real.pi * Real.sqrt (2 / 3)) ^ 2 = Real.pi ^ 2 * (2 / 3) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hsA : 0 ≤ Real.sqrt A := Real.sqrt_nonneg A
  refine ⟨Real.pi * Real.sqrt (2 / 3) * Real.sqrt A / 2 + Real.pi * Real.sqrt (2 / 3) / 2
      + |Real.log (Real.pi * Real.sqrt (2 / 3) / 2)| + 2 + (Real.log 2 + 2)
      + |Real.log (2 * Real.sqrt A + 3)| + 3, ?_, ?_⟩
  · have h1 := abs_nonneg (Real.log (Real.pi * Real.sqrt (2 / 3) / 2))
    have h2 := abs_nonneg (Real.log (2 * Real.sqrt A + 3))
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ Real.pi * Real.sqrt (2 / 3) * Real.sqrt A := by positivity
    have h5 : 0 ≤ Real.pi * Real.sqrt (2 / 3) := hc0.le
    linarith
  intro n hn2 htail
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  obtain ⟨q, hq1, hqdef, hq4, -, hsq⟩ := PartHRL_q n (by omega)
  rw [hqdef]
  have hsn1 : 1 ≤ Real.sqrt (n : ℝ) := by
    have := Real.sqrt_le_sqrt hn1R
    rwa [Real.sqrt_one] at this
  have hs2 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hL1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogn : Real.log (n : ℝ) ≤ 4 * q := by
    have h1 : Real.log (n : ℝ) = 4 * Real.log q := by
      rw [← hq4, Real.log_pow]; norm_num
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q by linarith)
    linarith
  have hsL : 1 ≤ Real.sqrt (Real.log ((n : ℝ) + 2)) := by
    have := Real.sqrt_le_sqrt hL1
    rwa [Real.sqrt_one] at this
  have hqR : q ≤ q * Real.sqrt (Real.log ((n : ℝ) + 2)) :=
    le_mul_of_one_le_right (by linarith) hsL
  have hR1 : 1 ≤ q * Real.sqrt (Real.log ((n : ℝ) + 2)) := by nlinarith
  have hWle := PartHRL_W_le A hA.le n (by omega)
  rw [hqdef] at hWle
  have hsR : 1 ≤ Real.sqrt (n : ℝ) * (q * Real.sqrt (Real.log ((n : ℝ) + 2))) := by nlinarith
  have hpi2 : Real.pi ^ 2 < 9.93 := by nlinarith
  have hc2 : Real.pi * Real.sqrt (2 / 3) ≤ 2 * Real.sqrt (n : ℝ) := by
    by_contra h
    rw [not_le] at h
    have h4 := mul_lt_mul'' h h (by positivity) (by positivity)
    nlinarith
  -- abbreviations
  set c := Real.pi * Real.sqrt (2 / 3) with hc_def
  set s := Real.sqrt (n : ℝ) with hs_def
  set L := Real.log ((n : ℝ) + 2) with hL_def
  set R := q * Real.sqrt L with hR_def
  set W := ⌈(n : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * L)⌉₊ with hW_def
  set t := c / (2 * s) with ht_def
  have hs0 : s ≠ 0 := by intro h; linarith
  have hspos : 0 < s := by linarith
  have hc0' : c ≠ 0 := hc0.ne'
  have hRpos : 0 < R := by linarith
  have ht0 : 0 < t := div_pos hc0 (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).2 hc2
  have hsum := gf_summable t ht0
  have hlow := gf_lower t ht0 ht1
  have hFpos : 0 < ∑' k : ℕ, (pcount k : ℝ) * Real.exp (-(t * k)) :=
    Summable.tsum_pos hsum (fun k => by positivity) 0
      (mul_pos (by exact_mod_cast (show 0 < pcount 0 by have := one_le_pcount 0; omega))
        (Real.exp_pos _))
  have hπ2 : Real.pi ^ 2 = 3 / 2 * c ^ 2 := by rw [hcsq]; ring
  have hXt : Real.pi ^ 2 / (6 * t) = c * s / 2 := by
    rw [hπ2, ht_def]; field_simp; ring
  have hlog_inv : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
  have hlowF : c * s / 2 + Real.log t - 2 ≤
      Real.log (∑' k : ℕ, (pcount k : ℝ) * Real.exp (-(t * k))) := by
    rw [hXt, hlog_inv] at hlow; linarith
  have hFlow : Real.exp (c * s / 2) * t / Real.exp 2 ≤
      ∑' k : ℕ, (pcount k : ℝ) * Real.exp (-(t * k)) := by
    have h1 := (Real.le_log_iff_exp_le hFpos).1 hlowF
    rwa [Real.exp_sub, Real.exp_add, Real.exp_log ht0] at h1
  -- splitting the series into the far part and the near part
  have hg_sum : Summable (fun k : ℕ => if W < ((k : ℤ) - n).natAbs then
      (pcount k : ℝ) * Real.exp (-(t * k)) else 0) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hsum
    · split_ifs <;> positivity
    · split_ifs
      · exact le_rfl
      · positivity
  have hh_sum : Summable (fun k : ℕ => if W < ((k : ℤ) - n).natAbs then (0 : ℝ) else
      (pcount k : ℝ) * Real.exp (-(t * k))) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hsum
    · split_ifs <;> positivity
    · split_ifs
      · positivity
      · exact le_rfl
  have hpt : ∀ k : ℕ, (pcount k : ℝ) * Real.exp (-(t * k)) =
      (if W < ((k : ℤ) - n).natAbs then (pcount k : ℝ) * Real.exp (-(t * k)) else 0) +
      (if W < ((k : ℤ) - n).natAbs then (0 : ℝ) else (pcount k : ℝ) * Real.exp (-(t * k))) := by
    intro k
    split_ifs <;> simp
  have hsplit : ∑' k : ℕ, (pcount k : ℝ) * Real.exp (-(t * k)) =
      (∑' k : ℕ, (if W < ((k : ℤ) - n).natAbs then (pcount k : ℝ) * Real.exp (-(t * k)) else 0)) +
      ∑' k : ℕ, (if W < ((k : ℤ) - n).natAbs then (0 : ℝ) else
        (pcount k : ℝ) * Real.exp (-(t * k))) := by
    rw [← Summable.tsum_add hg_sum hh_sum]
    exact tsum_congr hpt
  have hid : Real.exp (c * s / 2) * t / Real.exp 2 =
      2 * (Real.exp (c * s / 2) * t / (2 * Real.exp 2)) := by ring
  have hHlow : Real.exp (c * s / 2) * t / (2 * Real.exp 2) ≤
      ∑' k : ℕ, (if W < ((k : ℤ) - n).natAbs then (0 : ℝ) else
        (pcount k : ℝ) * Real.exp (-(t * k))) := by
    linarith [hsplit, hFlow, htail, hid]
  -- upper bound on the near part
  have hHup : (∑' k : ℕ, (if W < ((k : ℤ) - n).natAbs then (0 : ℝ) else
      (pcount k : ℝ) * Real.exp (-(t * k)))) ≤
      (2 * (W : ℝ) + 1) * ((pcount (n + W) : ℝ) * Real.exp (-(t * ((n : ℝ) - W)))) := by
    have hzero : ∀ k ∉ Finset.Icc (n - W) (n + W),
        (if W < ((k : ℤ) - n).natAbs then (0 : ℝ) else
          (pcount k : ℝ) * Real.exp (-(t * k))) = 0 := by
      intro k hk
      have h1 : W < ((k : ℤ) - n).natAbs := by
        rw [Finset.mem_Icc] at hk; omega
      rw [if_pos h1]
    rw [tsum_eq_sum hzero]
    have hB : (0 : ℝ) ≤ (pcount (n + W) : ℝ) * Real.exp (-(t * ((n : ℝ) - W))) := by positivity
    have hcard : (Finset.Icc (n - W) (n + W)).card ≤ 2 * W + 1 := by
      rw [Nat.card_Icc]; omega
    have hcardR : ((Finset.Icc (n - W) (n + W)).card : ℝ) ≤ 2 * (W : ℝ) + 1 := by
      have h := (Nat.cast_le (α := ℝ)).2 hcard
      push_cast at h; linarith
    calc _ ≤ ∑ k ∈ Finset.Icc (n - W) (n + W),
          ((pcount (n + W) : ℝ) * Real.exp (-(t * ((n : ℝ) - W)))) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hnot : ¬ (W < ((k : ℤ) - n).natAbs) := by omega
          rw [if_neg hnot]
          have hk1 : (n : ℝ) - W ≤ (k : ℝ) := by
            have h' : (n : ℤ) - (W : ℤ) ≤ (k : ℤ) := by omega
            exact_mod_cast h'
          have hk2 : k ≤ n + W := hk.2
          have hp : (pcount k : ℝ) ≤ (pcount (n + W) : ℝ) := by
            exact_mod_cast pcount_monotone hk2
          refine mul_le_mul hp ?_ (Real.exp_pos _).le (by positivity)
          apply Real.exp_le_exp.2
          have := mul_le_mul_of_nonneg_left hk1 ht0.le
          linarith
      _ = ((Finset.Icc (n - W) (n + W)).card : ℝ) *
          ((pcount (n + W) : ℝ) * Real.exp (-(t * ((n : ℝ) - W)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (W : ℝ) + 1) * ((pcount (n + W) : ℝ) * Real.exp (-(t * ((n : ℝ) - W)))) :=
          mul_le_mul_of_nonneg_right hcardR hB
  -- logarithms
  have hYpos : 0 < Real.exp (c * s / 2) * t / (2 * Real.exp 2) :=
    div_pos (mul_pos (Real.exp_pos _) ht0) (by positivity)
  have hPpos : (0 : ℝ) < (pcount (n + W) : ℝ) := by
    have : (1 : ℝ) ≤ (pcount (n + W) : ℝ) := by exact_mod_cast one_le_pcount (n + W)
    linarith
  have hlogmain := Real.log_le_log hYpos (le_trans hHlow hHup)
  have hLogY : Real.log (Real.exp (c * s / 2) * t / (2 * Real.exp 2)) =
      c * s / 2 + Real.log t - (Real.log 2 + 2) := by
    rw [Real.log_div (mul_pos (Real.exp_pos _) ht0).ne' (mul_pos two_pos (Real.exp_pos 2)).ne',
      Real.log_mul (Real.exp_pos _).ne' ht0.ne', Real.log_mul two_ne_zero (Real.exp_pos 2).ne',
      Real.log_exp, Real.log_exp]
  have hLogX : Real.log ((2 * (W : ℝ) + 1) * ((pcount (n + W) : ℝ) *
      Real.exp (-(t * ((n : ℝ) - W))))) =
      Real.log (2 * (W : ℝ) + 1) + (Real.log (pcount (n + W) : ℝ) - t * ((n : ℝ) - W)) := by
    rw [Real.log_mul (by positivity) (mul_pos hPpos (Real.exp_pos _)).ne',
      Real.log_mul hPpos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hLogY, hLogX] at hlogmain
  have htn : t * (n : ℝ) = c * s / 2 := by
    rw [ht_def, ← hs2]; field_simp
  have htW : t * W ≤ (c * Real.sqrt A / 2 + c / 2) * R := by
    have h1 := mul_le_mul_of_nonneg_left hWle ht0.le
    have h2 : t * (Real.sqrt A * s * R + 1) = c * Real.sqrt A / 2 * R + t := by
      rw [ht_def]; field_simp
    have h3 : t ≤ c / 2 := by
      rw [ht_def, div_le_div_iff₀ (by linarith) (by norm_num)]
      exact mul_le_mul_of_nonneg_left (by linarith) hc0.le
    have h4 : c / 2 ≤ c / 2 * R := le_mul_of_one_le_right (by linarith) hR1
    linarith
  have htdiv : t = (c / 2) / s := by rw [ht_def, div_div]
  have hlogs : Real.log s = Real.log (n : ℝ) / 2 := Real.log_sqrt (Nat.cast_nonneg n)
  have hlogs2 : Real.log s ≤ 2 * R := by
    rw [hlogs]; linarith
  have hlogt : -(|Real.log (c / 2)| * R) - 2 * R ≤ Real.log t := by
    have h1 : Real.log t = Real.log (c / 2) - Real.log s := by
      rw [htdiv, Real.log_div (div_pos hc0 two_pos).ne' hs0]
    have h4 : |Real.log (c / 2)| * 1 ≤ |Real.log (c / 2)| * R :=
      mul_le_mul_of_nonneg_left hR1 (abs_nonneg _)
    have h5 := neg_abs_le (Real.log (c / 2))
    linarith
  have hKpos : 0 < 2 * Real.sqrt A + 3 := by positivity
  have hsR' : 1 ≤ s * R := hsR
  have hlog2W : Real.log (2 * (W : ℝ) + 1) ≤ Real.log (2 * Real.sqrt A + 3) + 3 * R := by
    have h1 : 2 * (W : ℝ) + 1 ≤ (2 * Real.sqrt A + 3) * (s * R) := by linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hKpos.ne' (mul_pos hspos hRpos).ne',
      Real.log_mul hspos.ne' hRpos.ne'] at h2
    have h3 : Real.log R ≤ R - 1 := Real.log_le_sub_one_of_pos hRpos
    linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h6 : Real.log 2 + 2 ≤ (Real.log 2 + 2) * R := le_mul_of_one_le_right (by linarith) hR1
  have h7 : |Real.log (2 * Real.sqrt A + 3)| ≤ |Real.log (2 * Real.sqrt A + 3)| * R :=
    le_mul_of_one_le_right (abs_nonneg _) hR1
  have h8 := le_abs_self (Real.log (2 * Real.sqrt A + 3))
  linarith [hlogmain, htn, htW, hlogt, hlog2W, h6, h7, h8]

theorem hr_lower : ∃ DL : ℝ, 0 ≤ DL ∧ ∀ n : ℕ, 1 ≤ n →
    Real.pi * Real.sqrt (2 * n / 3) - DL * (n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (n + 2)) -
      DL ≤ Real.log (pcount n) := by
  obtain ⟨A, hA, n₀, hn₀⟩ := gf_tail
  obtain ⟨D₁, hD₁, hmain⟩ := PartHRL_main A hA
  have hc0 : 0 < Real.pi * Real.sqrt (2 / 3) := mul_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num))
  have hsA : 0 ≤ Real.sqrt A := Real.sqrt_nonneg A
  have hn0R : (0 : ℝ) ≤ (n₀ : ℝ) + 3 := by positivity
  refine ⟨D₁ + Real.pi * Real.sqrt (2 / 3) * (Real.sqrt A + 1) +
      Real.pi * Real.sqrt (2 / 3) * ((n₀ : ℝ) + 3),
    add_nonneg (add_nonneg hD₁ (mul_nonneg hc0.le (by linarith))) (mul_nonneg hc0.le hn0R), ?_⟩
  intro N hN
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsqrt_form : Real.pi * Real.sqrt (2 * (N : ℝ) / 3) =
      Real.pi * Real.sqrt (2 / 3) * Real.sqrt N := by
    rw [show 2 * (N : ℝ) / 3 = 2 / 3 * N by ring, Real.sqrt_mul (by norm_num), mul_assoc]
  rw [hsqrt_form]
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = ⌈(N : ℝ) ^ ((3 : ℝ) / 4) *
      Real.sqrt (A * Real.log ((N : ℝ) + 2))⌉₊ := ⟨_, rfl⟩
  have hwle : (w : ℝ) ≤ Real.sqrt A * Real.sqrt N *
      ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((N : ℝ) + 2))) + 1 := by
    rw [hw]; exact PartHRL_W_le A hA.le N hN
  have hR1 := PartHRL_R_one N hN
  have hsN1 : 1 ≤ Real.sqrt (N : ℝ) := by
    have := Real.sqrt_le_sqrt hNR
    rwa [Real.sqrt_one] at this
  have hsN2 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hP1 : (1 : ℝ) ≤ (pcount N : ℝ) := by exact_mod_cast one_le_pcount N
  have hlogP : 0 ≤ Real.log (pcount N : ℝ) := Real.log_nonneg hP1
  have hDLnn : 0 ≤ D₁ + Real.pi * Real.sqrt (2 / 3) * (Real.sqrt A + 1) +
      Real.pi * Real.sqrt (2 / 3) * ((n₀ : ℝ) + 3) :=
    add_nonneg (add_nonneg hD₁ (mul_nonneg hc0.le (by linarith))) (mul_nonneg hc0.le hn0R)
  set c := Real.pi * Real.sqrt (2 / 3) with hc_def
  set DL := D₁ + c * (Real.sqrt A + 1) + c * ((n₀ : ℝ) + 3) with hDL_def
  set RN := (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((N : ℝ) + 2)) with hRN_def
  have hgoal : DL * (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((N : ℝ) + 2)) = DL * RN := by
    rw [hRN_def]; ring
  rw [hgoal]
  have hDLRN : 0 ≤ RN := by linarith
  by_cases hc : n₀ + 2 + w ≤ N
  · obtain ⟨n, hnd⟩ : ∃ n, n + w = N := ⟨N - w, by omega⟩
    have hnN : n ≤ N := by omega
    have hn_ge : n₀ + 2 ≤ n := by omega
    have hwn : ⌈(n : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * Real.log ((n : ℝ) + 2))⌉₊ ≤ w := by
      rw [hw]; exact PartHRL_W_mono A hA.le hnN
    have hmainn := hmain n (by omega) (hn₀ n (by omega))
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈(n : ℝ) ^ ((3 : ℝ) / 4) *
        Real.sqrt (A * Real.log ((n : ℝ) + 2))⌉₊ := ⟨_, rfl⟩
    rw [← hm] at hmainn hwn
    have hpm : pcount (n + m) ≤ pcount N := pcount_monotone (by omega)
    have hpos : (1 : ℝ) ≤ (pcount (n + m) : ℝ) := by exact_mod_cast one_le_pcount (n + m)
    have hlogp : Real.log (pcount (n + m) : ℝ) ≤ Real.log (pcount N : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hpm)
    have hsn_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (N : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hnN)
    have hsn2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hNn : (N : ℝ) = n + w := by rw [← hnd]; push_cast; ring
    have hsRN : 1 ≤ Real.sqrt (N : ℝ) * RN := one_le_mul_of_one_le_of_one_le hsN1 hR1
    have hstep : Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) - Real.sqrt (n : ℝ)) ≤
        Real.sqrt (N : ℝ) * ((Real.sqrt A + 1) * RN) := by
      linarith [mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (sub_nonneg.2 hsn_le), hsN2, hsn2, hNn, hwle, hsRN]
    have hsteps : Real.sqrt (N : ℝ) - Real.sqrt (n : ℝ) ≤ (Real.sqrt A + 1) * RN :=
      le_of_mul_le_mul_left hstep (by linarith)
    have hcmul := mul_le_mul_of_nonneg_left hsteps hc0.le
    have hRn := PartHRL_R_mono hnN
    have hRn' : (n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((n : ℝ) + 2)) ≤ RN :=
      hRn
    have hD1R := mul_le_mul_of_nonneg_left hRn' hD₁
    have hDLbig : (D₁ + c * (Real.sqrt A + 1)) * RN ≤ DL * RN :=
      mul_le_mul_of_nonneg_right (by rw [hDL_def]; linarith [mul_nonneg hc0.le hn0R]) hDLRN
    linarith [hmainn, hlogp, hcmul, hD1R, hDLbig, hDLnn]
  · have hlt : (N : ℝ) < (n₀ : ℝ) + 2 + w := by
      have : N < n₀ + 2 + w := by omega
      exact_mod_cast this
    have hsl : Real.sqrt (N : ℝ) < ((n₀ : ℝ) + 3) + Real.sqrt A * RN := by
      have h1 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) <
          Real.sqrt (N : ℝ) * (((n₀ : ℝ) + 3) + Real.sqrt A * RN) := by
        linarith [mul_le_mul_of_nonneg_left hsN1 (show (0 : ℝ) ≤ (n₀ : ℝ) + 3 by positivity), hsN2, hlt, hwle]
      exact lt_of_mul_lt_mul_left h1 (Real.sqrt_nonneg _)
    have hcs := mul_le_mul_of_nonneg_left hsl.le hc0.le
    have hcR := mul_le_mul_of_nonneg_left hR1 (show (0 : ℝ) ≤ c * ((n₀ : ℝ) + 3) by positivity)
    have hDLbig : (c * ((n₀ : ℝ) + 3) + c * Real.sqrt A) * RN ≤ DL * RN :=
      mul_le_mul_of_nonneg_right (by rw [hDL_def]; linarith [hD₁, hc0]) hDLRN
    linarith [hcs, hcR, hDLbig, hDLnn, hlogP]

end RingCSP.Rcsp
