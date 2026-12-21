module

public import RingCSP.A3.A3Defs
public import RingCSP.Rcsp.PartLogL

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open RingCSP.Rcsp RingCSP.Rcsp.Pc

private lemma F1H_q (N : ℕ) (hN : 1 ≤ N) :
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

private lemma F1H_W_le (A : ℝ) (hA : 0 ≤ A) (N : ℕ) (hN : 1 ≤ N) :
    (⌈(N : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * Real.log ((N : ℝ) + 2))⌉₊ : ℝ) ≤
      Real.sqrt A * Real.sqrt (N : ℝ) *
        ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((N : ℝ) + 2))) + 1 := by
  obtain ⟨q, _, hq1, _, h3, hsq⟩ := F1H_q N hN
  have hx : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * Real.log ((N : ℝ) + 2)) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.sqrt_nonneg _)
  have h := Nat.ceil_lt_add_one hx
  have heq : (N : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * Real.log ((N : ℝ) + 2)) =
      Real.sqrt A * Real.sqrt (N : ℝ) *
        ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((N : ℝ) + 2))) := by
    rw [Real.sqrt_mul hA, h3, hq1, hsq]; ring
  linarith [heq]

private lemma F1H_W_mono (A : ℝ) (hA : 0 ≤ A) {m N : ℕ} (hmN : m ≤ N) :
    ⌈(m : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * Real.log ((m : ℝ) + 2))⌉₊ ≤
      ⌈(N : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * Real.log ((N : ℝ) + 2))⌉₊ := by
  apply Nat.ceil_mono
  have hm : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact mul_le_mul (Real.rpow_le_rpow hm0 hm (by norm_num))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by linarith)) hA))
    (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

private lemma F1H_R_mono {m N : ℕ} (hmN : m ≤ N) :
    (m : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((m : ℝ) + 2)) ≤
      (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((N : ℝ) + 2)) := by
  have hm : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact mul_le_mul (Real.rpow_le_rpow hm0 hm (by norm_num))
    (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith)))
    (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

private lemma F1H_R_one (N : ℕ) (hN : 1 ≤ N) :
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

private lemma F1H_main (A : ℝ) (hA : 0 < A) (D₁ : ℝ)
    (hD : D₁ = Real.pi * Real.sqrt (2 / 3) * Real.sqrt A / 2 + Real.pi * Real.sqrt (2 / 3) / 2
      + |Real.log (Real.pi * Real.sqrt (2 / 3) / 2)| + 2 + (Real.log 2 + 2)
      + |Real.log (2 * Real.sqrt A + 3)| + 3) :
    ∀ n : ℕ, 2 ≤ n →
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
  subst hD
  intro n hn2 htail
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  obtain ⟨q, hq1, hqdef, hq4, -, hsq⟩ := F1H_q n (by omega)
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
  have hWle := F1H_W_le A hA.le n (by omega)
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

/-- Pointwise form of `hr_upper`: `p(k) ≤ exp(π √(2/3) √k)`. -/
private lemma F1T_pc_le (k : ℕ) :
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
private lemma F1T_le_of_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  nlinarith

/-- Small helper: `0 ≤ a → a < b → a² < b²`. -/
private lemma F1T_sq_lt (a b : ℝ) (ha : 0 ≤ a) (h : a < b) : a ^ 2 < b ^ 2 := by
  nlinarith

/-- The window estimate: if `100 s³ L < (r² − s²)²` and `0 ≤ r ≤ 2s`, then
`3L ≤ c (r − s)² / (2s)`. -/
private lemma F1T_win (s r L c : ℝ) (hs : 0 < s) (hr0 : 0 ≤ r) (hL : 0 ≤ L)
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
private lemma F1T_e2 : Real.exp 2 ≤ 7.4 := by
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_lt_d9
  rw [h2]
  nlinarith [Real.exp_pos 1]

/-- `1 - q ≥ t/8` when `q (1 + t/4) ≤ 1` and `0 < t ≤ 4`. -/
private lemma F1T_q (t q : ℝ) (ht0 : 0 < t) (ht4 : t ≤ 4) (hq : q * (1 + t / 4) ≤ 1) :
    t / 8 ≤ 1 - q := by
  by_contra h
  push_neg at h
  nlinarith [mul_pos ht0 ht0, mul_nonneg ht0.le (by linarith : (0 : ℝ) ≤ 4 - t)]

/-- Numerical closing estimate (`s = √n ≥ 1000`, `c = π√(2/3) ∈ [2.4, 4]`). -/
private lemma F1T_num (s c E2 : ℝ) (hs : 1000 ≤ s) (hc1 : 2.4 ≤ c) (hE2pos : 0 < E2)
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

private lemma F1T_tail (n : ℕ) (hn : 1000000 ≤ n) :
    ∑' k : ℕ, (if ⌈(n : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (100 * Real.log (n + 2))⌉₊ <
          ((k : ℤ) - n).natAbs then
        (pcount k : ℝ) *
          Real.exp (-(Real.pi * Real.sqrt (2 / 3) / (2 * Real.sqrt n) * k)) else 0) ≤
      Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt n / 2) *
        (Real.pi * Real.sqrt (2 / 3) / (2 * Real.sqrt n)) / (2 * Real.exp 2) := by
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
    F1T_le_of_sq 1000 s (by norm_num) hs0 (by rw [hs2]; linarith)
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
          F1T_sq_lt X _ hX0 hXlt
        rw [hXsq, habs, sq_abs] at h1
        exact h1
      have hpc : (pcount k : ℝ) ≤ Real.exp (c * Real.sqrt k) := by
        rw [hc_def]; exact F1T_pc_le k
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
          F1T_le_of_sq _ _ hr0 (by linarith) (by rw [hr2, mul_pow, hs2]; linarith)
        have hexp1 : 3 * L ≤ c * (Real.sqrt k - s) ^ 2 / (2 * s) := by
          apply F1T_win s (Real.sqrt k) L c hspos hr0 hL0 hc_lo hrle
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
          F1T_le_of_sq _ _ (by linarith) hr0 (by rw [hr2, mul_pow, hs2]; linarith)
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
  have h1q : t / 8 ≤ 1 - Real.exp (-(t / 4)) := F1T_q t _ ht0 ht4 hq1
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
  have hE2 : Real.exp 2 ≤ 7.4 := F1T_e2
  have hE2pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hnum : ∑' i, b i ≤ t / (2 * Real.exp 2) := by
    have hsum := F1T_num s c (Real.exp 2) hs1000 hc_lo hE2pos hE2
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

private lemma F1_gen (A : ℝ) (hA : 0 < A) (n₀ : ℕ)
    (hn₀ : ∀ n : ℕ, n₀ ≤ n →
      (∑' k : ℕ, (if ⌈(n : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * Real.log (n + 2))⌉₊ <
          ((k : ℤ) - n).natAbs then
        (pcount k : ℝ) *
          Real.exp (-(Real.pi * Real.sqrt (2 / 3) / (2 * Real.sqrt n) * k)) else 0)) ≤
        Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt n / 2) *
          (Real.pi * Real.sqrt (2 / 3) / (2 * Real.sqrt n)) / (2 * Real.exp 2))
    (D₁ : ℝ) (hD₁ : 0 ≤ D₁)
    (hmain : ∀ n : ℕ, 2 ≤ n →
      (∑' k : ℕ, (if ⌈(n : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * Real.log (n + 2))⌉₊ <
          ((k : ℤ) - n).natAbs then
        (pcount k : ℝ) *
          Real.exp (-(Real.pi * Real.sqrt (2 / 3) / (2 * Real.sqrt n) * k)) else 0)) ≤
        Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt n / 2) *
          (Real.pi * Real.sqrt (2 / 3) / (2 * Real.sqrt n)) / (2 * Real.exp 2) →
      Real.pi * Real.sqrt (2 / 3) * Real.sqrt n -
          D₁ * ((n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (n + 2))) ≤
        Real.log (pcount (n + ⌈(n : ℝ) ^ ((3 : ℝ) / 4) *
          Real.sqrt (A * Real.log (n + 2))⌉₊) : ℝ)) :
    ∀ N : ℕ, 1 ≤ N →
      Real.pi * Real.sqrt (2 * (N : ℝ) / 3) - (D₁ + Real.pi * Real.sqrt (2 / 3) * (Real.sqrt A + 1) +
        Real.pi * Real.sqrt (2 / 3) * ((n₀ : ℝ) + 3)) * (N : ℝ) ^ ((1 : ℝ) / 4) *
          Real.sqrt (Real.log ((N : ℝ) + 2)) -
        (D₁ + Real.pi * Real.sqrt (2 / 3) * (Real.sqrt A + 1) +
          Real.pi * Real.sqrt (2 / 3) * ((n₀ : ℝ) + 3)) ≤ Real.log (pcount N) := by
  have hc0 : 0 < Real.pi * Real.sqrt (2 / 3) := mul_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num))
  have hsA : 0 ≤ Real.sqrt A := Real.sqrt_nonneg A
  have hn0R : (0 : ℝ) ≤ (n₀ : ℝ) + 3 := by positivity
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
    rw [hw]; exact F1H_W_le A hA.le N hN
  have hR1 := F1H_R_one N hN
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
      rw [hw]; exact F1H_W_mono A hA.le hnN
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
    have hRn := F1H_R_mono hnN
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

theorem thm_part_lower_weak : ThmPartLowerWeak := by
  have hsq23 : (0.8 : ℝ) ≤ Real.sqrt (2 / 3) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 / 3 by norm_num), Real.sqrt_nonneg (2 / 3 : ℝ)]
  have hsq1 : Real.sqrt (2 / 3) ≤ 1 := by
    have := Real.sqrt_le_sqrt (show (2 / 3 : ℝ) ≤ 1 by norm_num)
    rwa [Real.sqrt_one] at this
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hcpos : 0 < Real.pi * Real.sqrt (2 / 3) := mul_pos Real.pi_pos (by linarith)
  have hc4 : Real.pi * Real.sqrt (2 / 3) ≤ 4 := by
    have := mul_le_mul hpi4 hsq1 (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have hc24 : (2.4 : ℝ) ≤ Real.pi * Real.sqrt (2 / 3) := by nlinarith
  have hs100 : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hlog23 : |Real.log (2 * Real.sqrt 100 + 3)| ≤ 22 := by
    rw [hs100, show (2 : ℝ) * 10 + 3 = 23 by norm_num,
      abs_of_nonneg (Real.log_nonneg (by norm_num))]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 23 by norm_num)
    linarith
  have hlogc : |Real.log (Real.pi * Real.sqrt (2 / 3) / 2)| ≤ 2 := by
    have hy : (0 : ℝ) < Real.pi * Real.sqrt (2 / 3) / 2 := by positivity
    have hy1 : (1.2 : ℝ) ≤ Real.pi * Real.sqrt (2 / 3) / 2 := by linarith
    have hup := Real.log_le_sub_one_of_pos hy
    have hlo := Real.one_sub_inv_le_log_of_pos hy
    have hinv : (Real.pi * Real.sqrt (2 / 3) / 2)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hy]; linarith
    rw [abs_le]
    constructor <;> linarith
  have hD1 : 0 ≤ Real.pi * Real.sqrt (2 / 3) * Real.sqrt 100 / 2
      + Real.pi * Real.sqrt (2 / 3) / 2
      + |Real.log (Real.pi * Real.sqrt (2 / 3) / 2)| + 2 + (Real.log 2 + 2)
      + |Real.log (2 * Real.sqrt 100 + 3)| + 3 := by
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ Real.pi * Real.sqrt (2 / 3) * Real.sqrt 100 := by positivity
    have h5 : 0 ≤ Real.pi * Real.sqrt (2 / 3) := hcpos.le
    positivity
  have key := F1_gen 100 (by norm_num) 1000000 (fun n hn => F1T_tail n hn) _ hD1
    (fun n hn2 ht => F1H_main 100 (by norm_num) _ rfl n hn2 ht)
  unfold ThmPartLowerWeak PartLowerWeak cHR
  intro N hN
  have h := key N hN
  unfold pcount at h
  have hDLle : (Real.pi * Real.sqrt (2 / 3) * Real.sqrt 100 / 2
      + Real.pi * Real.sqrt (2 / 3) / 2
      + |Real.log (Real.pi * Real.sqrt (2 / 3) / 2)| + 2 + (Real.log 2 + 2)
      + |Real.log (2 * Real.sqrt 100 + 3)| + 3
      + Real.pi * Real.sqrt (2 / 3) * (Real.sqrt 100 + 1)
      + Real.pi * Real.sqrt (2 / 3) * (((1000000 : ℕ) : ℝ) + 3)) ≤ 2 ^ 22 := by
    rw [hs100] at hlog23 ⊢
    rw [show (2 : ℝ) ^ 22 = 4194304 by norm_num]
    push_cast
    generalize |Real.log (Real.pi * Real.sqrt (2 / 3) / 2)| = L1 at hlogc ⊢
    generalize |Real.log (2 * 10 + 3)| = L2 at hlog23 ⊢
    generalize Real.log 2 = L3 at hlog2 ⊢
    generalize Real.pi * Real.sqrt (2 / 3) = c at hc4 hcpos ⊢
    linarith
  have hR : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((N : ℝ) + 2)) := by positivity
  have h2 := mul_le_mul_of_nonneg_right hDLle hR
  have hsqrt_form : Real.pi * Real.sqrt (2 * (N : ℝ) / 3) =
      Real.pi * Real.sqrt (2 / 3) * Real.sqrt N := by
    rw [show 2 * (N : ℝ) / 3 = 2 / 3 * N by ring, Real.sqrt_mul (by norm_num), mul_assoc]
  rw [hsqrt_form] at h
  linarith [h, h2]

end RingCSP.A3
