module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RScope

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

private lemma RNArith_ell_ge (n : ℕ) : 1 ≤ Real.logb 2 ((n : ℝ) + 4) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  norm_num; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

private lemma RNArith_ell_le (n : ℕ) : Real.logb 2 ((n : ℝ) + 4) ≤ 2 * ((n : ℝ) + 4) := by
  have h2 := Real.log_two_gt_d9
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < n + 4 by positivity)
  have hl0 : 0 ≤ Real.log ((n:ℝ) + 4) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

private lemma RNArith_ell_pow (n : ℕ) (hn : 2 ≤ n) :
    Real.logb 2 ((n : ℝ) + 4) ^ 12 ≤ (3 * (Nat.factorial 12) * 2 ^ 12 : ℝ) * n := by
  have h2 := Real.log_two_gt_d9
  have hx : (0:ℝ) ≤ Real.log ((n:ℝ) + 4) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have he := Real.pow_div_factorial_le_exp (x := Real.log ((n:ℝ) + 4)) hx 12
  rw [Real.exp_log (by positivity)] at he
  have hf : (0:ℝ) < (Nat.factorial 12 : ℝ) := by positivity
  rw [div_le_iff₀ hf] at he
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : (1/2 : ℝ) ≤ Real.log 2 := by linarith
  rw [Real.logb, div_pow]
  rw [div_le_iff₀ (by positivity)]
  have hp : (1/2:ℝ) ^ 12 ≤ Real.log 2 ^ 12 := pow_le_pow_left₀ (by norm_num) hl2 12
  calc Real.log ((n:ℝ) + 4) ^ 12 ≤ ((n:ℝ) + 4) * (Nat.factorial 12) := he
    _ ≤ 3 * (Nat.factorial 12) * 2 ^ 12 * n * (1/2) ^ 12 := by nlinarith
    _ ≤ 3 * (Nat.factorial 12) * 2 ^ 12 * n * Real.log 2 ^ 12 := by
        apply mul_le_mul_of_nonneg_left hp; positivity

private lemma RNArith_q (n z : ℕ) (hz : 1 ≤ z) (hn : 1 ≤ n) (h3 : n ≤ z ^ 3) :
    (n / z + 1) ^ 3 ≤ 8 * n ^ 2 := by
  set q := n / z
  have h1 : q * z ≤ n := Nat.div_mul_le_self n z
  have h2 : q ≤ z ^ 2 := by
    have : q * z ≤ z ^ 2 * z := by
      calc q * z ≤ n := h1
        _ ≤ z ^ 3 := h3
        _ = z ^ 2 * z := by ring
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have h4 : q ^ 3 ≤ n ^ 2 := by
    calc q ^ 3 = q * q ^ 2 := by ring
      _ ≤ z ^ 2 * q ^ 2 := Nat.mul_le_mul_right _ h2
      _ = (q * z) ^ 2 := by ring
      _ ≤ n ^ 2 := Nat.pow_le_pow_left h1 2
  rcases Nat.eq_zero_or_pos q with hq | hq
  · rw [hq]; nlinarith
  · calc (q + 1) ^ 3 ≤ (2 * q) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * q ^ 3 := by ring
      _ ≤ 8 * n ^ 2 := by omega

private lemma RNArith_clog (a : ℝ) (ha : 0 ≤ a) (n m : ℕ) (hn : 2 ≤ n) (hnm : n ≤ m)
    (hm : (m : ℝ) ≤ a * n * Real.logb 2 (n + 4) ^ 2 + 1) :
    (Nat.clog 2 (2 * m) : ℝ) ≤
      (Real.logb 2 (2 * (4 * a + 1)) + 4) * Real.logb 2 ((n : ℝ) + 4) := by
  set ℓ := Real.logb 2 ((n : ℝ) + 4) with hℓ
  have hℓ1 := RNArith_ell_ge n
  have hℓ2 := RNArith_ell_le n
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hm2 : 1 < 2 * m := by omega
  have hc := Nat.pow_pred_clog_lt_self 2 hm2
  have hc' : (2:ℝ) ^ ((Nat.clog 2 (2 * m)).pred : ℝ) < 2 * (m:ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hc
  have hpos : (0:ℝ) < 2 * m := by
    have : (2:ℝ) ≤ m := by exact_mod_cast (le_trans hn hnm)
    linarith
  have hlt := (Real.lt_logb_iff_rpow_lt (by norm_num : (1:ℝ) < 2) hpos).2 hc'
  have hcl : (Nat.clog 2 (2 * m) : ℝ) ≤ ((Nat.clog 2 (2 * m)).pred : ℝ) + 1 := by
    have : Nat.clog 2 (2 * m) ≤ (Nat.clog 2 (2 * m)).pred + 1 := by
      rw [Nat.pred_eq_sub_one]; omega
    exact_mod_cast this
  -- 2m ≤ 2(4a+1)(n+4)^3
  have hℓsq : ℓ ^ 2 ≤ 4 * ((n:ℝ) + 4) ^ 2 := by nlinarith
  have hmb : 2 * (m:ℝ) ≤ 2 * (4 * a + 1) * ((n:ℝ) + 4) ^ 3 := by
    have : a * n * ℓ ^ 2 ≤ a * n * (4 * ((n:ℝ) + 4) ^ 2) :=
      mul_le_mul_of_nonneg_left hℓsq (by positivity)
    nlinarith
  have hlog : Real.logb 2 (2 * m) ≤ Real.logb 2 (2 * (4 * a + 1)) + 3 * ℓ := by
    calc Real.logb 2 (2 * m) ≤ Real.logb 2 (2 * (4 * a + 1) * ((n:ℝ) + 4) ^ 3) :=
          Real.logb_le_logb_of_le (by norm_num) hpos hmb
      _ = Real.logb 2 (2 * (4 * a + 1)) + 3 * ℓ := by
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]; push_cast; ring
  have hc1 : 1 ≤ Real.logb 2 (2 * (4 * a + 1)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num; linarith
  nlinarith

/-- **S06.** The number `N = K n (log₂log₂(n+4) + 1)` bounds the total width (`3N`) and the
widths of the scopes (`N^{3/4}`). -/
theorem rN_bounds (a : ℝ) (ha : 0 ≤ a) : ∃ K : ℝ, 2 ≤ K ∧ ∀ n m : ℕ, 2 ≤ n → n ≤ m →
    (m : ℝ) ≤ a * n * Real.logb 2 (n + 4) ^ 2 + 1 →
      2 ≤ K * n * (Real.logb 2 (Real.logb 2 (n + 4)) + 1) ∧
      2 * ((tZ n : ℝ) ^ 2 + n * Real.logb 2 (6 * (m + 1) / n)) ≤
        3 * (K * n * (Real.logb 2 (Real.logb 2 (n + 4)) + 1)) ∧
      ((2 * (n / tZ n + 1) * Nat.clog 2 (2 * m) : ℕ) : ℝ) ≤
        (K * n * (Real.logb 2 (Real.logb 2 (n + 4)) + 1)) ^ ((1 : ℝ) - 1 / 4) := by
  set c := Real.logb 2 (6 * (a + 1))
  set C := Real.logb 2 (2 * (4 * a + 1)) + 4
  set D : ℝ := 3 * (Nat.factorial 12) * 2 ^ 12
  set E : ℝ := 2 ^ 24 * C ^ 12 * D
  have hc0 : 0 ≤ c := Real.logb_nonneg (by norm_num) (by linarith)
  have hC0 : 0 ≤ C := by
    have : 0 ≤ Real.logb 2 (2 * (4 * a + 1)) := Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  have hD0 : 0 ≤ D := by positivity
  refine ⟨max 8 (max (8 + 2 * c) E), le_max_of_le_left (by norm_num), ?_⟩
  set K := max 8 (max (8 + 2 * c) E) with hK
  have hK8 : 8 ≤ K := le_max_left _ _
  have hKc : 8 + 2 * c ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKE : E ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  intro n m hn hnm hm
  set ℓ := Real.logb 2 ((n : ℝ) + 4) with hℓ
  set L := Real.logb 2 ℓ with hL
  have hℓ1 : 1 ≤ ℓ := RNArith_ell_ge n
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) hℓ1
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : 0 ≤ K * n * (L + 1) := by positivity
  have hKn16 : 16 ≤ K * n := by nlinarith
  have hKnL : 0 ≤ K * n * L := mul_nonneg (by positivity) hL0
  refine ⟨by nlinarith, ?_, ?_⟩
  · -- total width
    obtain ⟨hz1, hz3, hzl⟩ := tZ_spec n (by omega)
    have hz2 : tZ n ^ 2 ≤ 4 * n := by
      rcases Nat.lt_or_ge (tZ n) 2 with h | h
      · have : tZ n = 1 := by omega
        rw [this]; omega
      · have e1 : tZ n ≤ 2 * (tZ n - 1) := by omega
        have e2 : (tZ n - 1) ^ 2 ≤ (tZ n - 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        calc tZ n ^ 2 ≤ (2 * (tZ n - 1)) ^ 2 := Nat.pow_le_pow_left e1 2
          _ = 4 * (tZ n - 1) ^ 2 := by ring
          _ ≤ 4 * n := by omega
    have hz2' : ((tZ n : ℝ)) ^ 2 ≤ 4 * n := by exact_mod_cast hz2
    have hdiv : 6 * ((m:ℝ) + 1) / n ≤ 6 * (a + 1) * ℓ ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : (1:ℝ) ≤ ℓ ^ 2 := by nlinarith
      nlinarith
    have hlog : Real.logb 2 (6 * ((m:ℝ) + 1) / n) ≤ c + 2 * L := by
      calc Real.logb 2 (6 * ((m:ℝ) + 1) / n) ≤ Real.logb 2 (6 * (a + 1) * ℓ ^ 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv
        _ = c + 2 * L := by
            rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]; push_cast; ring
    have h1 : (n:ℝ) * Real.logb 2 (6 * ((m:ℝ) + 1) / n) ≤ n * (c + 2 * L) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have h2 : (3 * K - 4) * L ≥ 0 := mul_nonneg (by linarith) hL0
    have h3 : (n:ℝ) * ((3 * K - 4) * L) ≥ 0 := mul_nonneg (by positivity) h2
    have h4 : (n:ℝ) * (3 * K - 8 - 2 * c) ≥ 0 := mul_nonneg (by positivity) (by linarith)
    nlinarith
  · -- scope widths
    obtain ⟨hz1, hz3, _⟩ := tZ_spec n (by omega)
    set N := K * n * (L + 1) with hNdef
    set X : ℝ := ((2 * (n / tZ n + 1) * Nat.clog 2 (2 * m) : ℕ) : ℝ) with hX
    have hX0 : 0 ≤ X := Nat.cast_nonneg _
    have hq := RNArith_q n (tZ n) hz1 (by omega) hz3
    have hq' : (((n / tZ n + 1 : ℕ) : ℝ)) ^ 3 ≤ 8 * (n:ℝ) ^ 2 := by exact_mod_cast hq
    have hcl := RNArith_clog a ha n m hn hnm hm
    have hcl0 : (0:ℝ) ≤ (Nat.clog 2 (2 * m) : ℝ) := Nat.cast_nonneg _
    have hcl12 : (Nat.clog 2 (2 * m) : ℝ) ^ 12 ≤ C ^ 12 * (D * n) := by
      calc (Nat.clog 2 (2 * m) : ℝ) ^ 12 ≤ (C * ℓ) ^ 12 := pow_le_pow_left₀ hcl0 hcl 12
        _ = C ^ 12 * ℓ ^ 12 := by ring
        _ ≤ C ^ 12 * (D * n) :=
            mul_le_mul_of_nonneg_left (RNArith_ell_pow n hn) (by positivity)
    have hX12 : X ^ 12 ≤ E * (n:ℝ) ^ 9 := by
      have hXe : X = 2 * ((n / tZ n + 1 : ℕ) : ℝ) * (Nat.clog 2 (2 * m) : ℝ) := by
        rw [hX]; push_cast; ring
      have hq0 : (0:ℝ) ≤ ((n / tZ n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hq4 : ((((n / tZ n + 1 : ℕ) : ℝ)) ^ 3) ^ 4 ≤ (8 * (n:ℝ) ^ 2) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hq' 4
      rw [hXe]
      calc (2 * ((n / tZ n + 1 : ℕ) : ℝ) * (Nat.clog 2 (2 * m) : ℝ)) ^ 12
          = 2 ^ 12 * ((((n / tZ n + 1 : ℕ) : ℝ)) ^ 3) ^ 4 * (Nat.clog 2 (2 * m) : ℝ) ^ 12 := by
            ring
        _ ≤ 2 ^ 12 * (8 * (n:ℝ) ^ 2) ^ 4 * (C ^ 12 * (D * n)) := by
            gcongr
        _ = E * (n:ℝ) ^ 9 := by simp only [E]; ring
    have hN9 : E * (n:ℝ) ^ 9 ≤ N ^ 9 := by
      have hKn : K * n ≤ N := by
        rw [hNdef]; nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ K * n) hL0]
      have hK9 : K ≤ K ^ 9 := by
        calc K = K * 1 := by ring
          _ ≤ K * K ^ 8 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by linarith)
          _ = K ^ 9 := by ring
      calc E * (n:ℝ) ^ 9 ≤ K ^ 9 * (n:ℝ) ^ 9 :=
            mul_le_mul_of_nonneg_right (le_trans hKE hK9) (by positivity)
        _ = (K * n) ^ 9 := by ring
        _ ≤ N ^ 9 := pow_le_pow_left₀ (by positivity) hKn 9
    have hpow : (N ^ ((1:ℝ) - 1 / 4)) ^ (12:ℕ) = N ^ (9:ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0, ← Real.rpow_natCast]; norm_num
    rw [← pow_le_pow_iff_left₀ hX0 (Real.rpow_nonneg hN0 _) (by norm_num : (12:ℕ) ≠ 0), hpow]
    exact le_trans hX12 hN9

end RingCSP.TspRand
