module

public import RingCSP.TspRand.RDefs
public import RingCSP.Cont.HBounds

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

private lemma RHRate_two_le_log (n : ℕ) : 2 ≤ hLog n :=
  Nat.le_log_of_pow_le one_lt_two (by omega)

private lemma RHRate_pow_le (n : ℕ) : 2 ^ hLog n ≤ n + 4 := Nat.pow_log_le_self 2 (by omega)

private lemma RHRate_lt_pow (n : ℕ) : n + 4 < 2 ^ (hLog n + 1) :=
  Nat.lt_pow_succ_log_self one_lt_two _

private lemma RHRate_sq_le (L : ℕ) : L ^ 2 ≤ 2 ^ (L + 1) := by
  induction L with
  | zero => norm_num
  | succ k ih =>
    have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    rw [pow_succ 2 (k+1)]
    nlinarith [pow_succ 2 k]

private lemma RHRate_div_le (n : ℕ) : n / hEll n + 1 ≤ hLog n ^ 2 := by
  have hL := RHRate_two_le_log n
  have hpos : 0 < hLog n ^ 2 := by positivity
  have h1 : n < hLog n ^ 2 * hEll n := Nat.lt_mul_div_succ n hpos
  have h2 : n / hEll n < hLog n ^ 2 := by
    rw [Nat.div_lt_iff_lt_mul (by unfold hEll; exact Nat.succ_pos _)]; linarith
  omega

private lemma RHRate_logb_ge (n : ℕ) : (hLog n : ℝ) ≤ Real.logb 2 (n + 4) := by
  have := Real.natLog_le_logb (n + 4) 2
  unfold hLog; exact_mod_cast this

private lemma RHRate_logb_lt (n : ℕ) : Real.logb 2 (n + 4) < hLog n + 1 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
  have := RHRate_lt_pow n
  have h : ((n + 4 : ℕ) : ℝ) < ((2 ^ (hLog n + 1) : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at h
  rw [show ((hLog n : ℝ) + 1) = ((hLog n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  exact h

private lemma RHRate_hD_le (n : ℕ) : hD n ≤ 2 ^ (2 * hLog n + 9) := by
  have hdiv := Nat.pow_le_pow_left (RHRate_div_le n) 2
  have hsq := Nat.pow_le_pow_left (RHRate_sq_le (hLog n)) 2
  unfold hD
  calc 72 * (n / hEll n + 1) ^ 2 ≤ 128 * (hLog n ^ 2) ^ 2 := by omega
    _ ≤ 128 * (2 ^ (hLog n + 1)) ^ 2 := by omega
    _ = 2 ^ (2 * hLog n + 9) := by ring

private lemma RHRate_nat (c n : ℕ) :
    (n + 1) ^ (c * hEll n) * hD n ^ (2 * hEll n) ≤ 2 ^ ((2 * c + 13) * hLog n * hEll n) := by
  have hL : 2 ≤ hLog n := RHRate_two_le_log n
  have hdiv : n / hEll n + 1 ≤ hLog n ^ 2 := RHRate_div_le n
  have hsq := RHRate_sq_le (hLog n)
  have hlt := RHRate_lt_pow n
  set L := hLog n
  set l := hEll n
  have h1 : n + 1 ≤ 2 ^ (L + 1) := by omega
  have h2 : hD n ≤ 2 ^ (2 * L + 9) := RHRate_hD_le n
  calc (n + 1) ^ (c * l) * hD n ^ (2 * l)
      ≤ (2 ^ (L + 1)) ^ (c * l) * (2 ^ (2 * L + 9)) ^ (2 * l) := by gcongr
    _ = 2 ^ ((L + 1) * (c * l) + (2 * L + 9) * (2 * l)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ 2 ^ ((2 * c + 13) * L * l) := by
        apply Nat.pow_le_pow_right (by norm_num)
        nlinarith [Nat.zero_le (c * l), Nat.zero_le l]

/-- `hLog n · hEll n ≤ 25 · trRate n` for `n ≥ 1`. -/
private lemma RHRate_real (n : ℕ) (hn : 1 ≤ n) :
    ((hLog n * hEll n : ℕ) : ℝ) ≤ 25 * RingCSPSpecTspRand.trRate n := by
  have hL : 2 ≤ hLog n := RHRate_two_le_log n
  have hsq := RHRate_sq_le (hLog n)
  have hp : 2 ^ hLog n ≤ n + 4 := RHRate_pow_le n
  have hge := RHRate_logb_ge n
  have hlt := RHRate_logb_lt n
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy2 : (2 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 4) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_two]
    nlinarith
  have hlog : 1 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    exact hy2
  -- n / √log₂(n+4) ≤ trRate n, since log₂log₂(n+4) ≥ 1
  have hτ : (n : ℝ) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) ≤ RingCSPSpecTspRand.trRate n := by
    have hs : 0 < Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) :=
      Real.sqrt_pos.mpr (by linarith)
    unfold RingCSPSpecTspRand.trRate
    rw [div_le_div_iff_of_pos_right hs]
    have h0 : (0 : ℝ) ≤ n := by positivity
    have := mul_le_mul_of_nonneg_left hlog h0
    linarith
  set L := hLog n with hLdef
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hl : (hEll n : ℝ) ≤ n / (L : ℝ) ^ 2 + 1 := by
    unfold hEll
    push_cast
    have := Nat.cast_div_le (α := ℝ) (m := n) (n := L ^ 2)
    push_cast at this
    linarith
  have hL2n : ((L : ℝ) + 1) ^ 2 ≤ 23 * n := by
    have : L ^ 2 ≤ 10 * n := by
      have : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
      omega
    have h' : ((L : ℝ)) ^ 2 ≤ 10 * n := by exact_mod_cast this
    nlinarith
  set y := Real.logb 2 ((n : ℝ) + 4) with hydef
  set s := Real.sqrt y with hsdef
  have hs2 : s ^ 2 = y := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by nlinarith [Real.sqrt_nonneg y]
  have hLpos : (0 : ℝ) < L := by linarith
  -- L · ℓ ≤ n/L + L ≤ 25 n / s
  have key : (L : ℝ) * hEll n ≤ 25 * (n / s) := by
    have e1 : (L : ℝ) * hEll n ≤ n / L + L := by
      calc (L : ℝ) * hEll n ≤ L * (n / (L : ℝ) ^ 2 + 1) := by gcongr
        _ = n / L + L := by field_simp
    have hss : s ≤ s ^ 2 := by nlinarith
    have e2 : (n : ℝ) / L ≤ 2 * (n / s) := by
      have : (n : ℝ) / L ≤ n / (s / 2) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      calc (n : ℝ) / L ≤ n / (s / 2) := this
        _ = 2 * (n / s) := by field_simp
    have e3 : (L : ℝ) ≤ 23 * (n / s) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      have hLs : (L : ℝ) ≤ s ^ 2 := by linarith
      have hy : y ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := by
        have : 0 ≤ y := by linarith
        exact pow_le_pow_left₀ this hlt.le 2
      have h3 : (L : ℝ) * s ≤ s ^ 2 * s := mul_le_mul_of_nonneg_right hLs (by linarith)
      have h4 : s ^ 2 * s ≤ s ^ 2 * s ^ 2 :=
        mul_le_mul_of_nonneg_left hss (by positivity)
      have h5 : s ^ 2 * s ^ 2 = y ^ 2 := by rw [hs2]; ring
      linarith
    linarith
  push_cast
  linarith

/-- **S11.** `hRate_le` with the rate `τ(n)` of `prop:tsp-randomised`. -/
theorem hRate_le_tr (c : ℕ) : ∃ a : ℝ, ∀ n : ℕ, 1 ≤ n →
    ((n + 1 : ℝ) ^ (c * hEll n) * (hD n : ℝ) ^ (2 * hEll n)) ≤
      (2 : ℝ) ^ (a * RingCSPSpecTspRand.trRate n) := by
  refine ⟨(2 * c + 13) * 25, fun n hn => ?_⟩
  have h1 : ((n + 1 : ℝ) ^ (c * hEll n) * (hD n : ℝ) ^ (2 * hEll n)) ≤
      ((2 : ℝ) ^ ((2 * c + 13) * hLog n * hEll n : ℕ)) := by
    exact_mod_cast RHRate_nat c n
  refine h1.trans ?_
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hR := RHRate_real n hn
  push_cast at hR ⊢
  have hc : (0 : ℝ) ≤ 2 * c + 13 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hR hc]

end RingCSP.TspRand
