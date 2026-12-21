module

public import RingCSP.SpecSpaceLogW

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpaceLogW

/-- **M7** (private). `2^(β-1) < (D+1)^s + 1`. -/
theorem BetaFor_pred_lt (s D : ℕ) : 2 ^ (betaFor s D - 1) < (D + 1) ^ s + 1 := by
  have hpos : 0 < (D + 1) ^ s := by positivity
  have hX : 1 < (D + 1) ^ s + 1 := by omega
  unfold betaFor
  have h := Nat.pow_pred_clog_lt_self 2 hX
  simpa [Nat.pred_eq_sub_one] using h

/-- **M7.** `β ≥ 1`. -/
theorem betaFor_pos (s D : ℕ) : 1 ≤ betaFor s D := by
  unfold betaFor
  have hpos : 0 < (D + 1) ^ s := by positivity
  exact Nat.clog_pos (by norm_num) (by omega)

/-- **M7** (private). `2^β = 2 · 2^(β-1)` since `β ≥ 1`. -/
theorem BetaFor_two_pow (s D : ℕ) : 2 ^ betaFor s D = 2 * 2 ^ (betaFor s D - 1) := by
  have hb := betaFor_pos s D
  rw [← pow_succ']
  congr 1
  omega

/-- **M7.** `(D+1)^s ≤ r`. -/
theorem betaFor_ge (s D : ℕ) : (D + 1) ^ s ≤ 2 ^ betaFor s D - 1 := by
  have h : (D + 1) ^ s + 1 ≤ 2 ^ betaFor s D := by
    unfold betaFor
    exact Nat.le_pow_clog (by norm_num) _
  omega

/-- **M7.** `r < 2 (D+1)^s`. -/
theorem betaFor_lt (s D : ℕ) : 2 ^ betaFor s D - 1 < 2 * (D + 1) ^ s := by
  have h := BetaFor_pred_lt s D
  have h2 := BetaFor_two_pow s D
  have hp : 0 < 2 ^ betaFor s D := by positivity
  omega

/-- **M7.** `β ≤ s ⌈log₂(D+2)⌉ + 1`. -/
theorem betaFor_le (s D : ℕ) : betaFor s D ≤ s * Nat.clog 2 (D + 2) + 1 := by
  have h := BetaFor_pred_lt s D
  have h2 := BetaFor_two_pow s D
  have hA : 2 ^ betaFor s D ≤ 2 * (D + 1) ^ s := by omega
  have hD : D + 1 ≤ 2 ^ Nat.clog 2 (D + 2) := by
    have := Nat.le_pow_clog (b := 2) (by norm_num) (D + 2)
    omega
  have hS : (D + 1) ^ s ≤ 2 ^ (s * Nat.clog 2 (D + 2)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hD s
  have hT : 2 ^ betaFor s D ≤ 2 ^ (s * Nat.clog 2 (D + 2) + 1) := by
    rw [pow_succ]
    omega
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hT

/-- **M7.** `β ≤ s (log₂(D+2) + 1) + 1`, as a real bound. -/
theorem betaFor_le_real (s D : ℕ) :
    (betaFor s D : ℝ) ≤ s * (Real.logb 2 ((D : ℝ) + 2) + 1) + 1 := by
  have hnat := betaFor_le s D
  have hc1 : 1 ≤ Nat.clog 2 (D + 2) := Nat.clog_pos (b := 2) (n := D + 2) (by norm_num) (by omega)
  have hpow : 2 ^ (Nat.clog 2 (D + 2) - 1) < D + 2 :=
    by
      have h := Nat.pow_pred_clog_lt_self 2 (x := D + 2) (by omega)
      simpa [Nat.pred_eq_sub_one] using h
  have hcR : ((Nat.clog 2 (D + 2) - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((D : ℝ) + 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast hpow.le
  have hsub : ((Nat.clog 2 (D + 2) - 1 : ℕ) : ℝ) = (Nat.clog 2 (D + 2) : ℝ) - 1 := by
    rw [Nat.cast_sub hc1]
    simp
  have hcast : (Nat.clog 2 (D + 2) : ℝ) ≤ Real.logb 2 ((D : ℝ) + 2) + 1 := by
    linarith
  have hnatR : (betaFor s D : ℝ) ≤ (s : ℝ) * (Nat.clog 2 (D + 2) : ℝ) + 1 := by
    exact_mod_cast hnat
  have hs : (0 : ℝ) ≤ s := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hcast hs]

end RingCSP.SpaceLogW
