module

public import RingCSP.Chrom.ChDefs

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private lemma SmallRate_L_ge (m : ℕ) : 2 ≤ Real.logb 2 (4 + (m : ℝ)) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  norm_num

private lemma SmallRate_ell_ge (m : ℕ) : 1 ≤ Real.logb 2 (Real.logb 2 (4 + (m : ℝ))) := by
  have hL := SmallRate_L_ge m
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  norm_num; linarith

/-- `chRate m ≥ 0`. -/
theorem chRate_nonneg (m : ℕ) : 0 ≤ chRate m := by
  have h1 := SmallRate_ell_ge m
  unfold chRate
  apply div_nonneg _ (Real.sqrt_nonneg _)
  apply mul_nonneg (by positivity) (by linarith)

private lemma SmallRate_k_le (m : ℕ) : ((Nat.log 2 (4 + m) : ℕ) : ℝ) ≤ Real.logb 2 (4 + (m : ℝ)) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
  have := Nat.pow_log_le_self 2 (show 4 + m ≠ 0 by omega)
  exact_mod_cast this

private lemma SmallRate_logq (m q : ℕ) (hq : q ≤ q0 m) :
    Real.logb 2 q ≤ 2 * Real.logb 2 (Real.logb 2 (4 + (m : ℝ))) := by
  have hL := SmallRate_L_ge m
  have h1 := SmallRate_ell_ge m
  rcases Nat.eq_zero_or_pos q with rfl | hpos
  · simp; linarith
  have hk := SmallRate_k_le m
  have hqk : q ≤ Nat.log 2 (4 + m) + 1 := by
    unfold q0 at hq
    have := Nat.sqrt_le_self (Nat.log 2 (4 + m))
    omega
  have hqR : (q : ℝ) ≤ (Real.logb 2 (4 + (m : ℝ))) ^ 2 := by
    have : (q : ℝ) ≤ (Nat.log 2 (4 + m) : ℝ) + 1 := by exact_mod_cast hqk
    nlinarith
  calc Real.logb 2 q ≤ Real.logb 2 ((Real.logb 2 (4 + (m : ℝ))) ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) hqR
    _ = 2 * Real.logb 2 (Real.logb 2 (4 + (m : ℝ))) := by
        rw [Real.logb_pow]; push_cast; ring

private lemma SmallRate_sqrt (m : ℕ) :
    Real.sqrt (Real.logb 2 (4 + (m : ℝ))) ≤ 2 * Real.sqrt (Real.logb 2 (2 + (m : ℝ))) := by
  have hX : 0 ≤ Real.logb 2 (2 + (m : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by have : (0:ℝ) ≤ m := by positivity
                                       linarith)
  have hLX : Real.logb 2 (4 + (m : ℝ)) ≤ 4 * Real.logb 2 (2 + (m : ℝ)) := by
    have h : Real.logb 2 (4 + (m : ℝ)) ≤ Real.logb 2 ((2 + (m : ℝ)) ^ 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
    rw [Real.logb_pow] at h
    push_cast at h
    linarith
  have hs := Real.sq_sqrt hX
  calc Real.sqrt (Real.logb 2 (4 + (m : ℝ)))
      ≤ Real.sqrt ((2 * Real.sqrt (Real.logb 2 (2 + (m : ℝ)))) ^ 2) := by
        apply Real.sqrt_le_sqrt; nlinarith
    _ = 2 * Real.sqrt (Real.logb 2 (2 + (m : ℝ))) :=
        Real.sqrt_sq (by positivity)

/-- **H22.** -/
theorem small_exp_le : ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ (c : ℝ), 0 ≤ c → ∀ m q : ℕ, q ≤ q0 m →
    c * m * (2 * Real.logb 2 q) / Real.sqrt (Real.logb 2 (2 + (m : ℝ))) ≤ A₁ * c * chRate m := by
  refine ⟨8, by norm_num, fun c hc m q hq => ?_⟩
  have hL := SmallRate_L_ge m
  have h1 := SmallRate_ell_ge m
  have hlq := SmallRate_logq m q hq
  have hsq := SmallRate_sqrt m
  have hsL : 0 < Real.sqrt (Real.logb 2 (4 + (m : ℝ))) := Real.sqrt_pos.mpr (by linarith)
  have hm : (0 : ℝ) ≤ m := by positivity
  set ℓ := Real.logb 2 (Real.logb 2 (4 + (m : ℝ)))
  set r := Real.sqrt (Real.logb 2 (4 + (m : ℝ)))
  set s := Real.sqrt (Real.logb 2 (2 + (m : ℝ)))
  have hnum : 0 ≤ c * m * (4 * ℓ) := by positivity
  calc c * m * (2 * Real.logb 2 q) / s ≤ c * m * (4 * ℓ) / s := by
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ c * m * (4 * ℓ) / (r / 2) :=
        div_le_div_of_nonneg_left hnum (by positivity) (by linarith)
    _ = 8 * c * chRate m := by
        unfold chRate
        field_simp
        ring

end RingCSP.Chrom
