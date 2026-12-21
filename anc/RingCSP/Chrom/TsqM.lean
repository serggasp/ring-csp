module

public import RingCSP.Chrom.ChDefs
public import RingCSP.Group2.G2Width
public import RingCSP.Group2.G2Mono

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork
open RingCSP.Rcsp

/-- **H07.** -/
theorem tsq_le_m (c : ℝ) (hc : 0 < c) (r d : ℕ) (hd : 1 ≤ d) (S : Shape) (hS : S.Reduced)
    (hcard : ∀ k, (S.scope k).card ≤ r) (hdom : ∀ x, S.dom x ≤ d) (m : ℕ) (hm : S.m ≤ m) :
    TsqU c S ≤
      (2 : ℝ) ^ (c * m * (r * Real.logb 2 d) / Real.sqrt (Real.logb 2 (2 + (m : ℝ)))) := by
  have hmpos : 0 < S.m := hS.1
  have hBone : 1 ≤ S.maxWidth := RingCSP.Group2.one_le_maxWidth S hS
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog : 0 ≤ Real.logb 2 (d : ℝ) := Real.logb_nonneg (by norm_num) hd1
  have hX0 : 0 ≤ (r : ℝ) * Real.logb 2 d := mul_nonneg (Nat.cast_nonneg _) hlog
  have hXk : ∀ k : Fin S.m, S.cwidth k ≤ (r : ℝ) * Real.logb 2 d := fun k =>
    (RingCSP.Group2.cwidth_le_card_mul_logb S hdom k).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard k) hlog)
  have hBX : S.maxWidth ≤ (r : ℝ) * Real.logb 2 d :=
    RingCSP.Group2.maxWidth_le_of_cwidth_le S hmpos hXk
  have hL0 : 0 ≤ S.totalWidth := RingCSP.Group2.totalWidth_nonneg S
  have hLm : S.totalWidth ≤ (S.m : ℝ) * S.maxWidth := RingCSP.Group2.totalWidth_le_m_mul_maxWidth S
  have hBpos : 0 < S.maxWidth := by linarith
  have h1 : RingCSP.Group2.rate S.totalWidth S.maxWidth
      ≤ RingCSP.Group2.rate ((S.m : ℝ) * S.maxWidth) S.maxWidth :=
    RingCSP.Group2.rate_mono_L hL0 hLm hBpos
  rw [RingCSP.Group2.rate_mul_self _ hBpos.ne'] at h1
  unfold RingCSP.Group2.rate at h1
  have hden : 0 ≤ Real.sqrt (Real.logb 2 (2 + (S.m : ℝ))) := Real.sqrt_nonneg _
  have h2 : (S.m : ℝ) * S.maxWidth / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ)))
      ≤ (S.m : ℝ) * ((r : ℝ) * Real.logb 2 d) / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ))) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBX (Nat.cast_nonneg _)) hden
  have hmm : (S.m : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h3 : RingCSP.Group2.rate (S.m : ℝ) 1 ≤ RingCSP.Group2.rate (m : ℝ) 1 :=
    RingCSP.Group2.rate_mono_L (Nat.cast_nonneg _) hmm one_pos
  unfold RingCSP.Group2.rate at h3
  simp only [div_one] at h3
  have h4 : (S.m : ℝ) * ((r : ℝ) * Real.logb 2 d) / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ)))
      ≤ (m : ℝ) * ((r : ℝ) * Real.logb 2 d) / Real.sqrt (Real.logb 2 (2 + (m : ℝ))) := by
    rw [mul_div_right_comm, mul_div_right_comm (m : ℝ)]
    exact mul_le_mul_of_nonneg_right h3 hX0
  have hexp : c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))
      ≤ c * ((m : ℝ) * ((r : ℝ) * Real.logb 2 d) / Real.sqrt (Real.logb 2 (2 + (m : ℝ)))) := by
    rw [mul_div_assoc c]
    exact mul_le_mul_of_nonneg_left ((h1.trans h2).trans h4) hc.le
  have heq : c * (m : ℝ) * (r * Real.logb 2 d) / Real.sqrt (Real.logb 2 (2 + (m : ℝ)))
      = c * ((m : ℝ) * ((r : ℝ) * Real.logb 2 d) / Real.sqrt (Real.logb 2 (2 + (m : ℝ)))) := by
    ring
  unfold TsqU
  rw [heq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

end RingCSP.Chrom
