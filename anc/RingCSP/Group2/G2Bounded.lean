module

public import RingCSP.Rcsp.ThmRcspSqrt
public import RingCSP.Group2.G2Mono
public import RingCSP.Group2.G2Width

@[expose] public section

namespace RingCSP.Group2

theorem cor_bounded : RingCSPSpecGroup2.CorBounded := by
  obtain ⟨c₀, hc₀, A, hA⟩ := RingCSP.Rcsp.thm_rcsp_sqrt
  refine ⟨c₀, hc₀, A, fun r d hr hd S hS hcard hdom => ?_⟩
  have hm : 0 < S.m := hS.1
  have hBone : 1 ≤ S.maxWidth := RingCSP.Group2.one_le_maxWidth S hS
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hlog : 0 ≤ Real.logb 2 (d : ℝ) := Real.logb_nonneg (by norm_num) hd1
  have hX : ∀ k : Fin S.m, S.cwidth k ≤ (r : ℝ) * Real.logb 2 d := fun k =>
    (RingCSP.Group2.cwidth_le_card_mul_logb S hdom k).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard k) hlog)
  have hBX : S.maxWidth ≤ (r : ℝ) * Real.logb 2 d :=
    RingCSP.Group2.maxWidth_le_of_cwidth_le S hm hX
  have hL0 : 0 ≤ S.totalWidth := RingCSP.Group2.totalWidth_nonneg S
  have hLm : S.totalWidth ≤ (S.m : ℝ) * S.maxWidth :=
    RingCSP.Group2.totalWidth_le_m_mul_maxWidth S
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
  have hexp : c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))
      ≤ c₀ * ((S.m : ℝ) * ((r : ℝ) * Real.logb 2 d) / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ)))) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hc₀.le
  have hpow : (2 : ℝ) ^ (c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)))
      ≤ (2 : ℝ) ^ (c₀ * ((S.m : ℝ) * ((r : ℝ) * Real.logb 2 d) / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ))))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have heq : c₀ * (S.m : ℝ) * (r : ℝ) * Real.logb 2 d / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ)))
      = c₀ * ((S.m : ℝ) * ((r : ℝ) * Real.logb 2 d) / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ)))) := by
    ring
  obtain ⟨hlen, hrun⟩ := hA S hS
  unfold RingCSPSpec.ComputesWithin
  refine ⟨?_, hrun⟩
  rw [heq]
  exact hlen.trans hpow

end RingCSP.Group2
