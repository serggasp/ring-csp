module

public import RingCSP.Rcsp.ThmRcspSqrt
public import RingCSP.Group2.G2Mono
public import RingCSP.Group2.G2WidthSum

@[expose] public section

namespace RingCSP.Group2

theorem cor_tensor : RingCSPSpecGroup2.CorTensor := by
  obtain ⟨c₀, hc₀, A, hA⟩ := RingCSP.Rcsp.thm_rcsp_sqrt
  refine ⟨2 * c₀, by linarith, A, fun S hS hR => ?_⟩
  have hL : S.totalWidth = 2 * RingCSPSpecGroup2.varWidth S :=
    RingCSP.Group2.totalWidth_eq_two_mul_varWidth S hR
  have hB : 1 ≤ S.maxWidth := RingCSP.Group2.one_le_maxWidth S hS
  have hV : 0 ≤ RingCSPSpecGroup2.varWidth S := by
    have := RingCSP.Group2.totalWidth_nonneg S
    linarith
  have hBpos : (0 : ℝ) < S.maxWidth := by linarith
  have hrate := RingCSP.Group2.rate_mul_le (k := 2) (L := RingCSPSpecGroup2.varWidth S)
    (B := S.maxWidth) (by norm_num) hV hBpos
  unfold RingCSP.Group2.rate at hrate
  obtain ⟨hlen, hrun⟩ := hA S hS
  unfold RingCSPSpec.ComputesWithin
  refine ⟨?_, hrun⟩
  have hexp : c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))
      ≤ 2 * c₀ * RingCSPSpecGroup2.varWidth S
        / Real.sqrt (Real.logb 2 (2 + RingCSPSpecGroup2.varWidth S / S.maxWidth)) := by
    rw [hL]
    calc c₀ * (2 * RingCSPSpecGroup2.varWidth S)
          / Real.sqrt (Real.logb 2 (2 + 2 * RingCSPSpecGroup2.varWidth S / S.maxWidth))
        = c₀ * ((2 * RingCSPSpecGroup2.varWidth S)
          / Real.sqrt (Real.logb 2 (2 + 2 * RingCSPSpecGroup2.varWidth S / S.maxWidth))) := by
          ring
      _ ≤ c₀ * (2 * (RingCSPSpecGroup2.varWidth S
          / Real.sqrt (Real.logb 2 (2 + RingCSPSpecGroup2.varWidth S / S.maxWidth)))) :=
          mul_le_mul_of_nonneg_left hrate hc₀.le
      _ = 2 * c₀ * RingCSPSpecGroup2.varWidth S
          / Real.sqrt (Real.logb 2 (2 + RingCSPSpecGroup2.varWidth S / S.maxWidth)) := by
          ring
  calc ((A S).length : ℝ)
      ≤ (2 : ℝ) ^ (c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) :=
        hlen
    _ ≤ (2 : ℝ) ^ (2 * c₀ * RingCSPSpecGroup2.varWidth S
        / Real.sqrt (Real.logb 2 (2 + RingCSPSpecGroup2.varWidth S / S.maxWidth))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

end RingCSP.Group2
