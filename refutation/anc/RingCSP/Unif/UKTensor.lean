module

public import RingCSP.Unif.UKMono
public import RingCSP.Unif.UKSqrt
public import RingCSP.Group2.G2Tensor
public import RingCSP.Group2.G2Mono

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2 RingCSP.Rcsp Groundwork

/-- **K07.** -/
theorem corTensorU : CorTensorU := by
  obtain ⟨c₀, hc₀, e, hU⟩ := thmRcspSqrtU
  refine ⟨2 * c₀, by linarith, e, uniform_mono hU ?_⟩
  intro _ S hS hR
  refine ⟨(), trivial, ?_⟩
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
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

end RingCSP.Unif
