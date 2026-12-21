module

public import RingCSP.Space.RRun
public import RingCSP.Group2.G2Mono
public import RingCSP.BruteForce

@[expose] public section

namespace RingCSP.Space

open RingCSPSpec RingCSPSpecSpace

/-- Helper: a width `log₂ |D_x|` is nonnegative for a reduced shape. -/
private theorem SpaceRate_width_nonneg (S : Shape) (hS : S.Reduced) (x : Fin S.n) :
    0 ≤ S.width x := by
  unfold Shape.width
  apply Real.logb_nonneg (by norm_num)
  have h2 : 2 ≤ S.dom x := hS.2.2.1 x
  exact_mod_cast (by omega : 1 ≤ S.dom x)

/-- Helper: the total width is nonnegative for a reduced shape. -/
private theorem SpaceRate_totalWidth_nonneg (S : Shape) (hS : S.Reduced) :
    0 ≤ S.totalWidth := by
  unfold Shape.totalWidth Shape.cwidth
  exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun x _ => SpaceRate_width_nonneg S hS x

/-- Helper: the maximal constraint width is nonnegative for a reduced shape. -/
private theorem SpaceRate_maxWidth_nonneg (S : Shape) (hS : S.Reduced) :
    0 ≤ S.maxWidth := by
  unfold Shape.maxWidth
  apply Real.iSup_nonneg
  intro c
  unfold Shape.cwidth
  exact Finset.sum_nonneg fun x _ => SpaceRate_width_nonneg S hS x

theorem spaceRcspRate_of_sqrt (h : SpaceRcspSqrt) : SpaceRcspRate := by
  obtain ⟨c, hc, a, d, A, hA⟩ := h
  refine ⟨c, hc, a, d, A, fun S hS => ?_⟩
  have hL : 0 ≤ S.totalWidth := SpaceRate_totalWidth_nonneg S hS
  have hB : 0 ≤ S.maxWidth := SpaceRate_maxWidth_nonneg S hS
  have hx0 : 0 ≤ S.totalWidth / S.maxWidth := div_nonneg hL hB
  have hx1 : 1 ≤ Real.logb 2 (2 + S.totalWidth / S.maxWidth) := by
    have h : Real.logb 2 2 ≤ Real.logb 2 (2 + S.totalWidth / S.maxWidth) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  have hpow : (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) ^ ((1 : ℝ) / 61) ≤
      Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hpos : 0 < (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) ^ ((1 : ℝ) / 61) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hexp : c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) ≤
      c * S.totalWidth / (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) ^ ((1 : ℝ) / 61) :=
    div_le_div_of_nonneg_left (mul_nonneg hc.le hL) hpos hpow
  exact RComputesWithin.mono (hA S hS) (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
    le_rfl

end RingCSP.Space
