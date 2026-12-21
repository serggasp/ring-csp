module

public import Mathlib
public import RingCSP.Spec
public import RingCSP.BruteForce

@[expose] public section

namespace RingCSP.Space

open RingCSPSpec

/-- For a reduced shape the total width is at least `1`. -/
theorem SqrtArith_L_ge_one (S : Shape) (hS : S.Reduced) : 1 ≤ S.totalWidth := by
  have := RingCSP.m_le_totalWidth hS
  have h1 : (1 : ℝ) ≤ S.m := by exact_mod_cast hS.1
  linarith

/-- For a reduced shape every constraint has width at least `1`. -/
theorem SqrtArith_cwidth_ge_one (S : Shape) (hS : S.Reduced) (c : Fin S.m) : 1 ≤ S.cwidth c := by
  obtain ⟨x, hx⟩ := hS.2.1 c
  exact (RingCSP.one_le_width (hS.2.2.1 x)).trans
    (Finset.single_le_sum (fun y _ => RingCSP.width_nonneg y) hx)

/-- For a reduced shape the largest constraint width is at least `1`. -/
theorem SqrtArith_maxWidth_ge_one (S : Shape) (hS : S.Reduced) : 1 ≤ S.maxWidth :=
  (SqrtArith_cwidth_ge_one S hS ⟨0, hS.1⟩).trans (le_ciSup (Finite.bddAbove_range _) _)

/-- For a reduced shape, `2 · 2^{cL/√log₂(2+L/B)} ≤ 2^{(c+2)L/√log₂(2+L/B)}`. -/
theorem two_mul_sqrtBound_le (c : ℝ) (hc : 0 < c) (S : Shape) (hS : S.Reduced) :
    2 * (2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) ≤
      (2 : ℝ) ^ ((c + 2) * S.totalWidth /
        Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) := by
  have hL1 : 1 ≤ S.totalWidth := SqrtArith_L_ge_one S hS
  have hB1 : 1 ≤ S.maxWidth := SqrtArith_maxWidth_ge_one S hS
  have hLB : 0 ≤ S.totalWidth / S.maxWidth := div_nonneg (by linarith) (by linarith)
  have hLB' : S.totalWidth / S.maxWidth ≤ S.totalWidth := div_le_self (by linarith) hB1
  have hy : 1 < 2 + S.totalWidth / S.maxWidth := by linarith
  have hT_pos : 0 < Real.logb 2 (2 + S.totalWidth / S.maxWidth) :=
    Real.logb_pos (by norm_num) hy
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogy : Real.log (2 + S.totalWidth / S.maxWidth) ≤ 1 + S.totalWidth := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 + S.totalWidth / S.maxWidth)
    linarith
  have hT_le : Real.logb 2 (2 + S.totalWidth / S.maxWidth) ≤ 4 * S.totalWidth ^ 2 := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  set T := Real.logb 2 (2 + S.totalWidth / S.maxWidth) with hTdef
  set L := S.totalWidth with hLdef
  have hs_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hs_le : Real.sqrt T ≤ 2 * L :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have key : 1 ≤ 2 * L / Real.sqrt T := by
    rw [le_div_iff₀ hs_pos]
    linarith
  have hexp : (c + 2) * L / Real.sqrt T = c * L / Real.sqrt T + 2 * L / Real.sqrt T := by
    ring
  calc 2 * (2 : ℝ) ^ (c * L / Real.sqrt T)
      = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (c * L / Real.sqrt T) := by rw [Real.rpow_one]
    _ = (2 : ℝ) ^ (1 + c * L / Real.sqrt T) := by
        rw [← Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ) ^ ((c + 2) * L / Real.sqrt T) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [hexp]
        linarith

end RingCSP.Space
