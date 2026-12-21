module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.Mono
public import RingCSP.Rcsp.ThmRcspSqrt
public import RingCSP.Group2.G2Width

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

theorem rem_necessary_upper : RemNecessaryUpper := by
  obtain ⟨c₀, hc₀, A, hA⟩ := RingCSP.Rcsp.thm_rcsp_sqrt
  refine ⟨max c₀ 1, le_max_right _ _, A, fun S hS => ?_⟩
  have hL : 0 ≤ S.totalWidth := RingCSP.Group2.totalWidth_nonneg S
  have hB : 1 ≤ S.maxWidth := RingCSP.Group2.one_le_maxWidth S hS
  set L := S.totalWidth with hLd
  set B := S.maxWidth with hBd
  set c := max c₀ 1 with hcd
  have hc1 : 1 ≤ c := le_max_right _ _
  have hcc₀ : c₀ ≤ c := le_max_left _ _
  have hBpos : 0 < B := by linarith
  have hq : 0 ≤ L / B := div_nonneg hL hBpos.le
  have hlg1 : 1 ≤ Real.logb 2 (2 + L / B) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    linarith
  have hlgpos : 0 < Real.logb 2 (2 + L / B) := by linarith
  have hsq1 : 1 ≤ Real.sqrt (Real.logb 2 (2 + L / B)) := by
    have := Real.sqrt_le_sqrt hlg1
    rwa [Real.sqrt_one] at this
  have hsqpos : 0 < Real.sqrt (Real.logb 2 (2 + L / B)) := by linarith
  have hexp1 : c₀ * L / Real.sqrt (Real.logb 2 (2 + L / B))
      ≤ c * L / Real.sqrt (Real.logb 2 (2 + L / B)) := by
    gcongr
  have hbase : (2 : ℝ) ^ (c₀ * L / Real.sqrt (Real.logb 2 (2 + L / B)))
      ≤ (2 : ℝ) ^ (c * L / Real.sqrt (Real.logb 2 (2 + L / B))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1
  have key : ∀ ε : ℝ, 0 < ε →
      (2 : ℝ) ^ (c * L / Real.sqrt (Real.logb 2 (2 + L / B)))
        ≤ cEps c ε ^ B * (2 : ℝ) ^ (ε * L) := by
    intro ε hε
    have hrw : cEps c ε ^ B * (2 : ℝ) ^ (ε * L)
        = (2 : ℝ) ^ (c * (2 : ℝ) ^ ((c / ε) ^ 2) * B + ε * L) := by
      unfold cEps
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [hrw]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    by_cases hcase : (c / ε) ^ 2 ≤ Real.logb 2 (2 + L / B)
    · have h1 : c / ε ≤ Real.sqrt (Real.logb 2 (2 + L / B)) := by
        have := Real.sqrt_le_sqrt hcase
        rwa [Real.sqrt_sq (div_nonneg (by linarith) hε.le)] at this
      have h2 : c ≤ ε * Real.sqrt (Real.logb 2 (2 + L / B)) := by
        rw [div_le_iff₀ hε] at h1
        linarith
      have h3 : c * L / Real.sqrt (Real.logb 2 (2 + L / B)) ≤ ε * L := by
        rw [div_le_iff₀ hsqpos]
        nlinarith [mul_le_mul_of_nonneg_right h2 hL]
      have h4 : 0 ≤ c * (2 : ℝ) ^ ((c / ε) ^ 2) * B :=
        mul_nonneg (mul_nonneg (by linarith) (by positivity)) hBpos.le
      linarith
    · rw [not_le] at hcase
      have h1 : 2 + L / B < (2 : ℝ) ^ ((c / ε) ^ 2) :=
        (Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)).mp hcase
      have h2 : L < (2 : ℝ) ^ ((c / ε) ^ 2) * B :=
        (div_lt_iff₀ hBpos).mp (by linarith)
      have h3 : c * L / Real.sqrt (Real.logb 2 (2 + L / B)) ≤ c * L :=
        div_le_self (mul_nonneg (by linarith) hL) hsq1
      have h4 : c * L ≤ c * ((2 : ℝ) ^ ((c / ε) ^ 2) * B) :=
        mul_le_mul_of_nonneg_left h2.le (by linarith)
      have h5 : 0 ≤ ε * L := mul_nonneg hε.le hL
      nlinarith
  refine ⟨computesWithin_mono (hA S hS) hbase, fun ε hε _ =>
    computesWithin_mono (hA S hS) (hbase.trans (key ε hε))⟩

end RingCSP.A3
