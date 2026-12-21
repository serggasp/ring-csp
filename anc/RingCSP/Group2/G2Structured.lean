module

public import RingCSP.Rcsp.ThmRcspSqrt
public import RingCSP.Group2.G2Mono
public import RingCSP.Group2.MpsReduced
public import RingCSP.Group2.MpsWidth
public import RingCSP.Group2.MpsRun
public import RingCSP.Group2.MpsSum
public import RingCSP.Group2.MpsReindex

@[expose] public section

namespace RingCSP.Group2

open RingCSPSpec RingCSPSpecGroup2 Mps

theorem structured_arith {c₀ Lp Bp L lp ld : ℝ} (hc₀ : 0 < c₀) (hLp : 0 ≤ Lp) (hBp : 1 ≤ Bp)
    (hLpL : Lp ≤ 3 * L * lp) (hBpd : Bp ≤ ld) (hL : 0 ≤ L) (hlp : 1 ≤ lp) :
    (2 : ℝ) ^ (c₀ * Lp / Real.sqrt (Real.logb 2 (2 + Lp / Bp))) ≤
      (2 : ℝ) ^ (3 * c₀ * L * lp / Real.sqrt (Real.logb 2 (2 + L * lp / ld))) := by
  have hBp0 : 0 < Bp := by linarith
  have hld : 0 < ld := by linarith
  have hΛ : 0 ≤ L * lp := mul_nonneg hL (by linarith)
  have h3L : 0 ≤ 3 * L * lp := mul_nonneg (mul_nonneg (by norm_num) hL) (by linarith)
  have h1 : rate Lp Bp ≤ rate (3 * L * lp) Bp := rate_mono_L hLp hLpL hBp0
  have h2 : rate (3 * L * lp) Bp ≤ rate (3 * L * lp) ld := rate_mono_B h3L hBp0 hBpd
  have h3 : rate (3 * L * lp) ld ≤ 3 * rate (L * lp) ld := by
    have e : 3 * L * lp = 3 * (L * lp) := by ring
    rw [e]
    exact rate_mul_le (by norm_num) hΛ hld
  have hrate : rate Lp Bp ≤ 3 * rate (L * lp) ld := (h1.trans h2).trans h3
  have e1 : c₀ * Lp / Real.sqrt (Real.logb 2 (2 + Lp / Bp)) = c₀ * rate Lp Bp := by
    unfold rate; ring
  have e2 : 3 * c₀ * L * lp / Real.sqrt (Real.logb 2 (2 + L * lp / ld))
      = c₀ * (3 * rate (L * lp) ld) := by
    unfold rate; ring
  have hexp : c₀ * Lp / Real.sqrt (Real.logb 2 (2 + Lp / Bp)) ≤
      3 * c₀ * L * lp / Real.sqrt (Real.logb 2 (2 + L * lp / ld)) := by
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hrate hc₀.le
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

theorem cor_structured : CorStructured := by
  obtain ⟨c₀, hc₀, A₀, hA⟩ := RingCSP.Rcsp.thm_rcsp_sqrt
  refine ⟨3 * c₀, by positivity, algP A₀, fun M d hp2 hd2 hS hd => ?_⟩
  have hp : 0 < M.p := by omega
  have hAM : algP A₀ M = (A₀ (plusShape M hp)).map (transl M hp) := by simp [algP, hp]
  have hR := plusShape_reduced M hp hp2 hS
  obtain ⟨hlen, hrun⟩ := hA _ hR
  refine ⟨?_, fun R _ h => ?_⟩
  · rw [hAM, List.length_map]
    refine hlen.trans (structured_arith hc₀ (totalWidth_nonneg _) (one_le_maxWidth _ hR)
      (totalWidth_plusShape_le M hp hp2 hS) (maxWidth_plusShape_le M hp hS hd2 hd)
      (totalWidth_nonneg _) ?_)
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hp)]
    norm_num
    exact_mod_cast hp2
  · rw [hAM, runO_map_transl, hrun, partitionFn_plusShape_eq_sum, sum_qOf_eq]

end RingCSP.Group2
