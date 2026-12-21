module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.Mono
public import RingCSP.A3.LargeWidth
public import RingCSP.A3.LargeArith
public import RingCSP.Rcsp.ThmRcspSqrt

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

theorem cor_large_constraints : CorLargeConstraints := by
  obtain ⟨c₀, hc₀, A, hA⟩ := RingCSP.Rcsp.thm_rcsp_sqrt
  refine ⟨c₀ * Real.sqrt 2, by positivity, A, ?_⟩
  intro a c ha hc0 hc1 n hn S hS _hSn h2 hL hSc
  have hm : 0 < S.m := hS.1
  have hB1 : 1 ≤ S.maxWidth := one_le_maxWidth_bool h2 hS
  have hBn : S.maxWidth ≤ (n : ℝ) ^ (1 - c) := maxWidth_le_bool h2 hm _ hSc
  have hLtot : S.totalWidth = ((∑ j, (S.scope j).card : ℕ) : ℝ) := totalWidth_bool h2
  have hL0 : 0 ≤ S.totalWidth := by
    rw [hLtot]
    positivity
  have hL' : S.totalWidth ≤ a * n := by
    rw [hLtot]
    exact hL
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hineq := large_arith c₀ a c n S.totalWidth S.maxWidth hc₀ ha hc0 hc1 hN
    (by linarith) hL0 hL' hBn
  have hT := hA S hS
  refine computesWithin_mono hT ?_
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hineq

end RingCSP.A3
