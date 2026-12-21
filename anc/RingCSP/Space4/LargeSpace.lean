module

public import RingCSP.SpecSpace4
public import RingCSP.Space.SpaceSqrt
public import RingCSP.Space.RRun
public import RingCSP.A3.LargeConstraints
public import RingCSP.A3.LargeWidth
public import RingCSP.A3.LargeArith

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace4

/-- **`cor:large-constraints`** in polynomial space. -/
theorem corLargeConstraintsSpace : CorLargeConstraintsSpace := by
  obtain ⟨c₀, hc₀, a₀, d, A, hA⟩ := RingCSP.Space.spaceRcspSqrt
  refine ⟨c₀ * Real.sqrt 2, mul_pos hc₀ (by positivity), a₀, d, A, ?_⟩
  intro a c ha hc0 hc1 n hn S hS _hSn h2 hL hSc
  have hm : 0 < S.m := hS.1
  have hB1 : 1 ≤ S.maxWidth := RingCSP.A3.one_le_maxWidth_bool h2 hS
  have hBn : S.maxWidth ≤ (n : ℝ) ^ (1 - c) := RingCSP.A3.maxWidth_le_bool h2 hm _ hSc
  have hLtot : S.totalWidth = ((∑ j, (S.scope j).card : ℕ) : ℝ) := RingCSP.A3.totalWidth_bool h2
  have hL0 : 0 ≤ S.totalWidth := by
    rw [hLtot]
    positivity
  have hL' : S.totalWidth ≤ a * n := by
    rw [hLtot]
    exact hL
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hineq := RingCSP.A3.large_arith c₀ a c n S.totalWidth S.maxWidth hc₀ ha hc0 hc1 hN
    (by linarith) hL0 hL' hBn
  have hT := hA S hS
  exact RingCSP.Space.RComputesWithin.mono hT (Real.rpow_le_rpow_of_exponent_le (by norm_num) hineq) le_rfl

end RingCSP.Space4
