module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.SqBoundH
public import RingCSP.A3.SqRateH

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open RingCSP.Rcsp RingCSP.Rcsp.Pc

theorem sum_kPc_le_rate : ∃ D : ℝ, 0 < D ∧ ∀ lam : ℕ, 1 ≤ lam →
    ((∑ θ ∈ Finset.range (4 * hch lam + 1), kPc lam θ : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (Real.sqrt 2 * lam + D * phiA3 lam) := by
  obtain ⟨D, hD, hb⟩ := sos_bound_rate
  exact ⟨D, hD, fun lam hlam => (sum_kPc_le_bound lam hlam).trans (hb lam hlam)⟩

end RingCSP.A3
