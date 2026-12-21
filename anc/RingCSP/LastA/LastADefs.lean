module

public import RingCSP.SpecLastA

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp

/-- The width bound `λ*` after the balanced grouping of `lem:grouping-balanced`:
`⌈(W + 2ζgP)/K²⌉`, at least `1`. -/
noncomputable def lamB (W P : ℝ) (g K : ℕ) (ζ : ℝ) : ℕ :=
  max 1 ⌈(W + 2 * ζ * g * P) / (K : ℝ) ^ 2⌉₊

/-- The cost bound given by an algorithm of cost `F λ'` at width `λ'` for a merged instance whose
functions cost `tM` (the analogue of `RingCSP.Rcsp.costS` for an abstract factor). -/
def costF (F : ℕ → ℕ) (lam' tM : ℕ) : ℕ := F lam' * (tM + 2) + 2

end RingCSP.LastA
