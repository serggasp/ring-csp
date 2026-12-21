module

public import RingCSP.SpecGroup2

@[expose] public section

namespace RingCSP.Group2

/-- `rate L B = L / √(log₂(2 + L/B))`. -/
noncomputable def rate (L B : ℝ) : ℝ := L / Real.sqrt (Real.logb 2 (2 + L / B))

/-- The `ℓ¹` norm of the coefficient vector of an integer polynomial. -/
def l1 {σ : Type} (P : MvPolynomial σ ℤ) : ℤ := ∑ e ∈ P.support, |P.coeff e|

end RingCSP.Group2
