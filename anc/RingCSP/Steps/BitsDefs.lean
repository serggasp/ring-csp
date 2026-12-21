module

public import RingCSP.SpecSteps

@[expose] public section

namespace RingCSP.Steps

open RingCSP.Rcsp RingCSP.Rcsp.Pc

/-- `Σ_β |coordE_β(q)|`. -/
noncomputable def el1 (E : ℕ) (q : V) : ℚ := ∑ β : Nat.Partition E, |coordE E β q|

end RingCSP.Steps
