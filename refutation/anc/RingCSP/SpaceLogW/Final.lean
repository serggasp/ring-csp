module

public import RingCSP.SpaceLogW.LemSpaceW
public import RingCSP.SpaceLogW.GalExists
public import RingCSP.SpaceLogW.Kron
public import RingCSP.SpaceLogW.KronOne
public import RingCSP.SpaceLogW.LinRateLogW
public import RingCSP.SpaceLogW.LinSparseLogW
public import RingCSP.SpaceLogW.ParLogW
public import RingCSP.SpaceLogW.ConnLogW
public import RingCSP.SpaceLogW.GenfunCostsLogW
public import RingCSP.SpaceLogW.ThmSetCoverLogW
public import RingCSP.Space2.ThmWRSpace
public import RingCSP.Space.SpaceSqrt

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpaceLogW

/-- `cor:parity-isolation` in space `poly(n, log W)`. -/
theorem corParityIsolationLogW : CorParityIsolationLogW :=
  corParityIsolationLogW_of RingCSP.Space2.thmWeightedRateSpace RingCSP.Space.spaceRcspSqrt

/-- The connected row of `tab:further` in space `poly(n, log W)`. -/
theorem corConnectedLogW : CorConnectedLogW := corConnectedLogW_of corParityIsolationLogW

/-! The final theorems have exactly the spec types. -/

example : RingCSPSpecSpaceLogW.LemSpaceW := lemSpaceW
example : RingCSPSpecSpaceLogW.ExistsGaloisModulus := existsGaloisModulus
example : RingCSPSpecSpaceLogW.KronSubst := kronSubst
example : RingCSPSpecSpaceLogW.KronOneAtATime := kronOneAtATime
example : RingCSPSpecSpaceLogW.CorLinearRateLogW := corLinearRateLogW
example : RingCSPSpecSpaceLogW.CorLinearSparseLogW := corLinearSparseLogW
example : RingCSPSpecSpaceLogW.CorParityIsolationLogW := corParityIsolationLogW
example : RingCSPSpecSpaceLogW.CorConnectedLogW := corConnectedLogW
example : RingCSPSpecSpaceLogW.CorGenfunCostsLogW := corGenfunCostsLogW
example : RingCSPSpecSpaceLogW.ThmSetCoverSpaceLogW := thmSetCoverSpaceLogW
example : RingCSPSpecSpaceLogW.ImpliesSetCoverLogW := impliesSetCoverLogW

/-- The earlier space statement of `thm:setcover`, re-derived. -/
example : RingCSPSpecSpace2.ThmSetCoverSpace := impliesSetCoverLogW thmSetCoverSpaceLogW

end RingCSP.SpaceLogW
