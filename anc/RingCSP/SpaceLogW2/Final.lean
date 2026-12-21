module

public import RingCSP.SpaceLogW2.CorValueLogW
public import RingCSP.SpaceLogW2.GenfunMinMax
public import RingCSP.SpaceLogW2.KVertex
public import RingCSP.SpaceLogW2.KHitting
public import RingCSP.SpaceLogW2.KColour
public import RingCSP.SpaceLogW2.GMaxCut
public import RingCSP.SpaceLogW2.GMaxKSat
public import RingCSP.SpaceLogW2.GMax2Csp
public import RingCSP.SpaceLogW2.GBisection

@[expose] public section

namespace RingCSP.SpaceLogW2

open RingCSPSpecSpaceLogW2

/-! The final theorems have exactly the spec types. -/

example : RingCSPSpecSpaceLogW2.CorValueSpaceLogW := corValueSpaceLogW
example : RingCSPSpecSpaceLogW2.ImpliesValueLogW := impliesValueLogW
example : RingCSPSpecSpaceLogW2.CorGenfunMinMaxLogW := corGenfunMinMaxLogW
example : RingCSPSpecSpaceLogW2.TabKVertexLogW := tabKVertexLogW
example : RingCSPSpecSpaceLogW2.TabKHittingLogW := tabKHittingLogW
example : RingCSPSpecSpaceLogW2.TabKMinOnesLogW := tabKMinOnesLogW
example : RingCSPSpecSpaceLogW2.TabKColourLogW := tabKColourLogW
example : RingCSPSpecSpaceLogW2.TabGMaxCutLogW := tabGMaxCutLogW
example : RingCSPSpecSpaceLogW2.TabGMaxKSatLogW := tabGMaxKSatLogW
example : RingCSPSpecSpaceLogW2.TabGMax2CspLogW := tabGMax2CspLogW
example : RingCSPSpecSpaceLogW2.TabGBisectionLogW := tabGBisectionLogW

/-- The earlier space statement of `cor:value`, re-derived. -/
example : RingCSPSpecSpace2.CorValueSpace := impliesValueLogW corValueSpaceLogW

end RingCSP.SpaceLogW2
