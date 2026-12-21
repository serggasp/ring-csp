module

public import RingCSP.SpaceLogW3.SDom
public import RingCSP.SpaceLogW3.SHitting
public import RingCSP.SpaceLogW3.SSetCover
public import RingCSP.SpaceLogW3.VCRow
public import RingCSP.SpaceLogW3.ISDeg
public import RingCSP.SpaceLogW3.DSDeg
public import RingCSP.SpaceLogW3.CircCsp
public import RingCSP.SpaceLogW3.LecRow

@[expose] public section

namespace RingCSP.SpaceLogW3

/-! The final theorems have exactly the spec types. -/

example : RingCSPSpecSpaceLogW3.CorWideLinLogW := corWideLinLogW
example : RingCSPSpecSpaceLogW3.TabSDomLogW := tabSDomLogW
example : RingCSPSpecSpaceLogW3.TabSHittingLogW := tabSHittingLogW
example : RingCSPSpecSpaceLogW3.TabSSetCoverLogW := tabSSetCoverLogW
example : RingCSPSpecSpaceLogW3.TabFVertexCoverLogW := tabFVertexCoverLogW
example : RingCSPSpecSpaceLogW3.TabFIndSetDegLogW := tabFIndSetDegLogW
example : RingCSPSpecSpaceLogW3.TabFDomSetDegLogW := tabFDomSetDegLogW
example : RingCSPSpecSpaceLogW3.TabFCircuitCspLogW := tabFCircuitCspLogW
example : RingCSPSpecSpaceLogW3.TabFListEdgeColLogW := tabFListEdgeColLogW

end RingCSP.SpaceLogW3
