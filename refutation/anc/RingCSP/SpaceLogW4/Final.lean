module

public import RingCSP.SpaceLogW4.MSRow
public import RingCSP.SpaceLogW4.PMRow

/-! # Phase 4 of the space bounds in `log W`: the statements of `RingCSPSpecSpaceLogW4` proved. -/

@[expose] public section

namespace RingCSP.SpaceLogW4

example : RingCSPSpecSpaceLogW4.TabGMaxSatLogW := tabGMaxSatLogW
example : RingCSPSpecSpaceLogW4.TabKPartialMaxSatLogW := tabKPartialMaxSatLogW

end RingCSP.SpaceLogW4
