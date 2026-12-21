module

public import RingCSP.Space.SpaceSqrt
public import RingCSP.Space.SpaceEps
public import RingCSP.Space.SpaceRate

@[expose] public section

namespace RingCSP.Space

open RingCSPSpecSpace

/-- **`rem:space`/`prop:space` for `thm:rcsp`** (fixed `ε`). -/
theorem spaceRcsp : SpaceRcsp := spaceRcsp_of_sqrt spaceRcspSqrt

/-- **`rem:space`/`prop:space` for `prop:rcsp-rate`.** -/
theorem spaceRcspRate : SpaceRcspRate := spaceRcspRate_of_sqrt spaceRcspSqrt

end RingCSP.Space
