module

public import RingCSP.Par.ParAssembly
public import RingCSP.Par.ConnAssembly
public import RingCSP.Rcsp.ThmRcspSqrt

/-!
# Final: `cor:parity-isolation` and `cor:connected`, conditional on `cor:weighted-rate`

`thm:rcsp-sqrt` is proved (`RingCSP.Rcsp.thm_rcsp_sqrt`); `ThmWeightedRate` is applied once it is
proved.
-/

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

theorem cor_parity_isolation (hW : ThmWeightedRate) : CorParityIsolation :=
  corParityIsolation_of hW RingCSP.Rcsp.thm_rcsp_sqrt

theorem cor_connected (hW : ThmWeightedRate) : CorConnected :=
  corConnected_of (cor_parity_isolation hW)

end RingCSP.Par
