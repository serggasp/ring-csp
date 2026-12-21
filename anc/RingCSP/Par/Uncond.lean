module

public import RingCSP.Par.Final
public import RingCSP.WR.ThmWeightedRate

/-!
# `cor:parity-isolation` and `cor:connected`, unconditional

`RingCSP.Par.Final` proves both from `ThmWeightedRate`; `RingCSP.WR.thm_weighted_rate` proves it.
-/

@[expose] public section

namespace RingCSP.Par

open RingCSPSpecParity

theorem cor_parity_isolation' : CorParityIsolation :=
  cor_parity_isolation RingCSP.WR.thm_weighted_rate

theorem cor_connected' : CorConnected :=
  cor_connected RingCSP.WR.thm_weighted_rate

end RingCSP.Par
