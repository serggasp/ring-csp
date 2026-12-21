module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.RecHom
public import RingCSP.A3.RecLift
public import RingCSP.A3.RecCost

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

theorem lem_recovery : LemRecovery :=
  ⟨lem_recovery_hom, lem_recovery_coeff, lem_recovery_lift, lem_recovery_cost⟩

end RingCSP.A3
