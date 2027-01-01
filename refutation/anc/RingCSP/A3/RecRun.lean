module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.RecHom
public import RingCSP.A3.RecLift

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

theorem lem_recovery_run : LemRecoveryRun := by
  intro S s N D f P V hN hV e he
  refine ⟨truncMap s N D V, ?_, ((lem_recovery_lift s N D hN V e).1 he)⟩
  rw [(lem_recovery_hom S s N D f P).1, List.getLast?_map, hV]
  rfl

end RingCSP.A3
