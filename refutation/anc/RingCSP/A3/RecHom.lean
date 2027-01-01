module

public import RingCSP.A3.A3Defs
public import RingCSP.Group2.GenfunNat

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

theorem lem_recovery_hom : LemRecoveryHom := by
  intro S s N D f P
  exact ⟨RingCSP.Group2.runSLP_map (truncMap s N D) f P,
    (RingCSP.Group2.map_partitionFn (truncMap s N D) f).symm⟩

end RingCSP.A3
