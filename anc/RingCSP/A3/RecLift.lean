module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.RecCoeff

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

theorem lem_recovery_lift : LemRecoveryLift := by
  intro s N D hN P e
  rw [(lem_recovery_coeff s N D).2.2 P e]
  have : NeZero (2 ^ N) := ⟨by positivity⟩
  have hN2 : (2:ℤ) ^ N = 2 * 2 ^ (N - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  refine ⟨fun h => ?_, fun h0 h1 => ?_⟩
  · obtain ⟨h1, h2⟩ := abs_lt.mp h
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, Set.mem_Ioc.mpr ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith [hN2]
  · rw [ZMod.val_intCast]
    push_cast
    exact Int.emod_eq_of_lt h0 h1

end RingCSP.A3
