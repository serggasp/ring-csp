module

public import RingCSP.Group3.Runs
public import RingCSP.Group3.MachinePolyT
public import RingCSP.Group3.Bridge
public import RingCSP.Group3.FinalArith

@[expose] public section

namespace RingCSP.Group3

open Groundwork RingCSPSpecGroup3 RingCSPSpecUniform

/-- **`cor:boolean`.** -/
theorem cor_boolean : RingCSPSpecGroup3.CorBoolean := by
  intro r hr d hd δ hδ
  obtain ⟨s₀, c₁, e₁, K, hrun⟩ := g3M_runs r d hr hd δ hδ
  obtain ⟨hP⟩ := g3M_isPolyT (Nat.clog 2 d) r s₀
  obtain ⟨Γ, i1, i2, i3, i4, M, enc, C, q, hinj, hM⟩ := stepped_singleTape (g3M (Nat.clog 2 d) r s₀)
  obtain ⟨c', e', har⟩ := final_arith C q c₁ e₁ K δ
  refine ⟨Γ, i1, i2, i3, i4, M, enc, c', e', hinj, fun I hI hdom hsc => ?_⟩
  obtain ⟨T, hT, hTle⟩ := hrun I hI hdom hsc
  exact Relation.RelatesWithinSteps.mono (har I.n _ T hTle) (hM _ _ _ _ hT)

end RingCSP.Group3
