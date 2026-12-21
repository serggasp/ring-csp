module

public import RingCSP.Main.ToTM
public import RingCSP.Main.UniformRate
public import RingCSP.Front.OutPolyT

@[expose] public section

namespace RingCSP.Main

/-- **K08.** -/
theorem corRatesUniform : RingCSPSpec.CorRatesUniform := by
  intro k hk
  have hk1 : 1 ≤ k := by omega
  obtain ⟨Γ, i1, i2, i3, i4, M, outΓ, C, D, hinj, hM⟩ :=
    mainM_singleTape k hk1 (schU k) (schU_unary k) (schU_ge k) RingCSPSpec.natWord
      RingCSP.Front.natWord_polyT
  obtain ⟨d, hd⟩ := uniform_time k hk1 C D
  refine ⟨Γ, i1, i2, i3, i4, M, outΓ, d, hinj, fun δ hδ => ?_⟩
  obtain ⟨c, hc⟩ := hd δ hδ
  exact ⟨c, fun F hF => Relation.RelatesWithinSteps.mono (hc Γ F hF) (hM F hF)⟩

end RingCSP.Main
