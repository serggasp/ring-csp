module

public import RingCSP.Main.ToTM
public import RingCSP.Main.ConstArith
public import RingCSP.Front.OutPolyT

@[expose] public section

namespace RingCSP.Main

/-- **K05b.** -/
theorem corMainCount : RingCSPSpec.CorMainCount := by
  intro k hk δ hδ
  have hk1 : 1 ≤ k := by omega
  obtain ⟨s₀, hs₀, hT⟩ := const_time k hk1 δ hδ
  obtain ⟨Γ, i1, i2, i3, i4, M, outΓ, C, D, hinj, hM⟩ :=
    mainM_singleTape k hk1 (fun _ => s₀) (Groundwork.Unary.const s₀) (fun _ => hs₀)
      RingCSPSpec.natWord RingCSP.Front.natWord_polyT
  obtain ⟨c, d, hcd⟩ := hT C D
  exact ⟨Γ, i1, i2, i3, i4, M, outΓ, c, d, hinj, fun F hF =>
    Relation.RelatesWithinSteps.mono (hcd Γ F hF) (hM F hF)⟩

end RingCSP.Main
