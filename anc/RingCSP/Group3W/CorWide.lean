module

public import RingCSP.Group3W.WideRuns
public import RingCSP.Group3W.OMachinePolyT
public import RingCSP.Group3.Bridge
public import RingCSP.Group3.FinalArith

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSPSpecGroup3 RingCSPSpecUniform

/-- **`cor:wide`.** -/
theorem cor_wide : RingCSPSpecGroup3.CorWide := by
  intro k hk c₀ _ δ hδ
  obtain ⟨k', s₀, c₁, e₁, K, hrun⟩ := wdM_runs k (by omega) c₀ δ hδ
  obtain ⟨hP⟩ := wdM_isPolyT k' s₀
  obtain ⟨Γ, i1, i2, i3, i4, M, enc, C, q, hinj, hM⟩ :=
    RingCSP.Group3.stepped_singleTape (wdM k' s₀)
  obtain ⟨c', e', har⟩ := RingCSP.Group3.final_arith C q c₁ e₁ K δ
  refine ⟨Γ, i1, i2, i3, i4, M, enc, c', e', hinj, fun I hI hPI => ?_⟩
  obtain ⟨T, hT, hTle⟩ := hrun I hI hPI.1 hPI.2
  exact Relation.RelatesWithinSteps.mono (har (I.n + I.totalWidth) _ T hTle) (hM _ _ _ _ hT)

end RingCSP.Group3W
