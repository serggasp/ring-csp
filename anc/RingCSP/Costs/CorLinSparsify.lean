module

public import RingCSP.Costs.LinRuns
public import RingCSP.Costs.LinMPolyT
public import RingCSP.Group3.Bridge
public import RingCSP.Group3.FinalArith

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpecCosts RingCSPSpecUniform

/-- **`cor:linear-constraints`(a).** -/
theorem cor_linear_sparsify : RingCSPSpecCosts.CorLinearSparsify := by
  intro k hk c₀ _ s _ δ hδ
  obtain ⟨k', s₀, c₁, e₁, K, hrun⟩ := linM_runs k (by omega) c₀ s δ hδ
  obtain ⟨hP⟩ := linM_isPolyT s k' s₀
  obtain ⟨Γ, i1, i2, i3, i4, M, enc, C, q, hinj, hM⟩ :=
    RingCSP.Group3.stepped_singleTape (linM s k' s₀)
  obtain ⟨c', e', har⟩ := RingCSP.Group3.final_arith C q c₁ e₁ K δ
  refine ⟨Γ, i1, i2, i3, i4, M, enc, c', e', hinj, fun I hI hlong => ?_⟩
  obtain ⟨T, hT, hTle⟩ := hrun I hI hlong
  exact Relation.RelatesWithinSteps.mono (har I.n _ T hTle) (hM _ _ _ _ hT)

end RingCSP.Costs
