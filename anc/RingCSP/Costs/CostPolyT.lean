module

public import RingCSP.Costs.CostDefs
public import RingCSP.Costs.PrePolyT
public import RingCSP.Costs.PostPolyT
public import RingCSP.Group3W.OMachinePolyT

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

theorem costM_isPolyT (s k' s₀ : ℕ) : Nonempty (IsPolyT (costM s k' s₀)) := by
  obtain ⟨hW⟩ := RingCSP.Group3W.wdM_isPolyT k' s₀
  have : IsPolyT (RingCSP.Group3W.wdM k' s₀) := hW
  have : IsPolyT (Stepped.mapIn (preC s) (RingCSP.Group3W.wdM k' s₀)) :=
    IsPolyT.mapIn (preC_polyT s)
  have : IsPolyT (Stepped.ofFun (postC s)) := IsPolyT.ofFun (postC_polyT s)
  exact ⟨IsPolyT.bind⟩

end RingCSP.Costs
