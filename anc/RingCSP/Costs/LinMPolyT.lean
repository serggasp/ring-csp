module

public import RingCSP.Costs.CostDefs
public import RingCSP.Costs.CostPolyT
public import RingCSP.Costs.LinPolyT

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

theorem linM_isPolyT (s k' s₀ : ℕ) : Nonempty (IsPolyT (linM s k' s₀)) := by
  obtain ⟨h⟩ := costM_isPolyT s k' s₀
  have : IsPolyT (costM s k' s₀) := h
  have : IsPolyT (Stepped.mapIn (preA s) (costM s k' s₀)) := IsPolyT.mapIn (preA_polyT s)
  exact ⟨IsPolyT.mapOut postA_polyT⟩

end RingCSP.Costs
