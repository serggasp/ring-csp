module

public import RingCSP.LastA.ParamsA
public import RingCSP.LastA.ParamsE
public import RingCSP.LastA.ParamsG

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp RingCSPSpecLastA

theorem eq_sqrt_params (c₀ x0 : ℕ) : EqSqrtParams c₀ x0 := by
  refine ⟨rfl, fun j => rfl, fun j => rfl, fun j => rfl, fun j => rfl, fun j => rfl, rfl, fun j => ?_⟩
  rfl

theorem lem_sqrt_params : LemSqrtParams := by
  intro c₀ x0 hx hc j
  exact ⟨params_a x0 hx j, params_e c₀ x0 hx hc j, params_g c₀ x0 hx hc j⟩

end RingCSP.LastA
