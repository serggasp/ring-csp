module

public import RingCSP.LastA.Params
public import RingCSP.LastA.AchF
public import RingCSP.LastA.PiecesP
public import RingCSP.LastA.AmplifyP
public import RingCSP.LastA.General

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpecLastA

/-- `lem:amplify-pieces` without the hypothesis `PiecesSpecP`: the `c₀` of `lem:pieces`
(`lem_piecesP`) in `lem_amplify_pieces`. -/
theorem lem_amplify_piecesU : LemAmplifyPiecesU := by
  obtain ⟨c₀, hc₀, hP⟩ := lem_piecesP
  refine ⟨c₀, hc₀, fun x0 hx hc => ?_⟩
  obtain ⟨C0, hC0, h⟩ := lem_amplify_pieces c₀ x0 hx hc
  exact ⟨C0, hC0, h hP⟩

/-- The statements of `RingCSPSpecLastA`: `eq:sqrt-params`, `lem:sqrt-params`, `def:achievable` with a
constant factor, `lem:pieces` (`PiecesSpecP` form), `lem:amplify-pieces` (both forms), and
`lem:general` (both forms). -/
theorem lastA_final :
    LemSqrtParams ∧ (∀ c₀ x0 : ℕ, EqSqrtParams c₀ x0) ∧ AchievableFConst ∧ LemPiecesP ∧
      LemAmplifyPieces ∧ LemAmplifyPiecesU ∧ LemGeneralCalls ∧ LemGeneral :=
  ⟨lem_sqrt_params, eq_sqrt_params, achievableF_const, lem_piecesP, lem_amplify_pieces,
    lem_amplify_piecesU, lem_general_calls, lem_general⟩

end RingCSP.LastA
