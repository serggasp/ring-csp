module

public import StepMachineStatements

@[expose] public section

namespace RingCSP.ContSp

open Groundwork

/-- The while loop with a machine body: `inl t'` = go on from `t'`, `inr c` = stop with `c`. -/
def whileM {τ γ : Type} [HasSize γ] (M : Stepped τ (τ ⊕ γ)) : Stepped τ γ where
  σ := M.σ ⊕ γ
  init t := .inl (M.init t)
  step s := match s with
    | .inl m => match M.out m with
      | some (.inl t) => .inl (M.init t)
      | some (.inr c) => .inr c
      | none => .inl (M.step m)
    | .inr c => .inr c
  out s := match s with
    | .inl _ => none
    | .inr c => some c

end RingCSP.ContSp
