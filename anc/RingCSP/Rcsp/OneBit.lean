module

public import RingCSP.Rcsp.CrossDefs

@[expose] public section

namespace RingCSP.Rcsp.Cross

theorem onebit (x y u v : Bool) :
    (if x = v ∧ y = u then (1 : ℤ) else 0) = D0 x y u v + D1 x y u v := by
  revert x y u v
  decide

theorem D0_row (x y u v : Bool) : D0 x y u v = ∑ ψ : RL, ψ.val x y * ψ.partner u v := by
  revert x y u v
  decide

theorem D1_row (x y u v : Bool) : D1 x y u v = sgn x y * -(sgn u v) := by
  unfold D1
  ring

theorem D1_col (x y u v : Bool) : D1 x y u v = ∑ ψ : CL, ψ.val x u * ψ.partner y v := by
  revert x y u v
  decide

end RingCSP.Rcsp.Cross
