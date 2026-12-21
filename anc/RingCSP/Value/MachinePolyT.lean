module

public import RingCSP.Value.PrepPolyT
public import RingCSP.Value.SlpPolyT
public import RingCSP.Unif.UPIsPolyT
public import ToTuring.Poly.Comb

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

private theorem MachinePolyT_singleton : PolyT fun b : Bool => [b] :=
  PolyT.cons' (PolyT.id' (α := Bool)) (PolyT.const ([] : List Bool))

/-- **V13.** -/
theorem vM_isPolyT (c1 cp x0 : ℕ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (vM c1 cp x0)) := by
  obtain ⟨hU⟩ := UM_isPolyT c1 cp x0 htab
  obtain ⟨hS⟩ := slpM_isPolyT
  have : IsPolyT (UM c1 cp x0) := hU
  have : IsPolyT slpM := hS
  have : IsPolyT (Stepped.mapIn vWord (UM c1 cp x0)) := IsPolyT.mapIn vWord_polyT
  have : IsPolyT (vCore c1 cp x0) := by
    unfold vCore
    exact IsPolyT.bind
  have : IsPolyT (Stepped.ofFun (id : Bool → Bool)) := IsPolyT.ofFun PolyT.id'
  have : IsPolyT (Stepped.branch vSel (Stepped.ofFun (id : Bool → Bool)) (vCore c1 cp x0)) :=
    IsPolyT.branch vSel_polyT
  unfold vM
  exact ⟨IsPolyT.mapOut MachinePolyT_singleton⟩

end RingCSP.Value
