module

public import RingCSP.Circ.ThmA
public import RingCSP.Circ.ThmB
public import RingCSP.Circ.MapHom

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpecCircuits

/-- Paper `thm:circuits`: both parts. -/
theorem thm_circuits : ThmCircuits := ⟨circExact, circApprox⟩

/-! The final theorems have exactly the frozen spec types. -/

example : RingCSPSpecCircuits.CircExact := circExact
example : RingCSPSpecCircuits.CircApprox := circApprox
example : RingCSPSpecCircuits.ThmCircuits := thm_circuits
example : RingCSPSpecCircuits.OfCoordsInj := ofCoordsInj
example : RingCSPSpecCircuits.AmpMap := ampMap

end RingCSP.Circ
