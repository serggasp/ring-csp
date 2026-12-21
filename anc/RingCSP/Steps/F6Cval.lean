module

public import RingCSP.Steps.HamDefs
public import RingCSP.Cont.TTriples

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM

theorem cval_local (G : Digraph) (r : List ℕ) (h : ℕ) (φ φ' : ℕ → ℕ)
    (hφ : ∀ x ∈ tScope G r h, φ x = φ' x) : cval G r φ h = cval G r φ' h :=
  RingCSP.Cont.cval_congr G r φ φ' h hφ

theorem tEv_map (G : Digraph) (r : List ℕ) (h : ℕ) (φ : ℕ → ℕ) :
    tEv G r h ((tScope G r h).map φ) = cval G r φ h :=
  RingCSP.Cont.tEv_scope G r φ h

end RingCSP.Steps
