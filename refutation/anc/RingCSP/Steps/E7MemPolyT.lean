module

public import RingCSP.Cont.TMStepPolyT

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM Groundwork

/-- The membership machine of `prop:linkages` is polynomial-time. -/
theorem memHM_isPolyT : Nonempty (IsPolyT memHM) := by
  obtain ⟨hSel, hEmp, hFac, hCh, hInner, hElig⟩ := mem_steps_polyT
  have : IsPolyT (Stepped.ofFun fun p : (MQ × ℕ) × ℕ => innerOK (mG p.1.1) (mS p.1.1) p.1.2 p.2) :=
    IsPolyT.ofFun hInner
  have hMatch : IsPolyT mMatchM := by
    unfold mMatchM
    exact IsPolyT.foldRange hCh (by fun_prop) hElig
  have : IsPolyT (Stepped.ofFun fun q : MQ => decide (mS q = ∅)) := IsPolyT.ofFun hEmp
  have : IsPolyT (Stepped.foldRange (fun q : MQ => (lkX (mG q) (mS q)).card.factorial) mMatchM
      (fun acc _ b => acc || b) (fun _ => false)) :=
    IsPolyT.foldRange hFac (by fun_prop) (by fun_prop)
  unfold memHM
  exact ⟨IsPolyT.branch hSel⟩

end RingCSP.Steps
