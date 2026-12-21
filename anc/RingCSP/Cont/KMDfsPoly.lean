module

public import RingCSP.Cont.KMDefs
public import QueryMachines.Poly

@[expose] public section

namespace RingCSP.Cont

open Groundwork QueryMachines

private theorem KMDfsPoly_step : PolyT dfsStep := by
  refine (show PolyT fun s : DfsSt => if s.2.1.isEmpty = true then
      ((s.1, [], s.2.2.1, none, true) : DfsSt) else
    if s.1.1 ≤ (s.2.1.headD ([], 0)).2 ∨ s.1.2 ≤ (s.2.1.headD ([], 0)).1.length then
      (s.1, s.2.1.tail, s.2.2.1, none, false)
    else (s.1, s.2.1, s.2.2.1, some ((s.2.1.headD ([], 0)).1 ++ [(s.2.1.headD ([], 0)).2]),
      false) by fun_prop).congr ?_
  intro s; unfold dfsStep; rcases s with ⟨a, _ | ⟨⟨S, x⟩, r⟩, b⟩ <;> simp

private theorem KMDfsPoly_resume : PolyT fun p : DfsSt × Bool => dfsResume p.1 p.2 := by
  refine (show PolyT fun p : DfsSt × Bool => if p.1.2.1.isEmpty = true then
      (if p.2 = true then ((p.1.1, [([], 0)], [[]], none, false) : DfsSt)
        else (p.1.1, [], [], none, true)) else
    if p.2 = true then (p.1.1, ((p.1.2.1.headD ([], 0)).1 ++ [(p.1.2.1.headD ([], 0)).2],
        (p.1.2.1.headD ([], 0)).2 + 1) :: ((p.1.2.1.headD ([], 0)).1,
        (p.1.2.1.headD ([], 0)).2 + 1) :: p.1.2.1.tail,
        p.1.2.2.1 ++ [(p.1.2.1.headD ([], 0)).1 ++ [(p.1.2.1.headD ([], 0)).2]], none, false)
    else (p.1.1, ((p.1.2.1.headD ([], 0)).1, (p.1.2.1.headD ([], 0)).2 + 1) :: p.1.2.1.tail,
      p.1.2.2.1, none, false) by fun_prop).congr ?_
  intro p; unfold dfsResume
  rcases p with ⟨⟨a, _ | ⟨⟨S, x⟩, r⟩, b⟩, v⟩ <;> cases v <;> simp

theorem dfsQM_isPolyQ : Nonempty (QueryMachine.IsPolyQ dfsQM) := by
  have hi : PolyT dfsInit := by unfold dfsInit; fun_prop
  have ho : PolyT dfsOut := by unfold dfsOut; fun_prop
  have ha : PolyT dfsAsk := by unfold dfsAsk; fun_prop
  exact ⟨@QueryMachine.IsPolyQ.mk _ _ _ _ _ _ _ _ dfsQM (inferInstanceAs (Enc DfsSt))
    (inferInstanceAs (Carried DfsSt)) hi KMDfsPoly_step ho ha KMDfsPoly_resume⟩

end RingCSP.Cont
