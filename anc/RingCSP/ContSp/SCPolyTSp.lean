module

public import RingCSP.ContSp.EngSegPolyT
public import RingCSP.ContSp.KSPolyT
public import RingCSP.ContSp.AppSDefs
public import RingCSP.Cont.SCTopPolyT

@[expose] public section

namespace RingCSP.ContSp

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.SC RingCSP.Unif Groundwork

private theorem SCS4_optMin : PolyT fun p : Option ℕ × Option ℕ => optMin p.1 p.2 := by
  have h : (fun p : Option ℕ × Option ℕ => optMin p.1 p.2) =
      fun p => p.1.elim p.2 (fun x => p.2.elim (some x) (fun y => some (min x y))) := by
    funext p
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> rfl
  rw [h]
  fun_prop

private theorem SCS4_getLastD : PolyT fun l : List (Option ℕ) => l.getLastD none := by
  have : (fun l : List (Option ℕ) => l.getLastD none) = fun l => l.reverse.headD none := by
    funext l
    simp [List.getLastD_eq_getLast?, List.headD_eq_head?_getD, List.head?_reverse]
  rw [this]
  fun_prop

/-- **SC-S4.** -/
theorem scTopSM_isPolyT (c1 cp x0 n0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (RingCSP.ContSp.scTopSM c1 cp x0 n0)) := by
  obtain ⟨hE⟩ := engSegM_isPolyT c1 cp x0 hx htab scEv scEv_polyT
  have : IsPolyT (engSegM c1 cp x0 scEv) := hE
  -- the sparse solver's body (streaming engine)
  have : IsPolyT (Stepped.mapIn (fun s : GSt => scBP (toSC s.1.1) s.1.2 s.2) (engSegM c1 cp x0 scEv)) :=
    IsPolyT.mapIn scBP_polyT
  have : IsPolyT (Stepped.ofFun fun _ : GSt => ([] : List ℕ)) := IsPolyT.ofFun (by fun_prop)
  have hBr : IsPolyT (Stepped.branch
      (fun s : GSt => if scValidP (toSC s.1.1) s.1.2 s.2 then Sum.inl s else Sum.inr s)
      (Stepped.mapIn (fun s : GSt => scBP (toSC s.1.1) s.1.2 s.2) (engSegM c1 cp x0 scEv))
      (Stepped.ofFun fun _ : GSt => ([] : List ℕ))) :=
    IsPolyT.branch bodySel_polyT
  have : IsPolyT (Stepped.mapOut (Stepped.branch
      (fun s : GSt => if scValidP (toSC s.1.1) s.1.2 s.2 then Sum.inl s else Sum.inr s)
      (Stepped.mapIn (fun s : GSt => scBP (toSC s.1.1) s.1.2 s.2) (engSegM c1 cp x0 scEv))
      (Stepped.ofFun fun _ : GSt => ([] : List ℕ))) firstNZ) :=
    IsPolyT.mapOut firstNZ_polyT
  have hgW : PolyT fun p : Option ℕ × GSt × Option ℕ => optMin p.1 p.2.2 :=
    PolyT.comp (g := fun p : Option ℕ × GSt × Option ℕ => (p.1, p.2.2)) SCS4_optMin (by fun_prop)
  have hWhile : IsPolyT (scBodySM c1 cp x0) :=
    IsPolyT.foldWhile bodyStart_polyT bodyNext_polyT hgW (by fun_prop)
  -- the oracle and the container loop (`contFoldSM`)
  have : IsPolyT (Stepped.ofFun memTerm) := IsPolyT.ofFun memTerm_polyT
  have : IsPolyT (Stepped.foldRange (fun q : SCC × List ℕ => 2 ^ (memData q).X.length)
      (Stepped.ofFun memTerm) (fun acc _ t => (acc.1, addT acc.2.1 t.1, addL acc.2.2 t.2))
      (fun q => ((q, [], []) : MemAcc))) :=
    IsPolyT.foldRange memN_polyT memAcc_polyT (by fun_prop)
  have : IsPolyT scMemM := IsPolyT.mapOut memFinal_polyT
  obtain ⟨hCF⟩ := contFoldSM_isPolyT (g := optMin) (c₀ := fun _ => none)
    scMemM (scBodySM c1 cp x0) SCS4_optMin (by fun_prop)
  have : IsPolyT (contFoldSM scMemM (scBodySM c1 cp x0) optMin (fun _ => none)) := hCF
  have : IsPolyT (Stepped.mapIn (fun c : SCC => (c, scKPar c.1))
      (contFoldSM scMemM (scBodySM c1 cp x0) optMin (fun _ => none))) :=
    IsPolyT.mapIn (by have := core_polyT.1; fun_prop)
  -- the small-`n` DP
  have : IsPolyT (Stepped.ofFun fun p : SCC × ℕ => p.1) := IsPolyT.ofFun (by fun_prop)
  have : IsPolyT (Stepped.foldRange scDPN (Stepped.ofFun fun p : SCC × ℕ => p.1)
      (fun tab X c => tab ++ [dpStepP c tab X]) (fun _ => ([] : List (Option ℕ)))) :=
    IsPolyT.foldRange dp_polyT.1 dp_polyT.2 (by fun_prop)
  have hDP : IsPolyT scDPM := IsPolyT.mapOut SCS4_getLastD
  have hCore : IsPolyT (scCoreSM c1 cp x0 n0) := IsPolyT.branch (by fun_prop)
  -- the pad, then the core, then the decoded input
  have : IsPolyT (Stepped.ofFun fun _ : SCT × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  have hPad : IsPolyT padLoop :=
    IsPolyT.foldRange core_polyT.2 (by fun_prop) (by fun_prop)
  have hBind : IsPolyT (Stepped.bind padLoop (scCoreSM c1 cp x0 n0)) := IsPolyT.bind
  have : IsPolyT (Stepped.mapIn decSC (Stepped.bind padLoop (scCoreSM c1 cp x0 n0))) :=
    IsPolyT.mapIn decSC_polyT
  unfold RingCSP.ContSp.scTopSM
  exact ⟨IsPolyT.mapOut optWord_polyT⟩

end RingCSP.ContSp
