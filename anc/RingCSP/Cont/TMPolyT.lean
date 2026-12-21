module

public import RingCSP.Cont.TMDefs
public import RingCSP.Cont.TMStepPolyT
public import RingCSP.Cont.TMEvPolyT
public import RingCSP.Cont.EPolyT
public import RingCSP.Cont.KMPoly
public import RingCSP.Cont.IOPolyT
public import RingCSP.Cont.EExtract

@[expose] public section

namespace RingCSP.Cont.TM

open Finset RingCSPSpecCont RingCSP.Cont Groundwork RingCSP.Unif

private theorem TMTop_optMin : PolyT fun p : Option ℕ × Option ℕ => optMin p.1 p.2 := by
  have h : (fun p : Option ℕ × Option ℕ => optMin p.1 p.2) =
      fun p => p.1.elim p.2 (fun x => p.2.elim (some x) (fun y => some (min x y))) := by
    funext p
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> rfl
  rw [h]
  fun_prop

private theorem TMTop_optMin3 : PolyT fun p : Option ℕ × ℕ × Option ℕ => optMin p.1 p.2.2 :=
  PolyT.comp (g := fun p : Option ℕ × ℕ × Option ℕ => (p.1, p.2.2)) TMTop_optMin (by fun_prop)

theorem countTopM_isPolyT (c1 cp x0 : ℕ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (countTopM c1 cp x0)) := by
  obtain ⟨hE⟩ := engM_isPolyT c1 cp x0 htab tEvG tEvG_polyT
  have : IsPolyT (engM c1 cp x0 tEvG) := hE
  have : IsPolyT (Stepped.mapIn cInst (engM c1 cp x0 tEvG)) :=
    IsPolyT.mapIn count_steps_polyT.2.2.2.2.1
  have : IsPolyT (Stepped.ofFun fun _ : CSt => ([] : List ℕ)) := IsPolyT.ofFun (by fun_prop)
  have : IsPolyT (Stepped.branch
      (fun s : CSt => if cOK s then Sum.inl s else Sum.inr s)
      (Stepped.mapIn cInst (engM c1 cp x0 tEvG))
      (Stepped.ofFun fun _ : CSt => ([] : List ℕ))) :=
    IsPolyT.branch count_steps_polyT.2.2.2.1
  have hCore : IsPolyT (countCoreM c1 cp x0) := by
    unfold countCoreM
    exact IsPolyT.foldWhile count_steps_polyT.1 count_steps_polyT.2.1
      count_steps_polyT.2.2.2.2.2.1 count_steps_polyT.2.2.1
  have : IsPolyT (Stepped.ofFun fun p : TC × List ℕ => p.2.take (p.1.1.1 * p.1.1.2.1 + 1)) :=
    IsPolyT.ofFun count_steps_polyT.2.2.2.2.2.2
  have hCM : IsPolyT (countM c1 cp x0) := by
    unfold countM
    exact IsPolyT.bind
  -- the pad, then the count, then the decoded input and the written output
  have : IsPolyT (Stepped.ofFun fun _ : DigT × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  have hPad : IsPolyT tPadLoop := by
    unfold tPadLoop
    exact IsPolyT.foldRange pad_polyT.1 (by fun_prop) (by fun_prop)
  have hBind : IsPolyT (Stepped.bind tPadLoop (countM c1 cp x0)) := IsPolyT.bind
  have : IsPolyT (Stepped.mapIn decDig (Stepped.bind tPadLoop (countM c1 cp x0))) :=
    IsPolyT.mapIn decDig_polyT
  unfold countTopM
  exact ⟨IsPolyT.mapOut encNats_polyT⟩

theorem minTopM_isPolyT (c1 cp x0 : ℕ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (minTopM c1 cp x0)) := by
  obtain ⟨hE⟩ := engM_isPolyT c1 cp x0 htab tEvG tEvG_polyT
  have : IsPolyT (engM c1 cp x0 tEvG) := hE
  have : IsPolyT (Stepped.mapIn cInst (engM c1 cp x0 tEvG)) :=
    IsPolyT.mapIn count_steps_polyT.2.2.2.2.1
  have : IsPolyT (Stepped.ofFun fun _ : CSt => ([] : List ℕ)) := IsPolyT.ofFun (by fun_prop)
  have : IsPolyT (Stepped.branch
      (fun s : CSt => if cOK s then Sum.inl s else Sum.inr s)
      (Stepped.mapIn cInst (engM c1 cp x0 tEvG))
      (Stepped.ofFun fun _ : CSt => ([] : List ℕ))) :=
    IsPolyT.branch count_steps_polyT.2.2.2.1
  have hCore : IsPolyT (countCoreM c1 cp x0) := by
    unfold countCoreM
    exact IsPolyT.foldWhile count_steps_polyT.1 count_steps_polyT.2.1
      count_steps_polyT.2.2.2.2.2.1 count_steps_polyT.2.2.1
  have : IsPolyT (Stepped.ofFun fun p : TC × List ℕ => p.2.take (p.1.1.1 * p.1.1.2.1 + 1)) :=
    IsPolyT.ofFun count_steps_polyT.2.2.2.2.2.2
  have hCM : IsPolyT (countM c1 cp x0) := by
    unfold countM
    exact IsPolyT.bind
  -- the membership machine
  obtain ⟨hSel, hEmp, hFac, hCh, hInner, hElig⟩ := mem_steps_polyT
  have : IsPolyT (Stepped.ofFun fun p : (MQ × ℕ) × ℕ => innerOK (mG p.1.1) (mS p.1.1) p.1.2 p.2) :=
    IsPolyT.ofFun hInner
  have hMatch : IsPolyT mMatchM := by
    unfold mMatchM
    exact IsPolyT.foldRange hCh (by fun_prop) hElig
  have : IsPolyT (Stepped.ofFun fun q : MQ => decide (mS q = ∅)) := IsPolyT.ofFun hEmp
  have hMem : IsPolyT memHM := by
    unfold memHM
    have : IsPolyT (Stepped.foldRange (fun q : MQ => (lkX (mG q) (mS q)).card.factorial) mMatchM
        (fun acc _ b => acc || b) (fun _ => false)) :=
      IsPolyT.foldRange hFac (by fun_prop) (by fun_prop)
    exact IsPolyT.branch hSel
  -- the body on a container
  have : IsPolyT (Stepped.mapOut (countM c1 cp x0) firstNZ) := IsPolyT.mapOut firstNZ_polyT
  have : IsPolyT (Stepped.mapIn restrictCtx (Stepped.mapOut (countM c1 cp x0) firstNZ)) :=
    IsPolyT.mapIn body_steps_polyT.1
  have hBody : IsPolyT (bodyM c1 cp x0) := by
    unfold bodyM
    exact IsPolyT.foldRange body_steps_polyT.2.1 body_steps_polyT.2.2 (by fun_prop)
  -- the container loop and the minimisation core
  obtain ⟨hCF⟩ := contFoldM_isPolyT (g := fun acc _ v => optMin acc v) (c₀ := fun _ => none)
    memHM (bodyM c1 cp x0) TMTop_optMin3 (by fun_prop)
  have : IsPolyT (contFoldM memHM (bodyM c1 cp x0) (fun acc _ v => optMin acc v) (fun _ => none)) :=
    hCF
  have hMin : IsPolyT (minCoreM c1 cp x0) := by
    unfold minCoreM
    exact IsPolyT.mapIn (by have := pad_polyT.2; fun_prop)
  -- the pad, then the core, then the decoded input and the written output
  have : IsPolyT (Stepped.ofFun fun _ : DigT × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  have hPad : IsPolyT tPadLoop := by
    unfold tPadLoop
    exact IsPolyT.foldRange pad_polyT.1 (by fun_prop) (by fun_prop)
  have hBind : IsPolyT (Stepped.bind tPadLoop (minCoreM c1 cp x0)) := IsPolyT.bind
  have : IsPolyT (Stepped.mapIn decDig (Stepped.bind tPadLoop (minCoreM c1 cp x0))) :=
    IsPolyT.mapIn decDig_polyT
  unfold minTopM
  exact ⟨IsPolyT.mapOut optWord_polyT⟩

end RingCSP.Cont.TM
