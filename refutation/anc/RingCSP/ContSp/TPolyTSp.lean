module

public import RingCSP.ContSp.EngSegPolyT
public import RingCSP.ContSp.KSPolyT
public import RingCSP.ContSp.AppSDefs
public import RingCSP.Cont.TMPolyT

@[expose] public section

namespace RingCSP.ContSp

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM RingCSP.Unif Groundwork

private theorem TS4_optMin : PolyT fun p : Option ℕ × Option ℕ => optMin p.1 p.2 := by
  have h : (fun p : Option ℕ × Option ℕ => optMin p.1 p.2) =
      fun p => p.1.elim p.2 (fun x => p.2.elim (some x) (fun y => some (min x y))) := by
    funext p
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> rfl
  rw [h]
  fun_prop

private theorem TS4_optMin3 : PolyT fun p : Option ℕ × ℕ × Option ℕ => optMin p.1 p.2.2 :=
  PolyT.comp (g := fun p : Option ℕ × ℕ × Option ℕ => (p.1, p.2.2)) TS4_optMin (by fun_prop)

/-- **T-S4.** -/
theorem countTopSM_isPolyT (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (RingCSP.ContSp.countTopSM c1 cp x0)) := by
  obtain ⟨hE⟩ := engSegM_isPolyT c1 cp x0 hx htab tEvG tEvG_polyT
  have : IsPolyT (engSegM c1 cp x0 tEvG) := hE
  have : IsPolyT (Stepped.mapIn cInst (engSegM c1 cp x0 tEvG)) :=
    IsPolyT.mapIn count_steps_polyT.2.2.2.2.1
  have : IsPolyT (Stepped.ofFun fun _ : CSt => ([] : List ℕ)) := IsPolyT.ofFun (by fun_prop)
  have : IsPolyT (Stepped.branch
      (fun s : CSt => if cOK s then Sum.inl s else Sum.inr s)
      (Stepped.mapIn cInst (engSegM c1 cp x0 tEvG))
      (Stepped.ofFun fun _ : CSt => ([] : List ℕ))) :=
    IsPolyT.branch count_steps_polyT.2.2.2.1
  have hCore : IsPolyT (countCoreSM c1 cp x0) := by
    unfold countCoreSM
    exact IsPolyT.foldWhile count_steps_polyT.1 count_steps_polyT.2.1
      count_steps_polyT.2.2.2.2.2.1 count_steps_polyT.2.2.1
  have : IsPolyT (Stepped.ofFun fun p : TC × List ℕ => p.2.take (p.1.1.1 * p.1.1.2.1 + 1)) :=
    IsPolyT.ofFun count_steps_polyT.2.2.2.2.2.2
  have hCM : IsPolyT (countSM c1 cp x0) := by
    unfold countSM
    exact IsPolyT.bind
  -- the pad, then the count, then the decoded input and the written output
  have : IsPolyT (Stepped.ofFun fun _ : DigT × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  have hPad : IsPolyT tPadLoop := by
    unfold tPadLoop
    exact IsPolyT.foldRange pad_polyT.1 (by fun_prop) (by fun_prop)
  have hBind : IsPolyT (Stepped.bind tPadLoop (countSM c1 cp x0)) := IsPolyT.bind
  have : IsPolyT (Stepped.mapIn decDig (Stepped.bind tPadLoop (countSM c1 cp x0))) :=
    IsPolyT.mapIn decDig_polyT
  unfold countTopSM
  exact ⟨IsPolyT.mapOut encNats_polyT⟩

/-- **T-S4.** -/
theorem minTopSM_isPolyT (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (RingCSP.ContSp.minTopSM c1 cp x0)) := by
  obtain ⟨hE⟩ := engSegM_isPolyT c1 cp x0 hx htab tEvG tEvG_polyT
  have : IsPolyT (engSegM c1 cp x0 tEvG) := hE
  have : IsPolyT (Stepped.mapIn cInst (engSegM c1 cp x0 tEvG)) :=
    IsPolyT.mapIn count_steps_polyT.2.2.2.2.1
  have : IsPolyT (Stepped.ofFun fun _ : CSt => ([] : List ℕ)) := IsPolyT.ofFun (by fun_prop)
  have : IsPolyT (Stepped.branch
      (fun s : CSt => if cOK s then Sum.inl s else Sum.inr s)
      (Stepped.mapIn cInst (engSegM c1 cp x0 tEvG))
      (Stepped.ofFun fun _ : CSt => ([] : List ℕ))) :=
    IsPolyT.branch count_steps_polyT.2.2.2.1
  have hCore : IsPolyT (countCoreSM c1 cp x0) := by
    unfold countCoreSM
    exact IsPolyT.foldWhile count_steps_polyT.1 count_steps_polyT.2.1
      count_steps_polyT.2.2.2.2.2.1 count_steps_polyT.2.2.1
  have : IsPolyT (Stepped.ofFun fun p : TC × List ℕ => p.2.take (p.1.1.1 * p.1.1.2.1 + 1)) :=
    IsPolyT.ofFun count_steps_polyT.2.2.2.2.2.2
  have hCM : IsPolyT (countSM c1 cp x0) := by
    unfold countSM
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
  have : IsPolyT (Stepped.mapOut (countSM c1 cp x0) firstNZ) := IsPolyT.mapOut firstNZ_polyT
  have : IsPolyT (Stepped.mapIn restrictCtx (Stepped.mapOut (countSM c1 cp x0) firstNZ)) :=
    IsPolyT.mapIn body_steps_polyT.1
  have hBody : IsPolyT (tBodySM c1 cp x0) := by
    unfold tBodySM
    exact IsPolyT.foldRange body_steps_polyT.2.1 body_steps_polyT.2.2 (by fun_prop)
  -- the container loop and the minimisation core
  obtain ⟨hCF⟩ := contFoldSM_isPolyT (g := optMin) (c₀ := fun _ => none)
    memHM (tBodySM c1 cp x0) TS4_optMin (by fun_prop)
  have hMin : IsPolyT (minCoreSM c1 cp x0) := by
    unfold minCoreSM
    exact IsPolyT.mapIn (by have := pad_polyT.2; fun_prop)
  -- the pad, then the core, then the decoded input and the written output
  have : IsPolyT (Stepped.ofFun fun _ : DigT × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  have hPad : IsPolyT tPadLoop := by
    unfold tPadLoop
    exact IsPolyT.foldRange pad_polyT.1 (by fun_prop) (by fun_prop)
  have hBind : IsPolyT (Stepped.bind tPadLoop (minCoreSM c1 cp x0)) := IsPolyT.bind
  have : IsPolyT (Stepped.mapIn decDig (Stepped.bind tPadLoop (minCoreSM c1 cp x0))) :=
    IsPolyT.mapIn decDig_polyT
  unfold minTopSM
  exact ⟨IsPolyT.mapOut optWord_polyT⟩

end RingCSP.ContSp
