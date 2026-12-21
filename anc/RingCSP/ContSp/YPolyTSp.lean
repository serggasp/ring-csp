module

public import RingCSP.ContSp.EngSegPolyT
public import RingCSP.ContSp.KSPolyT
public import RingCSP.ContSp.AppSDefs
public import RingCSP.Cont.YTopPolyT

@[expose] public section

namespace RingCSP.ContSp

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM RingCSP.Cont.Y RingCSP.Unif Groundwork

/-- **Y-S2.** -/
theorem yTopSM_isPolyT (mode : YMode) (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (RingCSP.ContSp.yTopSM mode c1 cp x0)) := by
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8⟩ := y_steps_polyT mode
  -- the counting machine (TM04 `count_steps_polyT`, E2 `engSegM_isPolyT`)
  obtain ⟨hE⟩ := engSegM_isPolyT c1 cp x0 hx htab tEvG tEvG_polyT
  have : IsPolyT (engSegM c1 cp x0 tEvG) := hE
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := count_steps_polyT
  have : IsPolyT (Stepped.mapIn cInst (engSegM c1 cp x0 tEvG)) := IsPolyT.mapIn hc5
  have : IsPolyT (Stepped.ofFun fun _ : CSt => ([] : List ℕ)) := IsPolyT.ofFun (by fun_prop)
  have : IsPolyT (Stepped.branch (fun s : CSt => if cOK s then Sum.inl s else Sum.inr s)
      (Stepped.mapIn cInst (engSegM c1 cp x0 tEvG)) (Stepped.ofFun fun _ : CSt => ([] : List ℕ))) :=
    IsPolyT.branch hc4
  have hCore : IsPolyT (countCoreSM c1 cp x0) := by
    unfold countCoreSM
    exact IsPolyT.foldWhile hc1 hc2 hc6 hc3
  have hCM : IsPolyT (countSM c1 cp x0) := by
    unfold countSM
    have : IsPolyT (Stepped.ofFun fun p : TC × List ℕ => p.2.take (p.1.1.1 * p.1.1.2.1 + 1)) :=
      IsPolyT.ofFun hc7
    exact IsPolyT.bind
  -- the membership machine (TM04 `mem_steps_polyT`)
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mem_steps_polyT
  have : IsPolyT (Stepped.ofFun fun p : (MQ × ℕ) × ℕ => innerOK (mG p.1.1) (mS p.1.1) p.1.2 p.2) :=
    IsPolyT.ofFun m5
  have hMM : IsPolyT mMatchM := IsPolyT.foldRange m4 (by fun_prop) m6
  have : IsPolyT (Stepped.ofFun fun q : MQ => decide (mS q = ∅)) := IsPolyT.ofFun m2
  have : IsPolyT (Stepped.foldRange (fun q : MQ => (lkX (mG q) (mS q)).card.factorial) mMatchM
      (fun acc _ b => acc || b) (fun _ => false)) :=
    IsPolyT.foldRange m3 (by fun_prop) (by fun_prop)
  have : IsPolyT memHM := by
    unfold memHM
    exact IsPolyT.branch m1
  have hMemIn : IsPolyT yMemM := IsPolyT.mapIn hy7
  -- the body on a container
  have hBody : IsPolyT (yBodySM mode c1 cp x0) := by
    unfold yBodySM
    have : IsPolyT (Stepped.mapIn (yCtxAt mode) (countSM c1 cp x0)) := IsPolyT.mapIn hy4
    have : IsPolyT (Stepped.ofFun fun p : ((YC × List ℕ) × ℕ) × List ℕ =>
        yComb (toVDig p.1.1.1.1.2) mode p.1.1.1.1.1 p.2) := IsPolyT.ofFun hy5
    have : IsPolyT (Stepped.bind (Stepped.mapIn (yCtxAt mode) (countSM c1 cp x0))
        (Stepped.ofFun fun p : ((YC × List ℕ) × ℕ) × List ℕ =>
          yComb (toVDig p.1.1.1.1.2) mode p.1.1.1.1.1 p.2)) := IsPolyT.bind
    exact IsPolyT.foldRange hy3 hy6 (by fun_prop)
  -- the container loop and the core
  have hYO : PolyT fun p : Option ℕ × Option ℕ => yOp mode p.1 p.2 :=
    PolyT.comp (g := fun p : Option ℕ × Option ℕ => (p.1, 0, p.2)) hy6 (by fun_prop)
  obtain ⟨hCF⟩ := contFoldSM_isPolyT (g := yOp mode) (c₀ := fun _ => none)
    yMemM (yBodySM mode c1 cp x0) hYO (by fun_prop)
  have hCoreY : IsPolyT (yCoreSM mode c1 cp x0) := by
    unfold yCoreSM
    exact IsPolyT.mapIn hy8
  -- the pad, the core, the decoded input
  have : IsPolyT (Stepped.ofFun fun _ : (ℕ × VDigT) × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  have hPad : IsPolyT yPadLoop := IsPolyT.foldRange hy2 (by fun_prop) (by fun_prop)
  have hBind : IsPolyT (Stepped.bind yPadLoop (yCoreSM mode c1 cp x0)) := IsPolyT.bind
  have : IsPolyT (Stepped.mapIn (yDec mode) (Stepped.bind yPadLoop (yCoreSM mode c1 cp x0))) :=
    IsPolyT.mapIn hy1
  unfold yTopSM
  exact ⟨IsPolyT.mapOut optWord_polyT⟩

end RingCSP.ContSp
