module

public import RingCSP.Cont.YStepPolyT
public import RingCSP.Cont.TMStepPolyT
public import RingCSP.Cont.TMEvPolyT
public import RingCSP.Cont.EPolyT
public import RingCSP.Cont.KMPoly
public import RingCSP.Cont.IOPolyT

@[expose] public section

namespace RingCSP.Cont.Y

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM RingCSP.Unif Groundwork

theorem yTopM_isPolyT (mode : YMode) (c1 cp x0 : ℕ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (yTopM mode c1 cp x0)) := by
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8⟩ := y_steps_polyT mode
  -- the counting machine (TM04 `count_steps_polyT`, E05 `engM_isPolyT`)
  obtain ⟨hE⟩ := engM_isPolyT c1 cp x0 htab tEvG tEvG_polyT
  have : IsPolyT (engM c1 cp x0 tEvG) := hE
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := count_steps_polyT
  have : IsPolyT (Stepped.mapIn cInst (engM c1 cp x0 tEvG)) := IsPolyT.mapIn hc5
  have : IsPolyT (Stepped.ofFun fun _ : CSt => ([] : List ℕ)) := IsPolyT.ofFun (by fun_prop)
  have : IsPolyT (Stepped.branch (fun s : CSt => if cOK s then Sum.inl s else Sum.inr s)
      (Stepped.mapIn cInst (engM c1 cp x0 tEvG)) (Stepped.ofFun fun _ : CSt => ([] : List ℕ))) :=
    IsPolyT.branch hc4
  have : IsPolyT (countCoreM c1 cp x0) := IsPolyT.foldWhile hc1 hc2 hc6 hc3
  have : IsPolyT (countM c1 cp x0) := by
    unfold countM
    have : IsPolyT (Stepped.ofFun fun p : TC × List ℕ => p.2.take (p.1.1.1 * p.1.1.2.1 + 1)) :=
      IsPolyT.ofFun hc7
    exact IsPolyT.bind
  -- the membership machine (TM04 `mem_steps_polyT`)
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mem_steps_polyT
  have : IsPolyT (Stepped.ofFun fun p : (MQ × ℕ) × ℕ => innerOK (mG p.1.1) (mS p.1.1) p.1.2 p.2) :=
    IsPolyT.ofFun m5
  have hMM : IsPolyT mMatchM :=
    IsPolyT.foldRange m4 (by fun_prop) m6
  have : IsPolyT (Stepped.ofFun fun q : MQ => decide (mS q = ∅)) := IsPolyT.ofFun m2
  have : IsPolyT (Stepped.foldRange (fun q : MQ => (lkX (mG q) (mS q)).card.factorial) mMatchM
      (fun acc _ b => acc || b) (fun _ => false)) :=
    IsPolyT.foldRange m3 (by fun_prop) (by fun_prop)
  have : IsPolyT memHM := by
    unfold memHM
    exact IsPolyT.branch m1
  have hMemIn : IsPolyT yMemM := IsPolyT.mapIn hy7
  -- the body on a container
  have : IsPolyT (Stepped.mapIn (yCtxAt mode) (countM c1 cp x0)) := IsPolyT.mapIn hy4
  have : IsPolyT (Stepped.ofFun fun p : ((YC × List ℕ) × ℕ) × List ℕ =>
      yComb (toVDig p.1.1.1.1.2) mode p.1.1.1.1.1 p.2) := IsPolyT.ofFun hy5
  have : IsPolyT (Stepped.bind (Stepped.mapIn (yCtxAt mode) (countM c1 cp x0))
      (Stepped.ofFun fun p : ((YC × List ℕ) × ℕ) × List ℕ =>
        yComb (toVDig p.1.1.1.1.2) mode p.1.1.1.1.1 p.2)) := IsPolyT.bind
  have hBody : IsPolyT (yBodyM mode c1 cp x0) :=
    IsPolyT.foldRange hy3 hy6 (by fun_prop)
  -- the containers
  have hCore : IsPolyT (contFoldM yMemM (yBodyM mode c1 cp x0)
      (fun acc _ v => yOp mode acc v) (fun _ => none)) :=
    (contFoldM_isPolyT (g := fun acc _ v => yOp mode acc v) (c₀ := fun _ => none)
      yMemM (yBodyM mode c1 cp x0) hy6 (by fun_prop)).some
  have : IsPolyT (yCoreM mode c1 cp x0) := IsPolyT.mapIn hy8
  -- the pad, the core, the decoded input
  have : IsPolyT (Stepped.ofFun fun _ : (ℕ × VDigT) × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  have hPad : IsPolyT yPadLoop := IsPolyT.foldRange hy2 (by fun_prop) (by fun_prop)
  have : IsPolyT (Stepped.bind yPadLoop (yCoreM mode c1 cp x0)) := IsPolyT.bind
  have : IsPolyT (Stepped.mapIn (yDec mode) (Stepped.bind yPadLoop (yCoreM mode c1 cp x0))) :=
    IsPolyT.mapIn hy1
  unfold yTopM
  exact ⟨IsPolyT.mapOut optWord_polyT⟩

end RingCSP.Cont.Y
