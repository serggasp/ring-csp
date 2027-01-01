module

public import RingCSP.WFree.WTPolyT
public import RingCSP.ContSp.YPolyTSp

@[expose] public section

namespace RingCSP.WFree

open Finset Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont
  RingCSP.ContSp RingCSP.Cont.TM RingCSP.Cont.Y

/-- `cInstW` is `cInst` with the pad cut removed (the fourth component is `[]`). -/
private theorem Y3_cInstW_polyT : PolyT cInstW := by
  have hI := count_steps_polyT.2.2.2.2.1
  have h : PolyT fun s : CSt => ((cInst s).1, (cInst s).2.1, (cInst s).2.2.1, ([] : List Unit)) := by
    fun_prop
  refine h.congr fun s => ?_
  unfold cInstW cInst tBCspW tBCspP
  split_ifs <;> rfl

/-- The guard `cOK`, as a Boolean. -/
private theorem Y3_cOK_polyT : PolyT fun s : CSt => decide (cOK s = true) := by
  have h : PolyT fun s : CSt => (if cOK s then Sum.inl s else Sum.inr s : CSt ⊕ CSt) :=
    count_steps_polyT.2.2.2.1
  have h2 : PolyT fun s : CSt => ((if cOK s then Sum.inl s else Sum.inr s : CSt ⊕ CSt)).elim
      (fun _ => true) (fun _ => false) :=
    PolyT.sumElim h (by fun_prop) (by fun_prop)
  refine h2.congr fun s => ?_
  generalize cOK s = b
  cases b <;> rfl

private theorem Y3_optMax_eq (a b : Option ℕ) :
    optMax a b = a.elim b fun x => b.elim (some x) fun y => some (max x y) := by
  cases a <;> cases b <;> rfl

/-- `optMax` is polynomial-time. -/
private theorem Y3_optMax_polyT : PolyT fun p : Option ℕ × ℕ × Option ℕ => optMax p.1 p.2.2 :=
  (show PolyT fun p : Option ℕ × ℕ × Option ℕ => p.1.elim p.2.2 fun x =>
      p.2.2.elim (some x) fun y => some (max x y) by fun_prop).congr fun p => (Y3_optMax_eq _ _).symm

/-- The selector of the branch of a state with a degree. -/
private theorem Y3_sel_polyT : PolyT fun s : CSt × ℕ => if cOK s.1 then Sum.inl s else Sum.inr s := by
  have hd : PolyT fun s : CSt × ℕ => decide (cOK s.1 = true) :=
    Y3_cOK_polyT.comp (g := fun s : CSt × ℕ => s.1) (by fun_prop)
  exact PolyT.ite' (c := fun s : CSt × ℕ => cOK s.1 = true) hd (by fun_prop) (by fun_prop)

/-- The coefficient of degree `e` is `IsPolyT` (`countCoefW`: `countCoreSM` with `engPtM`). -/
private theorem Y3_countCoef_isPolyT (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (countCoefW c1 cp x0)) := by
  obtain ⟨hE⟩ := engPtM_isPolyT c1 cp x0 hx htab tEvG tEvG_polyT
  have : IsPolyT (engPtM c1 cp x0 tEvG) := hE
  have hMI : IsPolyT (Stepped.mapIn (fun s : CSt × ℕ => (cInstW s.1, s.2))
      (engPtM c1 cp x0 tEvG)) :=
    IsPolyT.mapIn (by have := Y3_cInstW_polyT; fun_prop)
  have : IsPolyT (Stepped.ofFun fun _ : CSt × ℕ => (0 : ℕ)) := IsPolyT.ofFun (by fun_prop)
  have hB : IsPolyT (Stepped.branch (fun s : CSt × ℕ => if cOK s.1 then Sum.inl s else Sum.inr s)
      (Stepped.mapIn (fun s : CSt × ℕ => (cInstW s.1, s.2)) (engPtM c1 cp x0 tEvG))
      (Stepped.ofFun fun _ : CSt × ℕ => (0 : ℕ))) := IsPolyT.branch Y3_sel_polyT
  have hS : PolyT fun z : TC × ℕ => (cStart z.1).map fun s => (s, z.2) := by
    have := count_steps_polyT.1
    fun_prop
  have hN : PolyT fun s : CSt × ℕ => (cNext s.1).map fun s' => (s', s.2) := by
    have := count_steps_polyT.2.1
    fun_prop
  unfold countCoefW
  exact ⟨IsPolyT.foldWhile hS hN (by fun_prop) (by fun_prop)⟩

/-- The parameters of `yComb` of a pair. -/
private theorem Y3_yPar_polyT : PolyT fun p : (YC × List ℕ) × ℕ => yPar p := by
  unfold yPar
  simp only [vwSum, toVDig, toDig]
  fun_prop

/-- One step of the streamed `yComb`. -/
private theorem Y3_yStep_polyT (mode : YMode) :
    PolyT fun p : (YPar × Option ℕ) × ℕ × ℕ => yStep mode p.1 p.2.1 p.2.2 := by
  have hz : PolyT fun p : (YPar × Option ℕ) × ℕ × ℕ => decide (p.2.2 = 0) := by fun_prop
  have hO : PolyT fun p : (YPar × Option ℕ) × ℕ => p.1.2.elim (some p.2) some := by
    exact PolyT.optionElim (by fun_prop) (by fun_prop) (by fun_prop)
  have hPL : PolyT fun p : (YPar × Option ℕ) × ℕ × ℕ =>
      (if p.2.2 = 0 then p.1 else (p.1.1, p.1.2.elim (some p.2.1) some)) := by
    refine PolyT.ite' (c := fun p : (YPar × Option ℕ) × ℕ × ℕ => p.2.2 = 0) hz (by fun_prop) ?_
    exact PolyT.prodMk (by fun_prop) (PolyT.optionElim (by fun_prop) (by fun_prop) (by fun_prop))
  cases mode
  · refine hPL.congr fun p => ?_
    rcases p with ⟨⟨s, o⟩, e, v⟩
    cases o <;> by_cases hv : v = 0 <;> simp [yStep, hv]
  · refine hPL.congr fun p => ?_
    rcases p with ⟨⟨s, o⟩, e, v⟩
    cases o <;> by_cases hv : v = 0 <;> simp [yStep, hv]
  · have hO : PolyT fun p : (YPar × Option ℕ) × ℕ × ℕ => (if p.2.2 = 0 then p.1 else
        if p.2.1 / (p.1.1.2.1 + 1) ≤ p.1.1.2.2 then
          (p.1.1, optMax p.1.2 (some (p.1.1.2.1 - p.2.1 % (p.1.1.2.1 + 1)))) else p.1) := by
      refine PolyT.ite' (c := fun p : (YPar × Option ℕ) × ℕ × ℕ => p.2.2 = 0) hz (by fun_prop) ?_
      refine PolyT.ite' (c := fun p : (YPar × Option ℕ) × ℕ × ℕ =>
        p.2.1 / (p.1.1.2.1 + 1) ≤ p.1.1.2.2) ?_ ?_ (by fun_prop)
      · exact PolyT.decide_le (f := fun p : (YPar × Option ℕ) × ℕ × ℕ => p.2.1 / (p.1.1.2.1 + 1))
          (g := fun p : (YPar × Option ℕ) × ℕ × ℕ => p.1.1.2.2) (PolyT.div (by fun_prop) (by fun_prop))
          (by fun_prop)
      · exact PolyT.prodMk (by fun_prop) (Y3_optMax_polyT.comp
          (g := fun p : (YPar × Option ℕ) × ℕ × ℕ =>
            (p.1.2, 0, some (p.1.1.2.1 - p.2.1 % (p.1.1.2.1 + 1)))) (by fun_prop))
    refine hO.congr fun p => ?_
    rcases p with ⟨⟨s, o⟩, e, v⟩
    by_cases hv : v = 0 <;> simp [yStep, hv]

/-- The answer of the streamed `yComb`. -/
private theorem Y3_yFin_polyT (mode : YMode) :
    PolyT fun s : YPar × Option ℕ => yFin mode s := by
  unfold yFin
  have hc : PolyT fun _ : YPar × Option ℕ => decide (mode = .long) := by fun_prop
  exact PolyT.ite' (c := fun _ : YPar × Option ℕ => mode = .long) hc (by fun_prop) (by fun_prop)

/-- The loop `yLoopW` is `IsPolyT`. -/
private theorem Y3_yLoopW_isPolyT (mode : YMode) (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (yLoopW mode c1 cp x0)) := by
  obtain ⟨hC⟩ := Y3_countCoef_isPolyT c1 cp x0 hx htab
  have : IsPolyT (countCoefW c1 cp x0) := hC
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8⟩ := y_steps_polyT mode
  have hMI : IsPolyT (Stepped.mapIn (fun w : (YPar × TC) × ℕ => (w.1.2, w.2))
      (countCoefW c1 cp x0)) :=
    IsPolyT.mapIn (by fun_prop)
  have hFR : IsPolyT (Stepped.foldRange (fun z : YPar × TC => nDeg z.2)
      (Stepped.mapIn (fun w : (YPar × TC) × ℕ => (w.1.2, w.2)) (countCoefW c1 cp x0))
      (yStep mode) (fun z => (z.1, none))) :=
    IsPolyT.foldRange (by unfold nDeg; fun_prop) (Y3_yStep_polyT mode) (by fun_prop)
  have hMO : IsPolyT (Stepped.mapOut (Stepped.foldRange (fun z : YPar × TC => nDeg z.2)
      (Stepped.mapIn (fun w : (YPar × TC) × ℕ => (w.1.2, w.2)) (countCoefW c1 cp x0))
      (yStep mode) (fun z => (z.1, none))) (yFin mode)) :=
    IsPolyT.mapOut (Y3_yFin_polyT mode)
  unfold yLoopW
  exact ⟨IsPolyT.mapIn (by
    have := Y3_yPar_polyT
    fun_prop)⟩

/-- The body on a container is `IsPolyT`. -/
private theorem Y3_yBodyW_isPolyT (mode : YMode) (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (yBodyW mode c1 cp x0)) := by
  obtain ⟨hL⟩ := Y3_yLoopW_isPolyT mode c1 cp x0 hx htab
  have : IsPolyT (yLoopW mode c1 cp x0) := hL
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8⟩ := y_steps_polyT mode
  unfold yBodyW
  exact ⟨IsPolyT.foldRange hy3 hy6 (by fun_prop)⟩

/-- The core is `IsPolyT`. -/
private theorem Y3_yCoreW_isPolyT (mode : YMode) (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (yCoreW mode c1 cp x0)) := by
  obtain ⟨hB⟩ := Y3_yBodyW_isPolyT mode c1 cp x0 hx htab
  have : IsPolyT (yBodyW mode c1 cp x0) := hB
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8⟩ := y_steps_polyT mode
  have hYO : PolyT fun p : Option ℕ × Option ℕ => yOp mode p.1 p.2 :=
    PolyT.comp (g := fun p : Option ℕ × Option ℕ => (p.1, 0, p.2)) hy6 (by fun_prop)
  -- the membership machine (TM04 `mem_steps_polyT`)
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mem_steps_polyT
  have : IsPolyT (Stepped.ofFun fun p : (MQ × ℕ) × ℕ => innerOK (mG p.1.1) (mS p.1.1) p.1.2 p.2) :=
    IsPolyT.ofFun m5
  have : IsPolyT mMatchM := IsPolyT.foldRange m4 (by fun_prop) m6
  have : IsPolyT (Stepped.ofFun fun q : MQ => decide (mS q = ∅)) := IsPolyT.ofFun m2
  have : IsPolyT (Stepped.foldRange (fun q : MQ => (lkX (mG q) (mS q)).card.factorial) mMatchM
      (fun acc _ b => acc || b) (fun _ => false)) :=
    IsPolyT.foldRange m3 (by fun_prop) (by fun_prop)
  have : IsPolyT memHM := by
    unfold memHM
    exact IsPolyT.branch m1
  have : IsPolyT yMemM := IsPolyT.mapIn hy7
  obtain ⟨hCF⟩ := contFoldSM_isPolyT (g := yOp mode) (c₀ := fun _ => none)
    yMemM (yBodyW mode c1 cp x0) hYO (by fun_prop)
  unfold yCoreW
  exact ⟨IsPolyT.mapIn hy8⟩

/-- **Y3.** -/
theorem yTopW_isPolyT (mode : YMode) (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (yTopW mode c1 cp x0)) := by
  obtain ⟨hC⟩ := Y3_yCoreW_isPolyT mode c1 cp x0 hx htab
  have : IsPolyT (yCoreW mode c1 cp x0) := hC
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8⟩ := y_steps_polyT mode
  have : IsPolyT (Stepped.ofFun fun _ : (ℕ × VDigT) × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  have hPad : IsPolyT wyPadLoop := by
    unfold wyPadLoop
    exact IsPolyT.foldRange (by unfold wyPadLen; fun_prop) (by fun_prop) (by fun_prop)
  have hBind : IsPolyT (Stepped.bind wyPadLoop (yCoreW mode c1 cp x0)) := IsPolyT.bind
  have : IsPolyT (Stepped.mapIn (yDec mode) (Stepped.bind wyPadLoop (yCoreW mode c1 cp x0))) :=
    IsPolyT.mapIn hy1
  unfold yTopW
  exact ⟨IsPolyT.mapOut optWord_polyT⟩

end RingCSP.WFree
