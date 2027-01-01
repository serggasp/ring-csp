module

public import RingCSP.TSPA.StepPolyT
public import RingCSP.HSM.IsPoly
public import RingCSP.WFree.WTPolyT

@[expose] public section

namespace RingCSP.TSPA

open Finset Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecHamSparse RingCSP.Unif RingCSP.UnifSeg
  RingCSP.Cont RingCSP.ContSp RingCSP.Cont.TM RingCSP.Cont.Y RingCSP.WFree RingCSP.HSM

private theorem TopPolyT_optMin : PolyT fun p : Option ℕ × Option ℕ => optMin p.1 p.2 := by
  have h : (fun p : Option ℕ × Option ℕ => optMin p.1 p.2) =
      fun p => p.1.elim p.2 (fun x => p.2.elim (some x) (fun y => some (min x y))) := by
    funext p
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> rfl
  rw [h]
  fun_prop

/-- The engine instance of a state, as `cInst` without the pad cut (`tBCspW`). -/
private theorem TopPolyT_cInstW : PolyT cInstW := by
  have hF : PolyT fun b : BCsp => ((b.1, b.2.1, b.2.2.1, ([] : List Unit)) : BCsp) := by
    fun_prop
  have h := hF.comp count_steps_polyT.2.2.2.2.1
  refine h.congr fun s => ?_
  unfold cInstW cInst
  split_ifs <;> rfl

/-- The coefficient machine of one degree: `IsPolyT` (the branch on `cOK`, the engine `engPtM`). -/
private theorem TopPolyT_coef (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (countCoefW c1 cp x0)) := by
  obtain ⟨hE⟩ := engPtM_isPolyT c1 cp x0 hx htab tEvG tEvG_polyT
  have : IsPolyT (engPtM c1 cp x0 tEvG) := hE
  have hIn : PolyT fun s : CSt × ℕ => (cInstW s.1, s.2) := by
    have := TopPolyT_cInstW
    fun_prop
  have : IsPolyT (Stepped.mapIn (fun s : CSt × ℕ => (cInstW s.1, s.2))
      (engPtM c1 cp x0 tEvG)) := IsPolyT.mapIn hIn
  have : IsPolyT (Stepped.ofFun fun _ : CSt × ℕ => (0 : ℕ)) := IsPolyT.ofFun (by fun_prop)
  have hSel1 : PolyT fun s : CSt × ℕ =>
      (if cOK s.1 then Sum.inl s.1 else Sum.inr s.1 : CSt ⊕ CSt) :=
    count_steps_polyT.2.2.2.1.comp (g := fun s : CSt × ℕ => s.1) (by fun_prop)
  have hSel : PolyT fun s : CSt × ℕ =>
      (if cOK s.1 then Sum.inl s else Sum.inr s : (CSt × ℕ) ⊕ (CSt × ℕ)) := by
    have h := PolyT.sumElim (s :=fun s : CSt × ℕ =>
        (if cOK s.1 then Sum.inl s.1 else Sum.inr s.1 : CSt ⊕ CSt))
      (f := fun s (_ : CSt) => (Sum.inl s : (CSt × ℕ) ⊕ (CSt × ℕ)))
      (g := fun s (_ : CSt) => (Sum.inr s : (CSt × ℕ) ⊕ (CSt × ℕ))) hSel1
      (by fun_prop) (by fun_prop)
    refine h.congr fun s => ?_
    split_ifs <;> rfl
  have hS1 : PolyT fun z : TC × ℕ => cStart z.1 :=
    count_steps_polyT.1.comp (g := fun z : TC × ℕ => z.1) (by fun_prop)
  have hStart : PolyT fun z : TC × ℕ => (cStart z.1).map fun s => (s, z.2) :=
    PolyT.optionMap (f := fun (z : TC × ℕ) (s : CSt) => (s, z.2)) (by fun_prop) hS1
  have hN1 : PolyT fun s : CSt × ℕ => cNext s.1 :=
    count_steps_polyT.2.1.comp (g := fun s : CSt × ℕ => s.1) (by fun_prop)
  have hNext : PolyT fun s : CSt × ℕ => (cNext s.1).map fun s' => (s', s.2) :=
    PolyT.optionMap (f := fun (s : CSt × ℕ) (s' : CSt) => (s', s.2)) (by fun_prop) hN1
  have : IsPolyT (Stepped.branch
      (fun s : CSt × ℕ => (if cOK s.1 then Sum.inl s else Sum.inr s : (CSt × ℕ) ⊕ (CSt × ℕ)))
      (Stepped.mapIn (fun s : CSt × ℕ => (cInstW s.1, s.2)) (engPtM c1 cp x0 tEvG))
      (Stepped.ofFun fun _ : CSt × ℕ => (0 : ℕ))) := IsPolyT.branch hSel
  have hG : PolyT fun p : ℕ × (CSt × ℕ) × ℕ => p.1 + p.2.2 := by fun_prop
  have hC : PolyT fun _ : TC × ℕ => (0 : ℕ) := by fun_prop
  unfold countCoefW
  exact ⟨IsPolyT.foldWhile hStart hNext hG hC⟩

private theorem TopPolyT_firstStep :
    PolyT fun p : Option ℕ × ℕ × ℕ => firstStep p.1 p.2.1 p.2.2 := by
  have h : (fun p : Option ℕ × ℕ × ℕ => firstStep p.1 p.2.1 p.2.2) =
      fun p => p.1.elim (if p.2.2 ≠ 0 then some p.2.1 else none) some := by
    funext p
    rcases p with ⟨a, e, v⟩
    cases a <;> by_cases hv : v = 0 <;> simp [firstStep, hv]
  rw [h]
  fun_prop

theorem coreM_isPolyT : Nonempty (IsPolyT coreM) := by
  have hBadBody : IsPolyT (Stepped.ofFun fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ =>
      badB p.1.1 p.1.2.1 p.1.2.2 (candN p.1.1 p.2)) := IsPolyT.ofFun badB_polyT
  have hBad : IsPolyT badM := by
    unfold badM
    exact IsPolyT.foldRange (PolyT.comp (f := mC) mC_polyT (by fun_prop)) (by fun_prop)
      (by fun_prop)
  have : IsPolyT (Stepped.mapOut badM not) := IsPolyT.mapOut (by fun_prop)
  have : IsPolyT (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, p.1.2, rhoL p.1.1 p.1.2 p.2))
      (Stepped.mapOut badM not)) := IsPolyT.mapIn (by have := rhoL_polyT; fun_prop)
  have : IsPolyT (Stepped.const false : Stepped ((HI × List ℕ) × ℕ) Bool) := IsPolyT.const false
  have : IsPolyT (Stepped.ite (fun p : (HI × List ℕ) × ℕ => rtB p.1.1 p.1.2 p.2)
      (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, p.1.2, rhoL p.1.1 p.1.2 p.2))
        (Stepped.mapOut badM not))
      (Stepped.const false)) := IsPolyT.ite rtB_polyT
  have hIn : IsPolyT inFM := by
    unfold inFM
    exact IsPolyT.foldRange fact_polyT (by fun_prop) (by fun_prop)
  have : IsPolyT (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, candN p.1.1 p.2)) inFM) :=
    IsPolyT.mapIn (by have := candN_polyT; fun_prop)
  have : IsPolyT (Stepped.ite (fun p : (HI × List ℕ) × ℕ => candOK p.1.1 p.1.2 (candN p.1.1 p.2))
      (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, candN p.1.1 p.2)) inFM)
      (Stepped.const false)) := IsPolyT.ite candOK_polyT
  have hCnt : IsPolyT RingCSP.HSM.cntM := by
    unfold RingCSP.HSM.cntM
    exact IsPolyT.foldRange (PolyT.comp (f := mC) mC_polyT (by fun_prop)) (by fun_prop)
      (by fun_prop)
  have : IsPolyT (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, p.1.2 ++ [p.2])) RingCSP.HSM.cntM) :=
    IsPolyT.mapIn (by fun_prop)
  have hCnts : IsPolyT cntsM := by
    unfold cntsM
    exact IsPolyT.foldRange (by unfold hM; fun_prop) (by fun_prop) (by fun_prop)
  have : IsPolyT (Stepped.mapIn (fun q : (HI × List ℕ) × ℕ => q.1) cntsM) :=
    IsPolyT.mapIn (by fun_prop)
  have : IsPolyT (Stepped.ofFun finish) := IsPolyT.ofFun finish_polyT
  have : IsPolyT (Stepped.bind (Stepped.mapIn (fun q : (HI × List ℕ) × ℕ => q.1) cntsM)
      (Stepped.ofFun finish)) := IsPolyT.bind
  have hCore : IsPolyT coreM := by
    unfold coreM
    exact IsPolyT.bind
  exact ⟨hCore⟩

theorem firstNZW_isPolyT (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (firstNZW c1 cp x0)) := by
  obtain ⟨hK⟩ := TopPolyT_coef c1 cp x0 hx htab
  have : IsPolyT (countCoefW c1 cp x0) := hK
  have hFirst : IsPolyT (firstNZW c1 cp x0) := by
    unfold firstNZW
    exact IsPolyT.foldRange (by unfold nDeg; fun_prop) TopPolyT_firstStep (by fun_prop)
  exact ⟨hFirst⟩

theorem minTopA_isPolyT (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (minTopA c1 cp x0)) := by
  obtain ⟨hK⟩ := TopPolyT_coef c1 cp x0 hx htab
  have : IsPolyT (countCoefW c1 cp x0) := hK
  have hFirst : IsPolyT (firstNZW c1 cp x0) := by
    unfold firstNZW
    exact IsPolyT.foldRange (by unfold nDeg; fun_prop) TopPolyT_firstStep (by fun_prop)
  obtain ⟨hCore⟩ := coreM_isPolyT
  have : IsPolyT coreM := hCore
  -- the mask selection and the least weight on the subgraph
  have hMapCore : IsPolyT (Stepped.mapIn (fun z : TC × (HI × List ℕ) => z.2) coreM) :=
    IsPolyT.mapIn (by fun_prop)
  have hConst : IsPolyT (Stepped.const (none : Option ℕ) : Stepped Unit (Option ℕ)) :=
    IsPolyT.const (none : Option ℕ)
  have hMSel : IsPolyT (Stepped.branch aMSel (firstNZW c1 cp x0)
      (Stepped.const (none : Option ℕ))) := IsPolyT.branch aMSel_polyT
  have hBind : IsPolyT (Stepped.bind (Stepped.mapIn (fun z : TC × (HI × List ℕ) => z.2) coreM)
      (Stepped.branch aMSel (firstNZW c1 cp x0) (Stepped.const (none : Option ℕ)))) :=
    IsPolyT.bind
  -- the body on an index
  have hBody : IsPolyT (bodyA c1 cp x0) := by
    unfold bodyA
    exact IsPolyT.branch aSel_polyT
  -- the fold over the indices, with `optMin`
  have hStep : PolyT fun p : Option ℕ × ℕ × Option ℕ => optMin p.1 p.2.2 := by
    have := TopPolyT_optMin
    fun_prop
  have hMin : IsPolyT (minCoreA c1 cp x0) := by
    unfold minCoreA
    exact IsPolyT.foldRange aIdx_polyT hStep (by fun_prop)
  -- the pad, then the core, then the decoded input and the written output
  have : IsPolyT (Stepped.ofFun fun _ : DigT × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  have hPad : IsPolyT wPadLoop := by
    unfold wPadLoop
    exact IsPolyT.foldRange (by unfold wPadLen; fun_prop) (by fun_prop) (by fun_prop)
  have hBind2 : IsPolyT (Stepped.bind wPadLoop (minCoreA c1 cp x0)) := IsPolyT.bind
  have : IsPolyT (Stepped.mapIn decDig (Stepped.bind wPadLoop (minCoreA c1 cp x0))) :=
    IsPolyT.mapIn decDig_polyT
  unfold minTopA
  exact ⟨IsPolyT.mapOut optWord_polyT⟩

end RingCSP.TSPA
