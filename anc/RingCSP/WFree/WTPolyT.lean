module

public import RingCSP.WFree.PtPolyT
public import RingCSP.WFree.WAppDefs
public import RingCSP.ContSp.TPolyTSp

@[expose] public section

namespace RingCSP.WFree

open Finset Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont
  RingCSP.ContSp RingCSP.Cont.TM RingCSP.Cont.Y

private theorem T4_optMin : PolyT fun p : Option ℕ × Option ℕ => optMin p.1 p.2 := by
  have h : (fun p : Option ℕ × Option ℕ => optMin p.1 p.2) =
      fun p => p.1.elim p.2 (fun x => p.2.elim (some x) (fun y => some (min x y))) := by
    funext p
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> rfl
  rw [h]
  fun_prop

/-- The engine instance of a state, as `cInst` without the pad cut (`tBCspW`). -/
private theorem T4_cInstW : PolyT cInstW := by
  have hF : PolyT fun b : BCsp => ((b.1, b.2.1, b.2.2.1, ([] : List Unit)) : BCsp) := by
    fun_prop
  have h := hF.comp count_steps_polyT.2.2.2.2.1
  refine h.congr fun s => ?_
  unfold cInstW cInst
  split_ifs <;> rfl

/-- The coefficient machine of one degree: `IsPolyT` (the branch on `cOK`, the engine `engPtM`). -/
private theorem T4_coef (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (countCoefW c1 cp x0)) := by
  obtain ⟨hE⟩ := engPtM_isPolyT c1 cp x0 hx htab tEvG tEvG_polyT
  have : IsPolyT (engPtM c1 cp x0 tEvG) := hE
  have hIn : PolyT fun s : CSt × ℕ => (cInstW s.1, s.2) := by
    have := T4_cInstW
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

private theorem T4_firstStep : PolyT fun p : Option ℕ × ℕ × ℕ => firstStep p.1 p.2.1 p.2.2 := by
  have h : (fun p : Option ℕ × ℕ × ℕ => firstStep p.1 p.2.1 p.2.2) =
      fun p => p.1.elim (if p.2.2 ≠ 0 then some p.2.1 else none) some := by
    funext p
    rcases p with ⟨a, e, v⟩
    cases a <;> by_cases hv : v = 0 <;> simp [firstStep, hv]
  rw [h]
  fun_prop

/-- **T4.** -/
theorem countTopW_isPolyT (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (countTopW c1 cp x0)) := by
  obtain ⟨hK⟩ := T4_coef c1 cp x0 hx htab
  have : IsPolyT (countCoefW c1 cp x0) := hK
  have hAll : IsPolyT (countAllW c1 cp x0) := by
    unfold countAllW
    exact IsPolyT.foldRange (by unfold nDeg; fun_prop) (by fun_prop) (by fun_prop)
  have : IsPolyT (Stepped.ofFun fun _ : DigT × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  have hPad : IsPolyT wPadLoop := by
    unfold wPadLoop
    exact IsPolyT.foldRange (by unfold wPadLen; fun_prop) (by fun_prop) (by fun_prop)
  have hBind : IsPolyT (Stepped.bind wPadLoop (countAllW c1 cp x0)) := IsPolyT.bind
  have : IsPolyT (Stepped.mapIn decDig (Stepped.bind wPadLoop (countAllW c1 cp x0))) :=
    IsPolyT.mapIn decDig_polyT
  unfold countTopW
  exact ⟨IsPolyT.mapOut encNats_polyT⟩

/-- **T4.** -/
theorem minTopW_isPolyT (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (minTopW c1 cp x0)) := by
  obtain ⟨hK⟩ := T4_coef c1 cp x0 hx htab
  have : IsPolyT (countCoefW c1 cp x0) := hK
  -- the first nonzero degree, streamed over the degrees
  have hFirst : IsPolyT (firstNZW c1 cp x0) := by
    unfold firstNZW
    exact IsPolyT.foldRange (by unfold nDeg; fun_prop) T4_firstStep (by fun_prop)
  -- the body on a container
  have : IsPolyT (Stepped.mapIn restrictCtx (firstNZW c1 cp x0)) :=
    IsPolyT.mapIn body_steps_polyT.1
  have hBody : IsPolyT (tBodyW c1 cp x0) := by
    unfold tBodyW
    exact IsPolyT.foldRange body_steps_polyT.2.1 body_steps_polyT.2.2 (by fun_prop)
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
  -- the container loop and the minimisation core
  obtain ⟨hCF⟩ := contFoldSM_isPolyT (g := optMin) (c₀ := fun _ => none)
    memHM (tBodyW c1 cp x0) T4_optMin (by fun_prop)
  have hMin : IsPolyT (minCoreW c1 cp x0) := by
    unfold minCoreW
    exact IsPolyT.mapIn (by have := pad_polyT.2; fun_prop)
  -- the pad, then the core, then the decoded input and the written output
  have : IsPolyT (Stepped.ofFun fun _ : DigT × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  have hPad : IsPolyT wPadLoop := by
    unfold wPadLoop
    exact IsPolyT.foldRange (by unfold wPadLen; fun_prop) (by fun_prop) (by fun_prop)
  have hBind : IsPolyT (Stepped.bind wPadLoop (minCoreW c1 cp x0)) := IsPolyT.bind
  have : IsPolyT (Stepped.mapIn decDig (Stepped.bind wPadLoop (minCoreW c1 cp x0))) :=
    IsPolyT.mapIn decDig_polyT
  unfold minTopW
  exact ⟨IsPolyT.mapOut optWord_polyT⟩

end RingCSP.WFree
