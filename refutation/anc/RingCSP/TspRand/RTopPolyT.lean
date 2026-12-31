module

public import RingCSP.TspRand.RMDefs
public import RingCSP.TspRand.REvPolyT
public import RingCSP.TspRand.RStepPolyT
public import RingCSP.WFree.WTPolyT

@[expose] public section

namespace RingCSP.TspRand

open Finset Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.ContSp RingCSP.Cont.TM RingCSP.WFree

private theorem RTopPolyT_optMin : PolyT fun p : Option ℕ × Option ℕ => optMin p.1 p.2 := by
  have h : (fun p : Option ℕ × Option ℕ => optMin p.1 p.2) =
      fun p => p.1.elim p.2 (fun x => p.2.elim (some x) (fun y => some (min x y))) := by
    funext p
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> rfl
  rw [h]
  fun_prop

/-- The coefficient machine of one degree (copy of `T4_coef` with the guarded engine). -/
private theorem RTopPolyT_coef (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then RingCSP.Unif.piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (rCoefW c1 cp x0)) := by
  obtain ⟨hE⟩ := engPtM_isPolyT c1 cp x0 hx htab rEvG rEvG_polyT
  have : IsPolyT (engPtM c1 cp x0 rEvG) := hE
  have hIn : PolyT fun s : RSt × ℕ => (rInst s.1, s.2) := by
    have := RStepPolyT_inst
    fun_prop
  have : IsPolyT (Stepped.mapIn (fun s : RSt × ℕ => (rInst s.1, s.2))
      (engPtM c1 cp x0 rEvG)) := IsPolyT.mapIn hIn
  have : IsPolyT (Stepped.ofFun fun _ : RSt × ℕ => (0 : ℕ)) := IsPolyT.ofFun (by fun_prop)
  have hSel : PolyT fun s : RSt × ℕ =>
      (if rOK s.1 then Sum.inl s else Sum.inr s : (RSt × ℕ) ⊕ (RSt × ℕ)) :=
    PolyT.ite' (c := fun s : RSt × ℕ => rOK s.1 = true)
      (PolyT.decide_eq_true (RStepPolyT_ok.comp (g := fun s : RSt × ℕ => s.1) (by fun_prop)))
      (by fun_prop) (by fun_prop)
  have : IsPolyT (Stepped.branch
      (fun s : RSt × ℕ => if rOK s.1 then Sum.inl s else Sum.inr s)
      (Stepped.mapIn (fun s : RSt × ℕ => (rInst s.1, s.2)) (engPtM c1 cp x0 rEvG))
      (Stepped.ofFun fun _ : RSt × ℕ => (0 : ℕ))) := IsPolyT.branch hSel
  have hS1 : PolyT fun z : TC × ℕ => rStart z.1 :=
    RStepPolyT_start.comp (g := fun z : TC × ℕ => z.1) (by fun_prop)
  have hStart : PolyT fun z : TC × ℕ => (rStart z.1).map fun s => (s, z.2) :=
    PolyT.optionMap (f := fun (z : TC × ℕ) (s : RSt) => (s, z.2)) (by fun_prop) hS1
  have hN1 : PolyT fun s : RSt × ℕ => rNext s.1 :=
    RStepPolyT_next.comp (g := fun s : RSt × ℕ => s.1) (by fun_prop)
  have hNext : PolyT fun s : RSt × ℕ => (rNext s.1).map fun s' => (s', s.2) :=
    PolyT.optionMap (f := fun (s : RSt × ℕ) (s' : RSt) => (s', s.2)) (by fun_prop) hN1
  have hG : PolyT fun p : ℕ × (RSt × ℕ) × ℕ => p.1 + p.2.2 := by fun_prop
  have hC : PolyT fun _ : TC × ℕ => (0 : ℕ) := by fun_prop
  unfold rCoefW
  exact ⟨IsPolyT.foldWhile hStart hNext hG hC⟩

/-- The step of the least odd degree (copy of `T4_firstStep`). -/
private theorem RTopPolyT_oddStep : PolyT fun p : Option ℕ × ℕ × ℕ => oddStep p.1 p.2.1 p.2.2 := by
  have h : (fun p : Option ℕ × ℕ × ℕ => oddStep p.1 p.2.1 p.2.2) =
      fun p => p.1.elim (if p.2.2 % 2 = 1 then some p.2.1 else none) some := by
    funext p
    rcases p with ⟨a, e, v⟩
    cases a <;> by_cases hv : v % 2 = 1 <;> simp [oddStep, hv]
  rw [h]
  fun_prop

/-- **P05.** -/
theorem rTop_isPolyT (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then RingCSP.Unif.piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (rTop c1 cp x0)) := by
  obtain ⟨hK⟩ := RTopPolyT_coef c1 cp x0 hx htab
  have : IsPolyT (rCoefW c1 cp x0) := hK
  -- the least odd degree, streamed over the degrees
  have hFirst : IsPolyT (firstOddW c1 cp x0) := by
    unfold firstOddW
    exact IsPolyT.foldRange (by unfold nDeg; fun_prop) RTopPolyT_oddStep (by fun_prop)
  -- the body on a container
  have : IsPolyT (Stepped.mapIn restrictCtx (firstOddW c1 cp x0)) :=
    IsPolyT.mapIn body_steps_polyT.1
  have hBody : IsPolyT (rBodyW c1 cp x0) := by
    unfold rBodyW
    exact IsPolyT.foldRange body_steps_polyT.2.1 body_steps_polyT.2.2 (by fun_prop)
  -- the membership machine (as in `minTopW_isPolyT`)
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
  -- the container loop and the core
  obtain ⟨hCF⟩ := contFoldSM_isPolyT (g := optMin) (c₀ := fun _ => none)
    memHM (rBodyW c1 cp x0) RTopPolyT_optMin (by fun_prop)
  have hCore : IsPolyT (rCoreW c1 cp x0) := by
    unfold rCoreW
    exact IsPolyT.mapIn (by have := pad_polyT.2; fun_prop)
  -- the pad, then the core, then the division, then the decoded input and the written output
  have : IsPolyT (Stepped.ofFun fun _ : DigT × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  have hPad : IsPolyT wPadLoop := by
    unfold wPadLoop
    exact IsPolyT.foldRange (by unfold wPadLen; fun_prop) (by fun_prop) (by fun_prop)
  have : IsPolyT (Stepped.ofFun rDiv) := IsPolyT.ofFun RStepPolyT_div
  have hBind1 : IsPolyT (Stepped.bind (rCoreW c1 cp x0) (Stepped.ofFun rDiv)) := IsPolyT.bind
  have hBind : IsPolyT (Stepped.bind wPadLoop
      (Stepped.bind (rCoreW c1 cp x0) (Stepped.ofFun rDiv))) := IsPolyT.bind
  have : IsPolyT (Stepped.mapIn decR (Stepped.bind wPadLoop
      (Stepped.bind (rCoreW c1 cp x0) (Stepped.ofFun rDiv)))) :=
    IsPolyT.mapIn RStepPolyT_decR
  unfold rTop
  exact ⟨IsPolyT.mapOut optWord_polyT⟩

end RingCSP.TspRand
