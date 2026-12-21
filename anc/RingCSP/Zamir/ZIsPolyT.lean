module

public import RingCSP.Zamir.ZParsePolyT
public import RingCSP.Zamir.ZInstPolyT
public import RingCSP.SpaceLogW.SCWPolyT
public import RingCSP.Cont.TMStepPolyT

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC RingCSP.Unif

private theorem ZIsPolyT_optMin : PolyT fun p : Option ℕ × Option ℕ => optMin p.1 p.2 := by
  have h : (fun p : Option ℕ × Option ℕ => optMin p.1 p.2) =
      fun p => p.1.elim p.2 (fun x => p.2.elim (some x) (fun y => some (min x y))) := by
    funext p
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> rfl
  rw [h]
  fun_prop

/-- The parameter pair: the machine `scTopW` on the instance, then the candidate. -/
private theorem ZIsPolyT_solve (c1 cp x0 n0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (zSolveM c1 cp x0 n0)) := by
  obtain ⟨hW⟩ := RingCSP.SpaceLogW.scTopW_isPolyT c1 cp x0 n0 hx htab
  have : IsPolyT (Stepped.mapIn zEnc (RingCSP.SpaceLogW.scTopW c1 cp x0 n0)) := IsPolyT.mapIn zEnc_polyT
  have : IsPolyT (Stepped.ofFun zCandF) := IsPolyT.ofFun zCandF_polyT
  unfold zSolveM
  exact ⟨IsPolyT.bind⟩

/-- The loop over the inner lists of an outer list. -/
private theorem ZIsPolyT_inner (c1 cp x0 n0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (zInnerM c1 cp x0 n0)) := by
  obtain ⟨hS⟩ := ZIsPolyT_solve c1 cp x0 n0 hx htab
  have : IsPolyT (zSolveM c1 cp x0 n0) := hS
  have hStart : PolyT fun o : ZO => some ((o, (inB o.1 o.2).map fun _ => 0) : ZI) := by
    have := inB_polyT
    fun_prop
  have hNext : PolyT fun z : ZI => (nextBL (inB z.1.1 z.1.2) z.2).map fun r' => (z.1, r') := by
    have hb : PolyT fun z : ZI => inB z.1.1 z.1.2 :=
      inB_polyT.comp (g := fun z : ZI => z.1) (by fun_prop)
    have hn : PolyT fun z : ZI => nextBL (inB z.1.1 z.1.2) z.2 :=
      RingCSP.Cont.TM.TMSt_nextBL_polyT (α := ZI) hb (by fun_prop)
    fun_prop
  have hG : PolyT fun p : Option ℕ × ZI × Option ℕ => optMin p.1 p.2.2 :=
    PolyT.comp (g := fun p : Option ℕ × ZI × Option ℕ => (p.1, p.2.2)) ZIsPolyT_optMin
      (by fun_prop)
  unfold zInnerM
  exact ⟨IsPolyT.foldWhile hStart hNext hG (by fun_prop)⟩

/-- The body of the outer loop. -/
private theorem ZIsPolyT_body (c1 cp x0 n0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (zBodyM c1 cp x0 n0)) := by
  obtain ⟨hI⟩ := ZIsPolyT_inner c1 cp x0 n0 hx htab
  have : IsPolyT (zInnerM c1 cp x0 n0) := hI
  have : IsPolyT (Stepped.ofFun fun _ : ZO => (none : Option ℕ)) :=
    IsPolyT.ofFun (by fun_prop)
  have hSel : PolyT fun o : ZO =>
      (if zGood o.1 o.2 then Sum.inl o else Sum.inr o : ZO ⊕ ZO) := by
    have := zGood_polyT
    fun_prop
  unfold zBodyM
  exact ⟨IsPolyT.branch hSel⟩

/-- The loop over the outer lists. -/
private theorem ZIsPolyT_core (c1 cp x0 n0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (zCoreM c1 cp x0 n0)) := by
  obtain ⟨hB⟩ := ZIsPolyT_body c1 cp x0 n0 hx htab
  have : IsPolyT (zBodyM c1 cp x0 n0) := hB
  have hStart : PolyT fun t : LECT => some ((t, (outB t).map fun _ => 0) : ZO) := by
    have := outB_polyT
    fun_prop
  have hNext : PolyT fun o : ZO => (nextBL (outB o.1) o.2).map fun r => (o.1, r) := by
    have hb : PolyT fun o : ZO => outB o.1 :=
      outB_polyT.comp (g := fun o : ZO => o.1) (by fun_prop)
    have hn : PolyT fun o : ZO => nextBL (outB o.1) o.2 :=
      RingCSP.Cont.TM.TMSt_nextBL_polyT (α := ZO) hb (by fun_prop)
    fun_prop
  have hG : PolyT fun p : Option ℕ × ZO × Option ℕ => optMin p.1 p.2.2 :=
    PolyT.comp (g := fun p : Option ℕ × ZO × Option ℕ => (p.1, p.2.2)) ZIsPolyT_optMin
      (by fun_prop)
  unfold zCoreM
  exact ⟨IsPolyT.foldWhile hStart hNext hG (by fun_prop)⟩

/-- The machine is a polynomial-time stepped machine. -/
theorem zTop_isPolyT (c1 cp x0 n0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (zTop c1 cp x0 n0)) := by
  obtain ⟨hC⟩ := ZIsPolyT_core c1 cp x0 n0 hx htab
  have : IsPolyT (zCoreM c1 cp x0 n0) := hC
  have : IsPolyT (Stepped.mapIn decLEC (zCoreM c1 cp x0 n0)) := IsPolyT.mapIn decLEC_polyT
  unfold zTop
  exact ⟨IsPolyT.mapOut RingCSP.Cont.optWord_polyT⟩

end RingCSP.Zamir
