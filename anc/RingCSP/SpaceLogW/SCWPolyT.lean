module

public import RingCSP.SpaceLogW.SCWMemPoly
public import RingCSP.Cont.SCEvPolyT
public import RingCSP.ContSp.KSPolyT

@[expose] public section

namespace RingCSP.SpaceLogW

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.SC RingCSP.ContSp RingCSP.WFree RingCSP.Unif

private theorem SCWPolyT_optMin : PolyT fun p : Option ℕ × Option ℕ => optMin p.1 p.2 := by
  have h : (fun p : Option ℕ × Option ℕ => optMin p.1 p.2) =
      fun p => p.1.elim p.2 (fun x => p.2.elim (some x) (fun y => some (min x y))) := by
    funext p
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> rfl
  rw [h]
  fun_prop

private theorem SCWPolyT_getLastD : PolyT fun l : List (Option ℕ) => l.getLastD none := by
  have : (fun l : List (Option ℕ) => l.getLastD none) = fun l => l.reverse.headD none := by
    funext l
    simp [List.getLastD_eq_getLast?, List.headD_eq_head?_getD, List.head?_reverse]
  rw [this]
  fun_prop

private theorem SCWPolyT_firstStep : PolyT fun p : Option ℕ × ℕ × ℕ => firstStep p.1 p.2.1 p.2.2 := by
  have h : (fun p : Option ℕ × ℕ × ℕ => firstStep p.1 p.2.1 p.2.2) =
      fun p => p.1.elim (if p.2.2 ≠ 0 then some p.2.1 else none) some := by
    funext p
    rcases p with ⟨a, e, v⟩
    cases a <;> by_cases hv : v = 0 <;> simp [firstStep, hv]
  rw [h]
  fun_prop

/-- The number of degrees `nW + 1` of a state (`toSC` reads the first two components). -/
private theorem SCWPolyT_ndeg : PolyT scNDeg := by
  have h : PolyT fun s : GSt => s.1.1.1 * s.1.1.2.1 + 1 := by fun_prop
  exact h.congr fun _ => rfl

/-- The W-free engine instance of a state, as a `PolyT` function (`scBWP` is `scBP` with the
degree bound cut). -/
private theorem SCWPolyT_bwp : PolyT fun s : GSt => scBWP (toSC s.1.1) s.1.2 s.2 := by
  have hF : PolyT fun b : BCsp => ((b.1, b.2.1, b.2.2.1, ([] : List Unit)) : BCsp) := by
    fun_prop
  refine (hF.comp scBP_polyT).congr fun s => ?_
  unfold scBWP scBP
  split_ifs <;> rfl

/-- The input of one degree: the W-free instance and the degree. -/
private theorem SCWPolyT_in :
    PolyT fun z : GSt × ℕ => (scBWP (toSC z.1.1.1) z.1.1.2 z.1.2, z.2) := by
  have hB : PolyT fun z : GSt × ℕ => scBWP (toSC z.1.1.1) z.1.1.2 z.1.2 :=
    SCWPolyT_bwp.comp (g := fun z : GSt × ℕ => z.1) (by fun_prop)
  fun_prop

/-- **C7.** The W-free machine is a polynomial-time stepped machine. -/
theorem scTopW_isPolyT (c1 cp x0 n0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (scTopW c1 cp x0 n0)) := by
  -- the W-free engine on one degree
  obtain ⟨hE⟩ := engPtM_isPolyT c1 cp x0 hx htab scEv scEv_polyT
  have : IsPolyT (engPtM c1 cp x0 scEv) := hE
  have : IsPolyT (Stepped.mapIn (fun z : GSt × ℕ => (scBWP (toSC z.1.1.1) z.1.1.2 z.1.2, z.2))
      (engPtM c1 cp x0 scEv)) := IsPolyT.mapIn SCWPolyT_in
  -- the first nonzero degree, one degree at a time
  have : IsPolyT (Stepped.ofFun fun _ : GSt => (none : Option ℕ)) := IsPolyT.ofFun (by fun_prop)
  have hFirst : IsPolyT (scFirstW c1 cp x0) := by
    unfold scFirstW
    exact IsPolyT.foldRange SCWPolyT_ndeg SCWPolyT_firstStep (by fun_prop)
  have : IsPolyT (scFirstW c1 cp x0) := hFirst
  -- the sparse solver: the guess loop with the branch on `scValidP`
  have hSel : IsPolyT (Stepped.branch
      (fun s : GSt => if scValidP (toSC s.1.1) s.1.2 s.2 then Sum.inl s else Sum.inr s)
      (scFirstW c1 cp x0) (Stepped.ofFun fun _ : GSt => (none : Option ℕ))) :=
    IsPolyT.branch bodySel_polyT
  have hgW : PolyT fun p : Option ℕ × GSt × Option ℕ => optMin p.1 p.2.2 :=
    PolyT.comp (g := fun p : Option ℕ × GSt × Option ℕ => (p.1, p.2.2)) SCWPolyT_optMin
      (by fun_prop)
  have hBody : IsPolyT (scBodyW c1 cp x0) := by
    unfold scBodyW
    exact IsPolyT.foldWhile bodyStart_polyT bodyNext_polyT hgW (by fun_prop)
  have : IsPolyT (scBodyW c1 cp x0) := hBody
  -- the container loop with the W-free oracle `memWM`
  obtain ⟨hM⟩ := memWM_isPolyT
  have : IsPolyT memWM := hM
  obtain ⟨hCF⟩ := contFoldSM_isPolyT (g := optMin) (c₀ := fun _ => none) memWM
    (scBodyW c1 cp x0) SCWPolyT_optMin (by fun_prop)
  have : IsPolyT (contFoldSM memWM (scBodyW c1 cp x0) optMin (fun _ => none)) := hCF
  have : IsPolyT (Stepped.mapIn (fun c : SCC => (c, scKPar c.1))
      (contFoldSM memWM (scBodyW c1 cp x0) optMin (fun _ => none))) :=
    IsPolyT.mapIn (by have := core_polyT.1; fun_prop)
  -- the small-`n` DP
  have : IsPolyT (Stepped.ofFun fun p : SCC × ℕ => p.1) := IsPolyT.ofFun (by fun_prop)
  have : IsPolyT (Stepped.foldRange scDPN (Stepped.ofFun fun p : SCC × ℕ => p.1)
      (fun tab X c => tab ++ [dpStepP c tab X]) (fun _ => ([] : List (Option ℕ)))) :=
    IsPolyT.foldRange dp_polyT.1 dp_polyT.2 (by fun_prop)
  have hDP : IsPolyT scDPM := IsPolyT.mapOut SCWPolyT_getLastD
  have hCore : IsPolyT (scCoreW c1 cp x0 n0) := IsPolyT.branch (by fun_prop)
  -- the pad, then the core, then the decoded input
  have : IsPolyT (Stepped.ofFun fun _ : SCT × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  have hPad : IsPolyT scwPadLoop := by
    unfold scwPadLoop
    exact IsPolyT.foldRange (by unfold scwPadLen; fun_prop) (by fun_prop) (by fun_prop)
  have hBind : IsPolyT (Stepped.bind scwPadLoop (scCoreW c1 cp x0 n0)) := IsPolyT.bind
  have : IsPolyT (Stepped.mapIn decSC (Stepped.bind scwPadLoop (scCoreW c1 cp x0 n0))) :=
    IsPolyT.mapIn decSC_polyT
  unfold scTopW
  exact ⟨IsPolyT.mapOut optWord_polyT⟩

end RingCSP.SpaceLogW
