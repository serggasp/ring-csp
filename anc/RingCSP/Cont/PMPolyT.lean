module

public import RingCSP.Cont.PMStepPolyT
public import RingCSP.Cont.EPolyT
public import RingCSP.Cont.EExtract
public import RingCSP.Cont.IOPolyT
public import RingCSP.Cont.KMPoly

@[expose] public section

namespace RingCSP.Cont.Pack

open RingCSPSpec RingCSPSpecUniform RingCSP.Unif RingCSP.Cont Groundwork

/-- A `unaryM` machine is polynomial-time when its length function is. -/
private theorem unaryM_isPolyT {α : Type} [Enc α] [HasSize α] [Carried α] {N : α → ℕ}
    (hN : PolyT N) : Nonempty (IsPolyT (unaryM N)) := by
  unfold unaryM
  have : IsPolyT (Stepped.ofFun fun _ : α × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  exact ⟨IsPolyT.foldRange hN (by fun_prop) (by fun_prop)⟩

private theorem pkCore_max_polyT : PolyT fun p : ℕ × ℕ × Option ℕ => max p.1 (p.2.2.getD 0) := by
  fun_prop

private theorem pkCore_N_polyT : PolyT fun c : PkC => min c.1.1 c.1.2.2.1.length + 1 := by
  fun_prop

/-- The whole core of the packing machine (levels, then LocalPacking or the families), and the
global pad in front of it. -/
private theorem pkMainM_isPolyT (d c1 cp x0 : ℕ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (pkMainM d c1 cp x0)) := by
  obtain ⟨hE⟩ := engM_isPolyT c1 cp x0 htab tabEv tabEv_polyT
  have hEng : IsPolyT (engM c1 cp x0 tabEv) := hE
  -- one family: the engine, then `famPost`
  have hMapB : IsPolyT (Stepped.mapIn famB (engM c1 cp x0 tabEv)) :=
    IsPolyT.mapIn famB_polyT
  have hPost : IsPolyT (Stepped.ofFun famPost) := IsPolyT.ofFun famPost_polyT
  have hFam : IsPolyT (famBodyM c1 cp x0) := by
    unfold famBodyM
    exact IsPolyT.bind
  -- the family loop, and the families of the last level
  have hFamLoop : IsPolyT (famLoopM c1 cp x0) := by
    unfold famLoopM
    exact IsPolyT.foldRange (by fun_prop) optMax_polyT (by fun_prop)
  have hSparse : IsPolyT (sparseM d c1 cp x0) := by
    unfold sparseM
    exact IsPolyT.mapIn (sparseIn_polyT d)
  -- LocalPacking
  have hLocal : IsPolyT localM := by
    unfold localM
    exact IsPolyT.ofFun localF_polyT
  have hBr : IsPolyT (Stepped.branch (jSel d) localM (sparseM d c1 cp x0)) :=
    IsPolyT.branch (jSel_polyT d)
  -- the levels of the target `j`
  have hLevBody : IsPolyT (Stepped.ofFun fun p : ((PkC × ℕ) × List Unit) × ℕ => p.1) :=
    IsPolyT.ofFun (by fun_prop)
  have hLev : IsPolyT (levM d) := by
    unfold levM
    exact IsPolyT.foldRange (rOfN_polyT d) (levG_polyT d) (by fun_prop)
  have hInner : IsPolyT (Stepped.bind (levM d) (Stepped.branch (jSel d) localM (sparseM d c1 cp x0))) :=
    IsPolyT.bind
  -- the target `j`: level pad, levels, then the branch
  obtain ⟨hU⟩ := unaryM_isPolyT (lpadN_polyT d)
  have hJ : IsPolyT (pkJM d c1 cp x0) := by
    unfold pkJM
    exact IsPolyT.bind
  -- all targets, then the global pad
  have hCore : IsPolyT (pkCoreM d c1 cp x0) := by
    unfold pkCoreM
    exact IsPolyT.foldRange pkCore_N_polyT pkCore_max_polyT (by fun_prop)
  obtain ⟨hG⟩ := unaryM_isPolyT (gLen_polyT d)
  unfold pkMainM
  exact ⟨IsPolyT.bind⟩

theorem pkTopM_isPolyT (d c1 cp x0 : ℕ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (pkTopM d c1 cp x0)) := by
  obtain ⟨hM⟩ := pkMainM_isPolyT d c1 cp x0 htab
  have : IsPolyT (Stepped.mapIn (fun x => pkPrep (decSC x)) (pkMainM d c1 cp x0)) :=
    IsPolyT.mapIn pkPrep_decSC_polyT
  unfold pkTopM
  exact ⟨IsPolyT.mapOut RingCSP.Front.natWord_polyT⟩

theorem covTopM_isPolyT (d c1 cp x0 : ℕ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (covTopM d c1 cp x0)) := by
  obtain ⟨hM⟩ := pkMainM_isPolyT d c1 cp x0 htab
  have : IsPolyT (Stepped.mapIn (covPrep d) (pkMainM d c1 cp x0)) :=
    IsPolyT.mapIn (covPrep_polyT d)
  unfold covTopM
  exact ⟨IsPolyT.mapOut RingCSP.Front.natWord_polyT⟩

end RingCSP.Cont.Pack
