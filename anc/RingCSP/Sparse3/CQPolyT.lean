module

public import RingCSP.Sparse3.CQWhile
public import RingCSP.Sparse3.HMPolySet
public import RingCSP.ContSp.KSPolyT

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork QueryMachines RingCSP.ContSp

/-! ### Pure parts (copies of the `K7_*` lemmas of `RingCSP/ContSp/KSPolyT.lean`) -/

section Pure

variable {C γ : Type} [Enc C] [Enc γ]

private def CQPolyT_selF (s : DVS C γ) : γ ⊕ (DVS C γ ⊕ DVS C γ) :=
  bif s.2.2.1.isEmpty then Sum.inl s.2.2.2 else
    bif (decide (s.2.1.1 ≤ (s.2.2.1.headD ([], 0)).2) ||
        decide (s.2.1.2 ≤ (s.2.2.1.headD ([], 0)).1.length)) then
      Sum.inr (Sum.inl (s.1, (s.2.1, s.2.2.1.tail, s.2.2.2)))
    else Sum.inr (Sum.inr s)

omit [Enc C] [Enc γ] in
private theorem CQPolyT_sel_eq (s : DVS C γ) : dvSel s = CQPolyT_selF s := by
  unfold dvSel CQPolyT_selF
  rcases s with ⟨c, ⟨u, ℓ⟩, st, acc⟩
  rcases st with _ | ⟨⟨S, x⟩, rest⟩ <;> simp

private theorem CQPolyT_sel : PolyT (fun s : DVS C γ => dvSel s) :=
  (show PolyT (fun s : DVS C γ => CQPolyT_selF s) by unfold CQPolyT_selF; fun_prop).congr
    fun s => (CQPolyT_sel_eq s).symm

private theorem CQPolyT_ask : PolyT (fun s : DVS C γ => dvAsk s) := by
  unfold dvAsk dvTop; fun_prop

private theorem CQPolyT_ans : PolyT (fun p : DVS C γ × Bool => dvAns p) := by
  unfold dvAns; fun_prop

private theorem CQPolyT_no : PolyT (fun s : DVS C γ => dvNo s) := by
  unfold dvNo dvTop dvRest; fun_prop

private theorem CQPolyT_vin : PolyT (fun s : DVS C γ => dvVIn s) := by
  unfold dvVIn dvTop; fun_prop

private theorem CQPolyT_push : PolyT (fun p : DVS C γ × γ => dvPush p) := by
  unfold dvPush dvTop dvRest; fun_prop

private theorem CQPolyT_rootAsk : PolyT (fun a : C × ((ℕ × ℕ) × γ) => dvRootAsk a) := by
  unfold dvRootAsk; fun_prop

private theorem CQPolyT_start : PolyT (fun p : (C × ((ℕ × ℕ) × γ)) × Bool => dvStart p) := by
  unfold dvStart; fun_prop

private theorem CQPolyT_rootIn : PolyT (fun a : C × ((ℕ × ℕ) × γ) => dvRootIn a) := by
  unfold dvRootIn; fun_prop

private theorem CQPolyT_rootSt : PolyT (fun p : (C × ((ℕ × ℕ) × γ)) × γ => dvRootSt p) := by
  unfold dvRootSt; fun_prop

private theorem CQPolyT_cntUpd : PolyT (fun p : C × (List ℕ × CntAcc) => cntUpd p) := by
  unfold cntUpd; fun_prop

private theorem CQPolyT_cntIn :
    PolyT (fun a : C × ((ℕ × ℕ) × (List ℕ × List ℕ)) => cntIn a) := by
  unfold cntIn; fun_prop

private theorem CQPolyT_inl {α β : Type} [Enc α] [Enc β] : PolyT (Sum.inl : α → α ⊕ β) :=
  PolyT.inl' PolyT.id'

private theorem CQPolyT_inr {α β : Type} [Enc α] [Enc β] : PolyT (Sum.inr : β → α ⊕ β) :=
  PolyT.inr' PolyT.id'

end Pure

/-! ### The visitor and the count -/

section Visitor

variable {C γ : Type} [HasSize C] [Enc C] [Carried C] [HasSize γ] [Enc γ] [Carried γ]

private theorem CQPolyT_qO : Nonempty (QueryMachine.IsPolyQ (qO (C := C))) :=
  ⟨QueryMachine.IsPolyQ.query (by fun_prop)⟩

private theorem CQPolyT_body (V : QueryMachine (List ℕ) Bool (C × (List ℕ × γ)) γ)
    [QueryMachine.IsPolyQ V] : Nonempty (QueryMachine.IsPolyQ (dvBodyQ V)) := by
  obtain ⟨hO⟩ := CQPolyT_qO (C := C)
  have h1 : QueryMachine.IsPolyQ (QueryMachine.mapIn (dvAsk (C := C) (γ := γ)) qO) :=
    QueryMachine.IsPolyQ.mapIn CQPolyT_ask _
  have h2 : QueryMachine.IsPolyQ (QueryMachine.mapIn dvVIn V) :=
    QueryMachine.IsPolyQ.mapIn CQPolyT_vin _
  have h3 : IsPolyT (Stepped.ofFun (dvPush (C := C) (γ := γ))) := IsPolyT.ofFun CQPolyT_push
  have h3' : QueryMachine.IsPolyQ (QueryMachine.lift (Q := List ℕ) (A := Bool)
      (Stepped.ofFun (dvPush (C := C) (γ := γ)))) := QueryMachine.IsPolyQ.lift _
  have h4 : QueryMachine.IsPolyQ (QueryMachine.bind (QueryMachine.mapIn dvVIn V)
      (QueryMachine.lift (Stepped.ofFun dvPush))) := QueryMachine.IsPolyQ.bind _ _
  have h5 : IsPolyT (Stepped.ofFun (dvNo (C := C) (γ := γ))) := IsPolyT.ofFun CQPolyT_no
  have h5' : QueryMachine.IsPolyQ (QueryMachine.lift (Q := List ℕ) (A := Bool)
      (Stepped.ofFun (dvNo (C := C) (γ := γ)))) := QueryMachine.IsPolyQ.lift _
  have h6 : QueryMachine.IsPolyQ (QueryMachine.branch dvAns
      (QueryMachine.bind (QueryMachine.mapIn dvVIn V) (QueryMachine.lift (Stepped.ofFun dvPush)))
      (QueryMachine.lift (Stepped.ofFun dvNo))) := QueryMachine.IsPolyQ.branch _ _ CQPolyT_ans
  have hQ : QueryMachine.IsPolyQ (dvQueryQ V) := by
    unfold dvQueryQ; exact QueryMachine.IsPolyQ.bind _ _
  have hl : IsPolyT (Stepped.ofFun (Sum.inl : DVS C γ → DVS C γ ⊕ γ)) :=
    IsPolyT.ofFun CQPolyT_inl
  have hl' : QueryMachine.IsPolyQ (QueryMachine.lift (Q := List ℕ) (A := Bool)
      (Stepped.ofFun (Sum.inl : DVS C γ → DVS C γ ⊕ γ))) := QueryMachine.IsPolyQ.lift _
  have hr : IsPolyT (Stepped.ofFun (Sum.inr : γ → DVS C γ ⊕ γ)) := IsPolyT.ofFun CQPolyT_inr
  have hr' : QueryMachine.IsPolyQ (QueryMachine.lift (Q := List ℕ) (A := Bool)
      (Stepped.ofFun (Sum.inr : γ → DVS C γ ⊕ γ))) := QueryMachine.IsPolyQ.lift _
  have h7 : QueryMachine.IsPolyQ (QueryMachine.branch id
      (QueryMachine.lift (Q := List ℕ) (A := Bool)
        (Stepped.ofFun (Sum.inl : DVS C γ → DVS C γ ⊕ γ))) (dvQueryQ V)) :=
    QueryMachine.IsPolyQ.branch _ _ PolyT.id'
  unfold dvBodyQ
  exact ⟨QueryMachine.IsPolyQ.branch _ _ CQPolyT_sel⟩

theorem CQPolyT_dfsVisitQ (V : QueryMachine (List ℕ) Bool (C × (List ℕ × γ)) γ)
    [QueryMachine.IsPolyQ V] : Nonempty (QueryMachine.IsPolyQ (dfsVisitQ V)) := by
  obtain ⟨hO⟩ := CQPolyT_qO (C := C)
  obtain ⟨hB⟩ := CQPolyT_body V
  obtain ⟨hW⟩ := CQWhile_isPolyQ (dvBodyQ V)
  have h1 : QueryMachine.IsPolyQ (QueryMachine.mapIn (dvRootAsk (C := C) (γ := γ)) qO) :=
    QueryMachine.IsPolyQ.mapIn CQPolyT_rootAsk _
  have h2 : QueryMachine.IsPolyQ (QueryMachine.mapIn dvRootIn V) :=
    QueryMachine.IsPolyQ.mapIn CQPolyT_rootIn _
  have h3 : QueryMachine.IsPolyQ (QueryMachine.mapIn dvRootSt (qWhile (dvBodyQ V))) :=
    QueryMachine.IsPolyQ.mapIn CQPolyT_rootSt _
  have h4 : QueryMachine.IsPolyQ (QueryMachine.bind (QueryMachine.mapIn dvRootIn V)
      (QueryMachine.mapIn dvRootSt (qWhile (dvBodyQ V)))) := QueryMachine.IsPolyQ.bind _ _
  have h5 : IsPolyT (Stepped.ofFun fun a : C × ((ℕ × ℕ) × γ) => a.2.2) :=
    IsPolyT.ofFun (by fun_prop)
  have h5' : QueryMachine.IsPolyQ (QueryMachine.lift (Q := List ℕ) (A := Bool)
      (Stepped.ofFun fun a : C × ((ℕ × ℕ) × γ) => a.2.2)) := QueryMachine.IsPolyQ.lift _
  have h6 : QueryMachine.IsPolyQ (QueryMachine.branch dvStart
      (QueryMachine.bind (QueryMachine.mapIn dvRootIn V)
        (QueryMachine.mapIn dvRootSt (qWhile (dvBodyQ V))))
      (QueryMachine.lift (Q := List ℕ) (A := Bool)
        (Stepped.ofFun fun a : C × ((ℕ × ℕ) × γ) => a.2.2))) :=
    QueryMachine.IsPolyQ.branch _ _ CQPolyT_start
  unfold dfsVisitQ
  exact ⟨QueryMachine.IsPolyQ.bind _ _⟩

end Visitor

theorem CQPolyT_cntQ {C : Type} [HasSize C] [Enc C] [Carried C] :
    Nonempty (QueryMachine.IsPolyQ (cntQ (C := C))) := by
  have hV : IsPolyT (Stepped.ofFun (cntUpd (C := C))) := IsPolyT.ofFun CQPolyT_cntUpd
  have hV' : QueryMachine.IsPolyQ (QueryMachine.lift (Q := List ℕ) (A := Bool)
      (Stepped.ofFun (cntUpd (C := C)))) := QueryMachine.IsPolyQ.lift _
  obtain ⟨hD⟩ := CQPolyT_dfsVisitQ (QueryMachine.lift (Q := List ℕ) (A := Bool)
      (Stepped.ofFun (cntUpd (C := C))))
  have hI : QueryMachine.IsPolyQ (QueryMachine.mapIn (cntIn (C := C))
      (dfsVisitQ (QueryMachine.lift (Stepped.ofFun (cntUpd (C := C)))))) :=
    QueryMachine.IsPolyQ.mapIn CQPolyT_cntIn _
  unfold cntQ
  exact ⟨QueryMachine.IsPolyQ.mapOut _ (by fun_prop)⟩

/-! ### The containers -/

private theorem CQPolyT_aCnt : Nonempty (QueryMachine.IsPolyQ aCntQ) := by
  obtain ⟨hC⟩ := CQPolyT_cntQ (C := CP)
  have h1 : QueryMachine.IsPolyQ (QueryMachine.mapIn aIn1 (cntQ (C := CP))) :=
    QueryMachine.IsPolyQ.mapIn (by unfold aIn1; fun_prop) _
  have h2 : QueryMachine.IsPolyQ (QueryMachine.mapIn aIn2 (cntQ (C := CP))) :=
    QueryMachine.IsPolyQ.mapIn (by unfold aIn2; fun_prop) _
  have h3 : IsPolyT (Stepped.ofFun fun q : ((CP × List ℕ) × ℕ) × ℕ => q.1.2 - q.2) :=
    IsPolyT.ofFun (by fun_prop)
  have h3' : QueryMachine.IsPolyQ (QueryMachine.lift (Q := List ℕ) (A := Bool)
      (Stepped.ofFun fun q : ((CP × List ℕ) × ℕ) × ℕ => q.1.2 - q.2)) :=
    QueryMachine.IsPolyQ.lift _
  have h4 : QueryMachine.IsPolyQ (QueryMachine.bind (QueryMachine.mapIn aIn2 cntQ)
      (QueryMachine.lift (Q := List ℕ) (A := Bool)
        (Stepped.ofFun fun q : ((CP × List ℕ) × ℕ) × ℕ => q.1.2 - q.2))) :=
    QueryMachine.IsPolyQ.bind _ _
  have h5 : QueryMachine.IsPolyQ (QueryMachine.bind (QueryMachine.mapIn aIn1 cntQ)
      (QueryMachine.bind (QueryMachine.mapIn aIn2 cntQ)
        (QueryMachine.lift (Q := List ℕ) (A := Bool)
          (Stepped.ofFun fun q : ((CP × List ℕ) × ℕ) × ℕ => q.1.2 - q.2)))) :=
    QueryMachine.IsPolyQ.bind _ _
  have h6 : IsPolyT (Stepped.ofFun fun _ : CP × List ℕ => (0 : ℕ)) := IsPolyT.ofFun (by fun_prop)
  have h6' : QueryMachine.IsPolyQ (QueryMachine.lift (Q := List ℕ) (A := Bool)
      (Stepped.ofFun fun _ : CP × List ℕ => (0 : ℕ))) := QueryMachine.IsPolyQ.lift _
  unfold aCntQ
  exact ⟨QueryMachine.IsPolyQ.branch _ _ (by unfold aSel; fun_prop)⟩

private theorem CQPolyT_heavy : Nonempty (QueryMachine.IsPolyQ heavyQ) := by
  obtain ⟨hA⟩ := CQPolyT_aCnt
  have hL := HMPolySet_lins
  have h1 : QueryMachine.IsPolyQ (QueryMachine.mapIn hvIn aCntQ) :=
    QueryMachine.IsPolyQ.mapIn (by unfold hvIn; fun_prop) _
  have h2 : QueryMachine.IsPolyQ (QueryMachine.foldRange (fun q : (CP × List ℕ) × ℕ => q.1.1.1)
      (QueryMachine.mapIn hvIn aCntQ) hvG fun q => ((q.1.1, q.2), [])) :=
    QueryMachine.IsPolyQ.foldRange _ (by fun_prop) (by unfold hvG; fun_prop) (by fun_prop)
  unfold heavyQ
  exact ⟨QueryMachine.IsPolyQ.mapOut _ (by fun_prop)⟩

private theorem CQPolyT_hcont : Nonempty (QueryMachine.IsPolyQ hcontQ) := by
  obtain ⟨hA⟩ := CQPolyT_aCnt
  obtain ⟨hH⟩ := CQPolyT_heavy
  have h1 : IsPolyT (Stepped.ofFun (id : List ℕ → List ℕ)) := IsPolyT.ofFun PolyT.id'
  have h1' : QueryMachine.IsPolyQ (QueryMachine.lift (Q := List ℕ) (A := Bool)
      (Stepped.ofFun (id : List ℕ → List ℕ))) := QueryMachine.IsPolyQ.lift _
  have h2 : QueryMachine.IsPolyQ (QueryMachine.branch hcSel
      (QueryMachine.lift (Q := List ℕ) (A := Bool) (Stepped.ofFun (id : List ℕ → List ℕ)))
      heavyQ) := QueryMachine.IsPolyQ.branch _ _ (by unfold hcSel; fun_prop)
  unfold hcontQ
  exact ⟨QueryMachine.IsPolyQ.bind _ _⟩

private theorem CQPolyT_cv : Nonempty (QueryMachine.IsPolyQ cvQ) := by
  obtain ⟨hH⟩ := CQPolyT_hcont
  have hP := RingCSP.Sparse2.LPolyT_pickUpd
  have h1 : QueryMachine.IsPolyQ (QueryMachine.mapIn
      (fun p : CP × (List ℕ × CAcc) => (p.1, p.2.1)) hcontQ) :=
    QueryMachine.IsPolyQ.mapIn (by fun_prop) _
  have h2 : IsPolyT (Stepped.ofFun fun q : (CP × (List ℕ × CAcc)) × List ℕ =>
      RingCSP.Sparse2.pickUpd q.1.2.2 q.2) :=
    IsPolyT.ofFun (PolyT.comp
      (f := fun p : (ℕ × ℕ × Option (List ℕ)) × List ℕ => RingCSP.Sparse2.pickUpd p.1 p.2)
      (g := fun q : (CP × (List ℕ × CAcc)) × List ℕ => (q.1.2.2, q.2)) hP (by fun_prop))
  have h2' : QueryMachine.IsPolyQ (QueryMachine.lift (Q := List ℕ) (A := Bool)
      (Stepped.ofFun fun q : (CP × (List ℕ × CAcc)) × List ℕ =>
        RingCSP.Sparse2.pickUpd q.1.2.2 q.2)) :=
    QueryMachine.IsPolyQ.lift _
  have h3 : QueryMachine.IsPolyQ (QueryMachine.bind (QueryMachine.mapIn
      (fun p : CP × (List ℕ × CAcc) => (p.1, p.2.1)) hcontQ)
      (QueryMachine.lift (Q := List ℕ) (A := Bool)
        (Stepped.ofFun fun q : (CP × (List ℕ × CAcc)) × List ℕ =>
          RingCSP.Sparse2.pickUpd q.1.2.2 q.2))) :=
    QueryMachine.IsPolyQ.bind _ _
  have h4 : IsPolyT (Stepped.ofFun (id : CAcc → CAcc)) := IsPolyT.ofFun PolyT.id'
  have h4' : QueryMachine.IsPolyQ (QueryMachine.lift (Q := List ℕ) (A := Bool)
      (Stepped.ofFun (id : CAcc → CAcc))) := QueryMachine.IsPolyQ.lift _
  unfold cvQ
  exact ⟨QueryMachine.IsPolyQ.branch _ _ (by unfold cvSel; fun_prop)⟩

theorem CQPolyT_main : Nonempty (QueryMachine.IsPolyQ contListQ) := by
  obtain ⟨hV⟩ := CQPolyT_cv
  obtain ⟨hD⟩ := CQPolyT_dfsVisitQ cvQ
  have h1 : QueryMachine.IsPolyQ (QueryMachine.mapIn clIn (dfsVisitQ cvQ)) :=
    QueryMachine.IsPolyQ.mapIn (by unfold clIn; fun_prop) _
  unfold contListQ
  exact ⟨QueryMachine.IsPolyQ.mapOut _ (by fun_prop)⟩

end RingCSP.Sparse3
