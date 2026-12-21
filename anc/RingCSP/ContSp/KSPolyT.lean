module

public import RingCSP.ContSp.WhileRuns
public import RingCSP.ContSp.KSDefs
public import RingCSP.Cont.KMContsPoly

@[expose] public section

namespace RingCSP.ContSp

open Groundwork RingCSP.Cont

/-! ### Pure parts: closure facts -/

private theorem K7_oi : PolyT fun p : List ℕ × ℕ => p.1.orderedInsert (· ≤ ·) p.2 := by
  refine (show PolyT fun p : List ℕ × ℕ => p.1.takeWhile (fun b => decide (b < p.2)) ++
      p.2 :: p.1.dropWhile (fun b => decide (b < p.2)) by fun_prop).congr ?_
  intro p; rw [List.orderedInsert_eq_take_drop]; simp

private theorem K7_oiS {α : Type} [Enc α] {l : α → List ℕ} {a : α → ℕ} (hl : PolyT l)
    (ha : PolyT a) : PolyT (fun x => (l x).orderedInsert (· ≤ ·) (a x)) :=
  PolyT.comp (f := fun p : List ℕ × ℕ => p.1.orderedInsert (· ≤ ·) p.2) K7_oi
    (PolyT.prodMk hl ha)

section Pure

variable {C γ : Type} [Enc C] [Enc γ]

/-! #### The depth-first visitor -/

private def K7_selF (s : DVS C γ) : γ ⊕ (DVS C γ ⊕ DVS C γ) :=
  bif s.2.2.1.isEmpty then Sum.inl s.2.2.2 else
    bif (decide (s.2.1.1 ≤ (s.2.2.1.headD ([], 0)).2) ||
        decide (s.2.1.2 ≤ (s.2.2.1.headD ([], 0)).1.length)) then
      Sum.inr (Sum.inl (s.1, (s.2.1, s.2.2.1.tail, s.2.2.2)))
    else Sum.inr (Sum.inr s)

omit [Enc C] [Enc γ] in
private theorem K7_sel_eq (s : DVS C γ) : dvSel s = K7_selF s := by
  unfold dvSel K7_selF
  rcases s with ⟨c, ⟨u, ℓ⟩, st, acc⟩
  rcases st with _ | ⟨⟨S, x⟩, rest⟩ <;> simp

private theorem K7_sel : PolyT (fun s : DVS C γ => dvSel s) :=
  (show PolyT (fun s : DVS C γ => K7_selF s) by unfold K7_selF; fun_prop).congr
    fun s => (K7_sel_eq s).symm

private theorem K7_ask : PolyT (fun s : DVS C γ => dvAsk s) := by
  unfold dvAsk dvTop; fun_prop

private theorem K7_ans : PolyT (fun p : DVS C γ × Bool => dvAns p) := by
  unfold dvAns; fun_prop

private theorem K7_no : PolyT (fun s : DVS C γ => dvNo s) := by
  unfold dvNo dvTop dvRest; fun_prop

private theorem K7_vin : PolyT (fun s : DVS C γ => dvVIn s) := by
  unfold dvVIn dvTop; fun_prop

private theorem K7_push : PolyT (fun p : DVS C γ × γ => dvPush p) := by
  unfold dvPush dvTop dvRest; fun_prop

private theorem K7_rootAsk : PolyT (fun a : C × ((ℕ × ℕ) × γ) => dvRootAsk a) := by
  unfold dvRootAsk; fun_prop

private theorem K7_start : PolyT (fun p : (C × ((ℕ × ℕ) × γ)) × Bool => dvStart p) := by
  unfold dvStart; fun_prop

private theorem K7_rootIn : PolyT (fun a : C × ((ℕ × ℕ) × γ) => dvRootIn a) := by
  unfold dvRootIn; fun_prop

private theorem K7_rootSt : PolyT (fun p : (C × ((ℕ × ℕ) × γ)) × γ => dvRootSt p) := by
  unfold dvRootSt; fun_prop

/-! #### Degrees -/

private theorem K7_cntUpd : PolyT (fun p : C × (List ℕ × CntAcc) => cntUpd p) := by
  unfold cntUpd; fun_prop

private theorem K7_cntIn :
    PolyT (fun a : C × ((ℕ × ℕ) × (List ℕ × List ℕ)) => cntIn a) := by
  unfold cntIn; fun_prop

/-! #### The active elements -/

private theorem K7_actSel : PolyT (fun s : AS C => actSel s) := by
  unfold actSel; fun_prop

private theorem K7_actAsk : PolyT (fun s : AS C => actAsk s) := by
  unfold actAsk
  exact PolyT.prodMk (by fun_prop) (K7_oiS (by fun_prop) (by fun_prop))

private theorem K7_actUpd : PolyT (fun p : AS C × Bool => actUpd p) := by
  unfold actUpd; fun_prop

/-! #### The choice -/

private theorem K7_chSel : PolyT (fun s : CS C => chSel s) := by
  refine (show PolyT (fun s : CS C =>
      (bif s.2.2.1.isEmpty then Sum.inl s.2.2.2 else Sum.inr s :
        Option (ℕ × ℕ) ⊕ CS C)) by fun_prop).congr fun s => ?_
  rcases s with ⟨c, f, l, o⟩
  rcases l with _ | ⟨_, _⟩ <;> rfl

private theorem K7_chCnt : PolyT (fun s : CS C => chCnt s) := by
  unfold chCnt
  exact PolyT.prodMk (by fun_prop)
    (PolyT.prodMk (by fun_prop)
      (PolyT.prodMk (K7_oiS (by fun_prop) (by fun_prop)) (by fun_prop)))

private def K7_chBestF (p : ℕ × ℕ × Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  p.2.2.elim (some (p.1, p.2.1)) fun w => if p.2.1 < w.2 then some (p.1, p.2.1) else some w

private theorem K7_chBest : PolyT (fun p : ℕ × ℕ × Option (ℕ × ℕ) => chBest p.1 p.2.1 p.2.2) :=
  (show PolyT (fun p : ℕ × ℕ × Option (ℕ × ℕ) => K7_chBestF p) by
    unfold K7_chBestF; fun_prop).congr fun p => by
      rcases p with ⟨v, dg, o⟩
      rcases o with _ | ⟨w1, w2⟩ <;> rfl

private theorem K7_chUpd : PolyT (fun p : CS C × ℕ => chUpd p) := by
  have h := PolyT.comp (f := fun q : ℕ × ℕ × Option (ℕ × ℕ) => chBest q.1 q.2.1 q.2.2)
    (g := fun p : CS C × ℕ => (p.1.2.2.1.headD 0, p.2, p.1.2.2.2)) K7_chBest (by fun_prop)
  unfold chUpd
  exact PolyT.inl' (PolyT.prodMk (by fun_prop)
    (PolyT.prodMk (by fun_prop) (PolyT.prodMk (by fun_prop) h)))

/-! #### Algorithm 1 -/

private theorem K7_rsFRD : PolyT (fun s : RS C => rsFRD s) := by
  unfold rsFRD; fun_prop

private theorem K7_rSel : PolyT (fun p : RS C × List ℕ => rSel p) := by
  unfold rSel; fun_prop

private def K7_rUpdV (p : (RS C × List ℕ) × Option ℕ) (v : ℕ) : RS C ⊕ List ℕ :=
  bif p.1.1.2.2.1.contains v then
    Sum.inl (p.1.1.1, (p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2.1.orderedInsert (· ≤ ·) v,
      p.1.1.2.2.2.2))
  else Sum.inl (p.1.1.1, (p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2.1, v :: p.1.1.2.2.2.2))

private theorem K7_rUpd : PolyT (fun p : (RS C × List ℕ) × Option ℕ => rUpd p) := by
  refine (PolyT.optionElim (o := fun p : (RS C × List ℕ) × Option ℕ => p.2)
    (d := fun p : (RS C × List ℕ) × Option ℕ =>
      (Sum.inr (p.1.1.2.2.2.1 ++ p.1.2) : RS C ⊕ List ℕ))
    (f := fun (p : (RS C × List ℕ) × Option ℕ) (v : ℕ) => K7_rUpdV p v)
    (by fun_prop) (by fun_prop) ?_).congr ?_
  · show PolyT (fun q : ((RS C × List ℕ) × Option ℕ) × ℕ => K7_rUpdV q.1 q.2)
    have hO : PolyT (fun q : ((RS C × List ℕ) × Option ℕ) × ℕ =>
        q.1.1.1.2.2.2.1.orderedInsert (· ≤ ·) q.2) := K7_oiS (by fun_prop) (by fun_prop)
    unfold K7_rUpdV
    fun_prop
  · rintro ⟨q, o⟩
    rcases o with _ | v
    · rfl
    · simp only [rUpd, K7_rUpdV, Option.elim]
      cases h : q.1.2.2.1.contains v <;> simp

/-! #### The outer search -/

private theorem K7_outSel : PolyT (fun p : C × (List ℕ × OAcc γ) => outSel p) := by
  unfold outSel; fun_prop

private theorem K7_outAlgIn : PolyT (fun p : C × (List ℕ × OAcc γ) => outAlgIn p) := by
  unfold outAlgIn; fun_prop

private theorem K7_contIn {c₀ : C → γ} (hc : PolyT c₀) :
    PolyT (fun a : C × (ℕ × ℕ × ℕ) => contIn c₀ a) := by
  unfold contIn
  exact PolyT.prodMk (by fun_prop) (PolyT.prodMk (PolyT.prodMk (by fun_prop) (by fun_prop))
    (PolyT.prodMk (by fun_prop) (PolyT.comp hc (by fun_prop))))

/-! #### Generic sum injections -/

private theorem K7_inl {α β : Type} [Enc α] [Enc β] : PolyT (Sum.inl : α → α ⊕ β) :=
  PolyT.inl' PolyT.id'

private theorem K7_inr {α β : Type} [Enc α] [Enc β] : PolyT (Sum.inr : β → α ⊕ β) :=
  PolyT.inr' PolyT.id'

end Pure

/-! ### Machines -/

/-- The query of the depth-first visitor. -/
private theorem K7_query {C γ : Type} [HasSize C] [Enc C] [Carried C] [HasSize γ] [Enc γ]
    [Carried γ] (O : Stepped (C × List ℕ) Bool) [IsPolyT O] (V : Stepped (C × (List ℕ × γ)) γ)
    [IsPolyT V] : Nonempty (IsPolyT (dvQuery O V)) := by
  have hA : PolyT (fun s : DVS C γ => dvAsk s) := K7_ask
  have hV : PolyT (fun s : DVS C γ => dvVIn s) := K7_vin
  have hN : PolyT (fun s : DVS C γ => dvNo s) := K7_no
  have hP : PolyT (fun p : DVS C γ × γ => dvPush p) := K7_push
  have h1 : IsPolyT (Stepped.mapIn dvAsk O) := IsPolyT.mapIn hA
  have h2 : IsPolyT (Stepped.mapIn dvVIn V) := IsPolyT.mapIn hV
  have h3 : IsPolyT (Stepped.ofFun dvPush) := IsPolyT.ofFun hP
  have h4 : IsPolyT (Stepped.bind (Stepped.mapIn dvVIn V) (Stepped.ofFun dvPush)) :=
    IsPolyT.bind
  have h5 : IsPolyT (Stepped.ofFun dvNo) := IsPolyT.ofFun hN
  have h6 : IsPolyT (Stepped.branch dvAns (Stepped.bind (Stepped.mapIn dvVIn V)
      (Stepped.ofFun dvPush)) (Stepped.ofFun dvNo)) := IsPolyT.branch K7_ans
  unfold dvQuery
  exact ⟨IsPolyT.bind⟩

/-- The body of the visitor loop. -/
private theorem K7_body {C γ : Type} [HasSize C] [Enc C] [Carried C] [HasSize γ] [Enc γ]
    [Carried γ] (O : Stepped (C × List ℕ) Bool) [IsPolyT O] (V : Stepped (C × (List ℕ × γ)) γ)
    [IsPolyT V] : Nonempty (IsPolyT (dvBody O V)) := by
  obtain ⟨hQ⟩ := K7_query O V
  have : IsPolyT (dvQuery O V) := hQ
  have hl : IsPolyT (Stepped.ofFun (Sum.inl : DVS C γ → DVS C γ ⊕ γ)) := IsPolyT.ofFun K7_inl
  have h1 : IsPolyT (Stepped.branch id (Stepped.ofFun (Sum.inl : DVS C γ → DVS C γ ⊕ γ))
      (dvQuery O V)) := IsPolyT.branch PolyT.id'
  have h2 : IsPolyT (Stepped.ofFun (Sum.inr : γ → DVS C γ ⊕ γ)) :=
    IsPolyT.ofFun K7_inr
  unfold dvBody
  exact ⟨IsPolyT.branch K7_sel⟩

/-- The loop of the visitor. -/
private theorem K7_loop {C γ : Type} [HasSize C] [Enc C] [Carried C] [HasSize γ] [Enc γ]
    [Carried γ] (O : Stepped (C × List ℕ) Bool) [IsPolyT O] (V : Stepped (C × (List ℕ × γ)) γ)
    [IsPolyT V] : Nonempty (IsPolyT (dvLoop O V)) := by
  obtain ⟨hB⟩ := K7_body O V
  unfold dvLoop
  exact whileM_isPolyT (dvBody O V)

/-- **K7.** The depth-first visitor is `IsPolyT`. -/
theorem dfsVisitM_isPolyT {C γ : Type} [HasSize C] [Enc C] [Carried C] [HasSize γ] [Enc γ]
    [Carried γ] (O : Stepped (C × List ℕ) Bool) [IsPolyT O]
    (V : Stepped (C × (List ℕ × γ)) γ) [IsPolyT V] :
    Nonempty (IsPolyT (dfsVisitM O V)) := by
  obtain ⟨hL⟩ := K7_loop O V
  have : IsPolyT (dvLoop O V) := hL
  have h1 : IsPolyT (Stepped.mapIn dvRootAsk O) := IsPolyT.mapIn (K7_rootAsk (C := C) (γ := γ))
  have h2 : IsPolyT (Stepped.mapIn dvRootIn V) := IsPolyT.mapIn (K7_rootIn (C := C) (γ := γ))
  have h3 : IsPolyT (Stepped.mapIn dvRootSt (dvLoop O V)) :=
    IsPolyT.mapIn (K7_rootSt (C := C) (γ := γ))
  have h4 : IsPolyT (Stepped.bind (Stepped.mapIn dvRootIn V)
      (Stepped.mapIn dvRootSt (dvLoop O V))) := IsPolyT.bind
  have h5 : IsPolyT (Stepped.ofFun (fun a : C × ((ℕ × ℕ) × γ) => a.2.2)) :=
    IsPolyT.ofFun (by fun_prop)
  have h6 : IsPolyT (Stepped.branch dvStart (Stepped.bind (Stepped.mapIn dvRootIn V)
      (Stepped.mapIn dvRootSt (dvLoop O V))) (Stepped.ofFun (fun a : C × ((ℕ × ℕ) × γ) => a.2.2))) :=
    IsPolyT.branch K7_start
  unfold dfsVisitM
  exact ⟨IsPolyT.bind⟩

/-- The counting machine. -/
private theorem K7_cnt {C : Type} [HasSize C] [Enc C] [Carried C]
    (O : Stepped (C × List ℕ) Bool) [IsPolyT O] : Nonempty (IsPolyT (cntM O)) := by
  have hV : IsPolyT (Stepped.ofFun (cntUpd (C := C))) := IsPolyT.ofFun K7_cntUpd
  obtain ⟨hD⟩ := dfsVisitM_isPolyT O (Stepped.ofFun (cntUpd (C := C)))
  have : IsPolyT (dfsVisitM O (Stepped.ofFun (cntUpd (C := C)))) := hD
  have hI : IsPolyT (Stepped.mapIn (cntIn (C := C))
      (dfsVisitM O (Stepped.ofFun (cntUpd (C := C))))) := IsPolyT.mapIn K7_cntIn
  unfold cntM
  exact ⟨IsPolyT.mapOut (by fun_prop)⟩

/-- The active-set machine. -/
private theorem K7_act {C : Type} [HasSize C] [Enc C] [Carried C]
    (O : Stepped (C × List ℕ) Bool) [IsPolyT O] : Nonempty (IsPolyT (actM O)) := by
  have h1 : IsPolyT (Stepped.mapIn (actAsk (C := C)) O) := IsPolyT.mapIn K7_actAsk
  have h2 : IsPolyT (Stepped.ofFun (actUpd (C := C))) := IsPolyT.ofFun K7_actUpd
  have h3 : IsPolyT (Stepped.bind (Stepped.mapIn actAsk O) (Stepped.ofFun actUpd)) :=
    IsPolyT.bind
  have hl : IsPolyT (Stepped.ofFun (Sum.inl : AS C → AS C ⊕ List ℕ)) := IsPolyT.ofFun K7_inl
  have h4 : IsPolyT (Stepped.branch id (Stepped.ofFun (Sum.inl : AS C → AS C ⊕ List ℕ))
      (Stepped.bind (Stepped.mapIn actAsk O) (Stepped.ofFun actUpd))) := IsPolyT.branch PolyT.id'
  have h5 : IsPolyT (Stepped.ofFun (Sum.inr : List ℕ → AS C ⊕ List ℕ)) := IsPolyT.ofFun K7_inr
  have hB : IsPolyT (actBody O) := IsPolyT.branch K7_actSel
  obtain ⟨hW⟩ := whileM_isPolyT (actBody O)
  unfold actM
  exact ⟨IsPolyT.mapIn (by fun_prop)⟩

/-- The choice machine. -/
private theorem K7_choose {C : Type} [HasSize C] [Enc C] [Carried C]
    (O : Stepped (C × List ℕ) Bool) [IsPolyT O] : Nonempty (IsPolyT (chooseM O)) := by
  obtain ⟨hC⟩ := K7_cnt O
  have : IsPolyT (cntM O) := hC
  have h1 : IsPolyT (Stepped.mapIn chCnt (cntM O)) := IsPolyT.mapIn (K7_chCnt (C := C))
  have hU : IsPolyT (Stepped.ofFun (chUpd (C := C))) := IsPolyT.ofFun K7_chUpd
  have hI : IsPolyT (Stepped.ofFun (Sum.inr : Option (ℕ × ℕ) → CS C ⊕ Option (ℕ × ℕ))) :=
    IsPolyT.ofFun K7_inr
  have h2 : IsPolyT (Stepped.bind (Stepped.mapIn chCnt (cntM O)) (Stepped.ofFun chUpd)) :=
    IsPolyT.bind
  have h3 : IsPolyT (chBody O) := IsPolyT.branch (K7_chSel (C := C))
  obtain ⟨hW⟩ := whileM_isPolyT (chBody O)
  have h4 : IsPolyT (Stepped.mapIn (fun a : C × (FRD × List ℕ) => (a.1, (a.2.1, a.2.2, none)))
      (whileM (chBody O))) := IsPolyT.mapIn (by fun_prop)
  unfold chooseM
  exact ⟨IsPolyT.mapOut (PolyT.optionMap (f := fun _ (p : ℕ × ℕ) => p.1)
    (o := fun o : Option (ℕ × ℕ) => o) (by fun_prop) PolyT.id')⟩

/-- One round of Algorithm 1. -/
private theorem K7_round {C : Type} [HasSize C] [Enc C] [Carried C]
    (O : Stepped (C × List ℕ) Bool) [IsPolyT O] : Nonempty (IsPolyT (roundBody O)) := by
  obtain ⟨hA⟩ := K7_act O
  have : IsPolyT (actM O) := hA
  obtain ⟨hC⟩ := K7_choose O
  have : IsPolyT (chooseM O) := hC
  have h1 : IsPolyT (Stepped.mapIn (fun s : RS C => (s.1, rsFRD s)) (actM O)) :=
    IsPolyT.mapIn (PolyT.prodMk (by fun_prop) K7_rsFRD)
  have h2 : IsPolyT (Stepped.mapIn (fun p : RS C × List ℕ => (p.1.1, (rsFRD p.1, p.2)))
      (chooseM O)) := IsPolyT.mapIn (PolyT.prodMk (by fun_prop)
        (PolyT.prodMk (PolyT.comp K7_rsFRD (by fun_prop)) (by fun_prop)))
  have hRU : IsPolyT (Stepped.ofFun (rUpd (C := C))) := IsPolyT.ofFun K7_rUpd
  have h3 : IsPolyT (Stepped.bind (Stepped.mapIn (fun p : RS C × List ℕ =>
      (p.1.1, (rsFRD p.1, p.2))) (chooseM O)) (Stepped.ofFun rUpd)) := IsPolyT.bind
  have h4 : IsPolyT (Stepped.ofFun (fun p : RS C × List ℕ =>
      (Sum.inr (p.1.2.2.2.1 ++ p.2) : RS C ⊕ List ℕ))) :=
    IsPolyT.ofFun (PolyT.inr' (by fun_prop))
  have h5 : IsPolyT (Stepped.branch rSel (Stepped.bind (Stepped.mapIn (fun p : RS C × List ℕ =>
      (p.1.1, (rsFRD p.1, p.2))) (chooseM O)) (Stepped.ofFun rUpd))
      (Stepped.ofFun (fun p : RS C × List ℕ =>
        (Sum.inr (p.1.2.2.2.1 ++ p.2) : RS C ⊕ List ℕ)))) := IsPolyT.branch K7_rSel
  unfold roundBody
  exact ⟨IsPolyT.bind⟩

/-- **K7.** Algorithm 1 is `IsPolyT`. -/
theorem algM_isPolyT {C : Type} [HasSize C] [Enc C] [Carried C]
    (O : Stepped (C × List ℕ) Bool) [IsPolyT O] : Nonempty (IsPolyT (algM O)) := by
  obtain ⟨hR⟩ := K7_round O
  have : IsPolyT (roundBody O) := hR
  obtain ⟨hW⟩ := whileM_isPolyT (roundBody O)
  unfold algM
  exact ⟨IsPolyT.mapIn (by fun_prop)⟩

/-- The fold step of the outer search. -/
private theorem K7_outFold {C γ β : Type} [Enc C] [Enc γ] [Enc β] {g : γ → β → γ}
    (hg : PolyT fun p : γ × β => g p.1 p.2) :
    PolyT (fun r : ((C × (List ℕ × OAcc γ)) × List ℕ) × β => outFold g r) := by
  unfold outFold
  have h1 : PolyT (fun r : ((C × (List ℕ × OAcc γ)) × List ℕ) × β => r.1.1.2.2.1) := by fun_prop
  have h2 : PolyT (fun r : ((C × (List ℕ × OAcc γ)) × List ℕ) × β => (r.1.1.2.2.2, r.2)) := by
    fun_prop
  exact PolyT.prodMk h1 (PolyT.comp (f := fun p : γ × β => g p.1 p.2) hg h2)

/-- The visitor of the outer search. -/
private theorem K7_outV {C β γ : Type} [HasSize C] [Enc C] [Carried C] [HasSize β] [Enc β]
    [Carried β] [HasSize γ] [Enc γ] [Carried γ] (O : Stepped (C × List ℕ) Bool) [IsPolyT O]
    (B : Stepped (C × List ℕ) β) [IsPolyT B] {g : γ → β → γ}
    (hg : PolyT fun p : γ × β => g p.1 p.2) : Nonempty (IsPolyT (outV O B g)) := by
  obtain ⟨hA⟩ := algM_isPolyT O
  have : IsPolyT (algM O) := hA
  have h1 : IsPolyT (Stepped.mapIn outAlgIn (algM O)) :=
    IsPolyT.mapIn (K7_outAlgIn (C := C) (γ := γ))
  have h2 : IsPolyT (Stepped.mapIn (fun q : (C × (List ℕ × OAcc γ)) × List ℕ => (q.1.1, q.2)) B) :=
    IsPolyT.mapIn (by fun_prop)
  have h3 : IsPolyT (Stepped.ofFun (outFold g)) := IsPolyT.ofFun (K7_outFold (C := C) hg)
  have h4 : IsPolyT (Stepped.bind (Stepped.mapIn (fun q : (C × (List ℕ × OAcc γ)) × List ℕ =>
      (q.1.1, q.2)) B) (Stepped.ofFun (outFold g))) := IsPolyT.bind
  have h5 : IsPolyT (Stepped.bind (Stepped.mapIn outAlgIn (algM O)) (Stepped.bind
      (Stepped.mapIn (fun q : (C × (List ℕ × OAcc γ)) × List ℕ => (q.1.1, q.2)) B)
      (Stepped.ofFun (outFold g)))) := IsPolyT.bind
  have h6 : IsPolyT (Stepped.ofFun (id : OAcc γ → OAcc γ)) := IsPolyT.ofFun PolyT.id'
  have h7 : IsPolyT (Stepped.branch outSel (Stepped.bind (Stepped.mapIn outAlgIn (algM O))
      (Stepped.bind (Stepped.mapIn (fun q : (C × (List ℕ × OAcc γ)) × List ℕ => (q.1.1, q.2)) B)
      (Stepped.ofFun (outFold g)))) (Stepped.ofFun (id : OAcc γ → OAcc γ))) :=
    IsPolyT.branch K7_outSel
  unfold outV
  exact ⟨h7⟩

/-- **K7.** The container fold is `IsPolyT` (hypotheses of `contFoldM_isPolyT`). -/
theorem contFoldSM_isPolyT {C β γ : Type} [HasSize C] [Enc C] [Carried C] [HasSize β] [Enc β]
    [Carried β] [HasSize γ] [Enc γ] [Carried γ] (O : Stepped (C × List ℕ) Bool) [IsPolyT O]
    (B : Stepped (C × List ℕ) β) [IsPolyT B] {g : γ → β → γ} {c₀ : C → γ}
    (hg : PolyT fun p : γ × β => g p.1 p.2) (hc : PolyT c₀) :
    Nonempty (IsPolyT (contFoldSM O B g c₀)) := by
  obtain ⟨hV⟩ := K7_outV O B hg
  have : IsPolyT (outV O B g) := hV
  obtain ⟨hD⟩ := dfsVisitM_isPolyT O (outV O B g)
  have : IsPolyT (dfsVisitM O (outV O B g)) := hD
  have hI : IsPolyT (Stepped.mapIn (contIn c₀) (dfsVisitM O (outV O B g))) :=
    IsPolyT.mapIn (K7_contIn hc)
  unfold contFoldSM
  exact ⟨IsPolyT.mapOut (by fun_prop)⟩

end RingCSP.ContSp
