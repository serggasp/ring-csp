module

public import RingCSP.Sparse2.PSDefs
public import RingCSP.Sparse2.LMPolyT
public import RingCSP.Sparse2.PPPolyT
public import RingCSP.ContSp.KSPolyT

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont

set_option maxHeartbeats 2000000 in
theorem PSPolyT_ctx : PolyT fun q : PSD × ℕ => psPpCtx q.1 q.2 := by
  unfold psPpCtx imgInst psN psDd psJ psPn psPN psPad psI piW piSets piWt hashP
  fun_prop

theorem PSPolyT_lc {γ : Type} [Enc γ] : PolyT fun z : PSC γ × List ℕ => psLc z.1.1 := by
  unfold psLc psN psDd psJ psRho psPN psFl psPad
  fun_prop

theorem PSPolyT_oracle {γ : Type} [Enc γ] [HasSize γ] [Carried γ] :
    Nonempty (IsPolyT (psOM (γ := γ))) := by
  obtain ⟨hP⟩ := PPPolyT_ppM
  have hF : PolyT fun p : (PSC γ × List ℕ) × List ℕ =>
      (psPpCtx p.1.1.1 p.1.1.2.1, psRho p.1.1.1, p.2) := by
    refine PolyT.prodMk ?_ (PolyT.prodMk ?_ ?_)
    · exact PSPolyT_ctx.comp (g := fun p : (PSC γ × List ℕ) × List ℕ => (p.1.1.1, p.1.1.2.1))
        (by fun_prop)
    · unfold psRho; fun_prop
    · fun_prop
  have hM : IsPolyT (Stepped.mapIn (fun p : (PSC γ × List ℕ) × List ℕ =>
      (psPpCtx p.1.1.1 p.1.1.2.1, psRho p.1.1.1, p.2)) ppM) := IsPolyT.mapIn hF
  have hG : PolyT fun r : ((PSC γ × List ℕ) × List ℕ) × Option (List ℕ) =>
      (match r.2 with
        | some Q => r.1.1.2.all Q.contains
        | none => false) := by
    have hAll : PolyT fun s : (((PSC γ × List ℕ) × List ℕ) × Option (List ℕ)) × List ℕ =>
        s.1.1.1.2.all s.2.contains :=
      PolyT.all (f := fun (s : (((PSC γ × List ℕ) × List ℕ) × Option (List ℕ)) × List ℕ) (v : ℕ) =>
        s.2.contains v) (by fun_prop) (by fun_prop)
    have h := PolyT.optionElim (o := fun r : ((PSC γ × List ℕ) × List ℕ) × Option (List ℕ) => r.2)
      (d := fun _ => false)
      (f := fun (r : ((PSC γ × List ℕ) × List ℕ) × Option (List ℕ)) (Q : List ℕ) =>
        r.1.1.2.all Q.contains)
      (by fun_prop) (by fun_prop) hAll
    exact h.congr fun r => by rcases r with ⟨r1, _ | Q⟩ <;> rfl
  have hO : IsPolyT (Stepped.ofFun fun r : ((PSC γ × List ℕ) × List ℕ) × Option (List ℕ) =>
      (match r.2 with
        | some Q => r.1.1.2.all Q.contains
        | none => false)) := IsPolyT.ofFun hG
  have hB : IsPolyT (Stepped.bind (Stepped.mapIn (fun p : (PSC γ × List ℕ) × List ℕ =>
      (psPpCtx p.1.1.1 p.1.1.2.1, psRho p.1.1.1, p.2)) ppM)
      (Stepped.ofFun fun r : ((PSC γ × List ℕ) × List ℕ) × Option (List ℕ) =>
        (match r.2 with
          | some Q => r.1.1.2.all Q.contains
          | none => false))) := IsPolyT.bind
  have hg : PolyT fun p : Bool × Bool => p.1 || p.2 := by
    fun_prop
  unfold psOM
  exact LMPolyT_fold (lcOf := fun z : PSC γ × List ℕ => psLc z.1.1) PSPolyT_lc
    (Stepped.bind (Stepped.mapIn (fun p : (PSC γ × List ℕ) × List ℕ =>
      (psPpCtx p.1.1.1 p.1.1.2.1, psRho p.1.1.1, p.2)) ppM)
      (Stepped.ofFun fun r : ((PSC γ × List ℕ) × List ℕ) × Option (List ℕ) =>
        (match r.2 with
          | some Q => r.1.1.2.all Q.contains
          | none => false))) hg (c₀ := fun _ => false) (PolyT.const false)

/-- `psDNP` is polynomial-time: at most `|pad|` multiplications by `⌈48 j/ρ⌉`. -/
theorem PSPolyT_dnp : PolyT fun p : List Unit × ℕ × ℕ × ℕ => psDNP p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hj : PolyT fun p : List Unit × ℕ × ℕ × ℕ => p.2.2.1 :=
    PolyT.fst (PolyT.snd (PolyT.snd PolyT.id'))
  have hr : PolyT fun p : List Unit × ℕ × ℕ × ℕ => p.2.2.2 :=
    PolyT.snd (PolyT.snd (PolyT.snd PolyT.id'))
  have hq : PolyT fun p : List Unit × ℕ × ℕ × ℕ => (48 * p.2.2.1 + p.2.2.2 - 1) / p.2.2.2 :=
    PolyT.div (PolyT.sub (PolyT.add (PolyT.mul (PolyT.const 48) hj) hr) (PolyT.const 1)) hr
  obtain ⟨t, ht, -, hlt⟩ := PolyT.len_bound hq
  have h : PolyT fun p : List Unit × ℕ × ℕ × ℕ =>
      (p.1.take p.2.1).foldl (fun a (_ : Unit) => (48 * p.2.2.1 + p.2.2.2 - 1) / p.2.2.2 * a) (2 ^ 14) := by
    refine PolyT.foldl_add (l := fun p : List Unit × ℕ × ℕ × ℕ => p.1.take p.2.1)
      (a := fun _ => 2 ^ 14)
      (g := fun (p : List Unit × ℕ × ℕ × ℕ) (a : ℕ) (_ : Unit) =>
        (48 * p.2.2.1 + p.2.2.2 - 1) / p.2.2.2 * a) (by fun_prop) (PolyT.const _) ?_
      ⟨t, ht, fun x c e _ => ?_⟩
    · exact PolyT.mul (hq.comp (g := fun r : (List Unit × ℕ × ℕ × ℕ) × ℕ × Unit => r.1) (by fun_prop))
        (by fun_prop)
    · have h1 := PolyT.len_mul_le ((48 * x.2.2.1 + x.2.2.2 - 1) / x.2.2.2) c
      have h2 := hlt x
      omega
  exact h.congr fun p => rfl

theorem PSPolyT_fold {β γ : Type} [Enc β] [HasSize β] [Carried β] [Enc γ] [HasSize γ] [Carried γ]
    (B : Stepped (PSC γ × List ℕ) β) [IsPolyT B] {g : γ → β → γ}
    (hg : PolyT fun p : γ × β => g p.1 p.2) : Nonempty (IsPolyT (psFoldM B g)) := by
  obtain ⟨hO⟩ := PSPolyT_oracle (γ := γ)
  obtain ⟨hK⟩ := contFoldSM_isPolyT (psOM (γ := γ)) B hg (c₀ := fun x : PSC γ => x.2.2)
    (by fun_prop)
  have hDN : PolyT fun s : PSC γ => psDNP (psPad s.1) (psDd s.1) (psJ s.1) (psRho s.1) :=
    PSPolyT_dnp.comp (g := fun s : PSC γ => (psPad s.1, psDd s.1, psJ s.1, psRho s.1))
      (by unfold psPad psDd psJ psRho; fun_prop)
  have hf : PolyT fun s : PSC γ => (s, ((piSets (psI s.1)).length, psRho s.1,
      psDNP (psPad s.1) (psDd s.1) (psJ s.1) (psRho s.1))) :=
    PolyT.prodMk PolyT.id' (PolyT.prodMk (by unfold piSets psI; fun_prop)
      (PolyT.prodMk (by unfold psRho; fun_prop) hDN))
  have hM : IsPolyT (Stepped.mapIn (fun s : PSC γ =>
      (s, ((piSets (psI s.1)).length, psRho s.1,
        psDNP (psPad s.1) (psDd s.1) (psJ s.1) (psRho s.1))))
      (contFoldSM (psOM (γ := γ)) B g fun x : PSC γ => x.2.2)) := IsPolyT.mapIn hf
  have hN : IsPolyT (Stepped.ofFun fun p : PSC γ × γ =>
      (Sum.inl (p.1.1, p.1.2.1 + 1, p.2) : PSC γ ⊕ γ)) := IsPolyT.ofFun (by fun_prop)
  have hBd : IsPolyT (Stepped.bind (Stepped.mapIn (fun s : PSC γ =>
      (s, ((piSets (psI s.1)).length, psRho s.1,
        psDNP (psPad s.1) (psDd s.1) (psJ s.1) (psRho s.1))))
      (contFoldSM (psOM (γ := γ)) B g fun x : PSC γ => x.2.2))
      (Stepped.ofFun fun p : PSC γ × γ => (Sum.inl (p.1.1, p.1.2.1 + 1, p.2) : PSC γ ⊕ γ))) :=
    IsPolyT.bind
  have hR : IsPolyT (Stepped.ofFun (Sum.inr : γ → PSC γ ⊕ γ)) := IsPolyT.ofFun (by fun_prop)
  have hsel : PolyT fun s : PSC γ =>
      (if s.2.1 < psHL s.1 then (Sum.inl s : PSC γ ⊕ γ) else Sum.inr s.2.2) := by
    unfold psHL psPn
    fun_prop
  have hS : IsPolyT (psStep B g) := by
    unfold psStep
    exact IsPolyT.branch hsel
  obtain ⟨hW⟩ := whileM_isPolyT (psStep B g)
  unfold psFoldM
  exact ⟨IsPolyT.mapIn (by fun_prop)⟩

private theorem PSPolyT_oi :
    PolyT fun p : List ℕ × ℕ => p.1.orderedInsert (· ≤ ·) p.2 := by
  refine (show PolyT fun p : List ℕ × ℕ => p.1.takeWhile (fun b => decide (b < p.2)) ++
      p.2 :: p.1.dropWhile (fun b => decide (b < p.2)) by fun_prop).congr ?_
  intro p; rw [List.orderedInsert_eq_take_drop]; simp

private theorem PSPolyT_len_oi (c : List ℕ) (a : ℕ) :
    len (c.orderedInsert (· ≤ ·) a) = len (a :: c) := by
  rw [len_list, len_list, ((List.perm_orderedInsert (· ≤ ·) a c).map _).sum_eq]

private theorem PSPolyT_isort_eq (l : List ℕ) :
    l.insertionSort (· ≤ ·) = l.reverse.foldl (fun c a => c.orderedInsert (· ≤ ·) a) [] := by
  rw [List.foldl_reverse]
  induction l with
  | nil => exact List.insertionSort_nil _
  | cons a l ih => simp [ih]

private theorem PSPolyT_isort {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).insertionSort (· ≤ ·) := by
  obtain ⟨s, hs, _, hls⟩ := PolyT.len_bound hl
  have h : PolyT fun x => (l x).reverse.foldl (fun c a => c.orderedInsert (· ≤ ·) a) [] := by
    refine PolyT.foldl_add (g := fun _ (c : List ℕ) (a : ℕ) => c.orderedInsert (· ≤ ·) a)
      (by fun_prop) (by fun_prop) ?_ ⟨fun n => s n + 2, hs.add (PB.const 2), ?_⟩
    · exact PolyT.comp (g := fun p : α × List ℕ × ℕ => (p.2.1, p.2.2)) PSPolyT_oi (by fun_prop)
    intro x c e he
    rw [List.mem_reverse] at he
    have := (len_le_of_mem he).trans (hls x)
    rw [PSPolyT_len_oi, len_cons]
    dsimp only
    omega
  exact h.congr fun x => (PSPolyT_isort_eq _).symm

theorem PSPolyT_sortB : Nonempty (IsPolyT sortB) := by
  unfold sortB
  exact ⟨IsPolyT.ofFun (PSPolyT_isort (l := fun p : PSC (ℕ × ℕ × Option (List ℕ)) × List ℕ => p.2)
    (by fun_prop))⟩

theorem PSPolyT_triv : PolyT psTriv := by
  unfold psTriv
  have hc : PolyT fun z : ℕ × ℕ × ℕ × ℕ × PI => decide ((piSets z.2.2.2.2).length < z.2.1) := by
    unfold piSets
    fun_prop
  exact PolyT.ite' (c := fun z : ℕ × ℕ × ℕ × ℕ × PI => (piSets z.2.2.2.2).length < z.2.1)
    hc (PolyT.const (Sum.inl () : Unit ⊕ (ℕ × ℕ × ℕ × ℕ × PI)))
    (PolyT.inr' (PolyT.id'))

set_option maxHeartbeats 2000000 in
theorem PSPolyT_core : Nonempty (IsPolyT psCoreM) := by
  obtain ⟨hP⟩ := primeFromM_isPolyT
  obtain ⟨hF⟩ := LMPolyT_fieldM
  obtain ⟨hS⟩ := PSPolyT_sortB
  have hpk : PolyT fun p : (ℕ × ℕ × Option (List ℕ)) × List ℕ => pickUpd p.1 p.2 := LPolyT_pickUpd
  obtain ⟨hFo⟩ := PSPolyT_fold sortB hpk
  have hN : PolyT fun z : ℕ × ℕ × ℕ × ℕ × PI =>
      psPadLen (psN (psD z) z.2.1) (psD z) z.2.2.1 := by
    unfold psPadLen psN psD piN
    fun_prop
  obtain ⟨hU⟩ := S2Basic_unaryM_isPolyT hN
  have hM1 : IsPolyT (Stepped.mapIn (fun q : (ℕ × ℕ × ℕ × ℕ × PI) × List Unit =>
      piN q.1.2.2.2.2 + 1) primeFromM) := IsPolyT.mapIn (by unfold piN; fun_prop)
  have hM2 : IsPolyT (Stepped.mapIn (fun q : ((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ =>
      psNin q.1.1) primeFromM) := IsPolyT.mapIn (by unfold psNin psN psD piN; fun_prop)
  have hM3 : IsPolyT (Stepped.mapIn (fun q : (((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ) × ℕ =>
      (q.1.1.2, lMu (psN (psD q.1.1.1) q.1.1.1.2.1) (psD q.1.1.1 * q.1.1.1.2.2.1))) fieldM) :=
    IsPolyT.mapIn (by unfold lMu psN psD piN; fun_prop)
  have hM4 : IsPolyT (Stepped.mapIn
      (fun q : ((((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ) × ℕ) × List Bool =>
        (((q.1.1.1.2, q.1.1.1.1.2.2.2.2, psD q.1.1.1.1, q.1.1.1.1.2.1, q.1.1.1.1.2.2.1,
            q.1.1.2, q.1.2, q.2) : PSD), ((q.1.1.1.1.2.2.2.1, 0, none) : ℕ × ℕ × Option (List ℕ))))
      (psFoldM sortB pickUpd)) := IsPolyT.mapIn (by unfold psD piN; fun_prop)
  have hM5 : IsPolyT (Stepped.mapOut (Stepped.mapIn
      (fun q : ((((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ) × ℕ) × List Bool =>
        (((q.1.1.1.2, q.1.1.1.1.2.2.2.2, psD q.1.1.1.1, q.1.1.1.1.2.1, q.1.1.1.1.2.2.1,
            q.1.1.2, q.1.2, q.2) : PSD), ((q.1.1.1.1.2.2.2.1, 0, none) : ℕ × ℕ × Option (List ℕ))))
      (psFoldM sortB pickUpd)) fun r => r.2.2) := IsPolyT.mapOut (by fun_prop)
  have hB3 := IsPolyT.bind (M := Stepped.mapIn
      (fun q : (((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ) × ℕ =>
        (q.1.1.2, lMu (psN (psD q.1.1.1) q.1.1.1.2.1) (psD q.1.1.1 * q.1.1.1.2.2.1))) fieldM)
    (N := Stepped.mapOut (Stepped.mapIn
      (fun q : ((((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ) × ℕ) × List Bool =>
        (((q.1.1.1.2, q.1.1.1.1.2.2.2.2, psD q.1.1.1.1, q.1.1.1.1.2.1, q.1.1.1.1.2.2.1,
            q.1.1.2, q.1.2, q.2) : PSD), ((q.1.1.1.1.2.2.2.1, 0, none) : ℕ × ℕ × Option (List ℕ))))
      (psFoldM sortB pickUpd)) fun r => r.2.2)
  have hB2 := IsPolyT.bind (M := Stepped.mapIn (fun q : ((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ =>
      psNin q.1.1) primeFromM) (N := Stepped.bind (Stepped.mapIn
      (fun q : (((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ) × ℕ =>
        (q.1.1.2, lMu (psN (psD q.1.1.1) q.1.1.1.2.1) (psD q.1.1.1 * q.1.1.1.2.2.1))) fieldM)
    (Stepped.mapOut (Stepped.mapIn
      (fun q : ((((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ) × ℕ) × List Bool =>
        (((q.1.1.1.2, q.1.1.1.1.2.2.2.2, psD q.1.1.1.1, q.1.1.1.1.2.1, q.1.1.1.1.2.2.1,
            q.1.1.2, q.1.2, q.2) : PSD), ((q.1.1.1.1.2.2.2.1, 0, none) : ℕ × ℕ × Option (List ℕ))))
      (psFoldM sortB pickUpd)) fun r => r.2.2))
  have hB1 := IsPolyT.bind (M := Stepped.mapIn (fun q : (ℕ × ℕ × ℕ × ℕ × PI) × List Unit =>
      piN q.1.2.2.2.2 + 1) primeFromM) (N := Stepped.bind (Stepped.mapIn
      (fun q : ((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ => psNin q.1.1) primeFromM)
    (Stepped.bind (Stepped.mapIn
      (fun q : (((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ) × ℕ =>
        (q.1.1.2, lMu (psN (psD q.1.1.1) q.1.1.1.2.1) (psD q.1.1.1 * q.1.1.1.2.2.1))) fieldM)
    (Stepped.mapOut (Stepped.mapIn
      (fun q : ((((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ) × ℕ) × List Bool =>
        (((q.1.1.1.2, q.1.1.1.1.2.2.2.2, psD q.1.1.1.1, q.1.1.1.1.2.1, q.1.1.1.1.2.2.1,
            q.1.1.2, q.1.2, q.2) : PSD), ((q.1.1.1.1.2.2.2.1, 0, none) : ℕ × ℕ × Option (List ℕ))))
      (psFoldM sortB pickUpd)) fun r => r.2.2)))
  have hB0 := IsPolyT.bind (M := RingCSP.Cont.Pack.unaryM fun z : ℕ × ℕ × ℕ × ℕ × PI =>
        psPadLen (psN (psD z) z.2.1) (psD z) z.2.2.1)
    (N := Stepped.bind (Stepped.mapIn (fun q : (ℕ × ℕ × ℕ × ℕ × PI) × List Unit =>
      piN q.1.2.2.2.2 + 1) primeFromM) (Stepped.bind (Stepped.mapIn
      (fun q : ((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ => psNin q.1.1) primeFromM)
    (Stepped.bind (Stepped.mapIn
      (fun q : (((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ) × ℕ =>
        (q.1.1.2, lMu (psN (psD q.1.1.1) q.1.1.1.2.1) (psD q.1.1.1 * q.1.1.1.2.2.1))) fieldM)
    (Stepped.mapOut (Stepped.mapIn
      (fun q : ((((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ) × ℕ) × List Bool =>
        (((q.1.1.1.2, q.1.1.1.1.2.2.2.2, psD q.1.1.1.1, q.1.1.1.1.2.1, q.1.1.1.1.2.2.1,
            q.1.1.2, q.1.2, q.2) : PSD), ((q.1.1.1.1.2.2.2.1, 0, none) : ℕ × ℕ × Option (List ℕ))))
      (psFoldM sortB pickUpd)) fun r => r.2.2))))
  have hOf : IsPolyT (Stepped.ofFun fun _ : Unit => (none : Option (List ℕ))) :=
    IsPolyT.ofFun (PolyT.const _)
  unfold psCoreM
  exact ⟨IsPolyT.branch PSPolyT_triv⟩

theorem PSPolyT_top : Nonempty (IsPolyT psTopM) := by
  obtain ⟨hC⟩ := PSPolyT_core
  have hl : PolyT fun x : List Bool => RingCSP.Group3.decNats x := RingCSP.Group3.decNats_polyT
  have h1 : PolyT fun x : List Bool => (RingCSP.Group3.decNats x).headD 0 :=
    PolyT.headD hl (PolyT.const 0)
  have h2 : PolyT fun x : List Bool => (RingCSP.Group3.decNats x).getD 1 0 :=
    PolyT.getD hl (PolyT.const 1) (PolyT.const 0)
  have h3 : PolyT fun x : List Bool => (RingCSP.Group3.decNats x).getD 2 0 :=
    PolyT.getD hl (PolyT.const 2) (PolyT.const 0)
  have h4 : PolyT fun x : List Bool => (RingCSP.Group3.decNats x).getD 3 0 :=
    PolyT.getD hl (PolyT.const 3) (PolyT.const 0)
  have h5 : PolyT fun x : List Bool => RingCSP.Cont.parseSC ((RingCSP.Group3.decNats x).drop 4) :=
    RingCSP.Cont.parseSC_polyT.comp (PolyT.drop (PolyT.const 4) hl)
  have hPre : PolyT psPre :=
    (PolyT.prodMk h1 (PolyT.prodMk h2 (PolyT.prodMk h3 (PolyT.prodMk h4 h5)))).congr fun x => rfl
  have hOpt : PolyT optListWord := by
    have h : PolyT fun o : Option (List ℕ) => o.elim ([] : List Bool) (fun l => true :: encNats l) :=
      PolyT.optionElim (o := fun o : Option (List ℕ) => o) (d := fun _ => ([] : List Bool))
        (f := fun (_ : Option (List ℕ)) (l : List ℕ) => (true :: encNats l : List Bool))
        PolyT.id' (PolyT.const []) (PolyT.cons' (PolyT.const true)
          (RingCSP.Cont.encNats_polyT.comp (g := fun p : Option (List ℕ) × List ℕ => p.2) (by fun_prop)))
    exact h.congr fun o => by cases o <;> rfl
  have : IsPolyT (Stepped.mapIn psPre psCoreM) := IsPolyT.mapIn hPre
  unfold psTopM
  exact ⟨IsPolyT.mapOut hOpt⟩

end RingCSP.Sparse2
