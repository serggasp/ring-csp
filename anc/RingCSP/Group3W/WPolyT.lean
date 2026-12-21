module

public import RingCSP.Group3W.WLeafPolyT
public import RingCSP.Alg.PolyTNode
public import RingCSP.Alg.EvalPolyT
public import ToTuring.Poly.Basic

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSP.Front RingCSP.Alg

open Groundwork.PolyT RingCSP.Alg.PolyTProto RingCSP.Rcsp

/-- A node with `ks` in unary and frames kept as frames (same words as `Node.rep`). -/
private abbrev WPolyT_NiceRep : Type :=
  ℤ ⊕ (List (List Unit) × RCNF) ⊕ (List (List Unit) × Ctx) ⊕
    (List (List Unit) × ℕ × Ctx) ⊕ (ℕ × Ctx) ⊕
    (Frame × Ctx × ℕ × List ℕ) ⊕ (Frame × Ctx × ℕ × List ℕ × ℕ) ⊕
    (Frame × Ctx × ℕ × List ℕ) ⊕ (Frame × Ctx × ℕ × List ℕ × ℕ) ⊕
    (RCNF × ℕ × List ℕ)

private def WPolyT_toNice : Node → WPolyT_NiceRep
  | .leaf v => .inl v
  | .root ks G => .inr (.inl (ks.map unary, G))
  | .znf ks ctx => .inr (.inr (.inl (ks.map unary, ctx)))
  | .sigma ks s ctx => .inr (.inr (.inr (.inl (ks.map unary, s, ctx))))
  | .bfProd y ctx => .inr (.inr (.inr (.inr (.inl (y, ctx)))))
  | .classSum fr ctx A z => .inr (.inr (.inr (.inr (.inr (.inl (fr, ctx, A, z))))))
  | .classProd fr ctx A z y => .inr (.inr (.inr (.inr (.inr (.inr (.inl (fr, ctx, A, z, y)))))))
  | .lineSum fr ctx a w => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (fr, ctx, a, w))))))))
  | .lineProd fr ctx a w y =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (fr, ctx, a, w, y)))))))))
  | .rtSum G c w => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (G, c, w)))))))))

private def WPolyT_ofNice : WPolyT_NiceRep → Node :=
  Sum.elim (fun v => .leaf v) <| Sum.elim (fun q => .root (q.1.map List.length) q.2) <|
  Sum.elim (fun q => .znf (q.1.map List.length) q.2) <|
  Sum.elim (fun q => .sigma (q.1.map List.length) q.2.1 q.2.2) <|
  Sum.elim (fun q => .bfProd q.1 q.2) <|
  Sum.elim (fun q => .classSum q.1 q.2.1 q.2.2.1 q.2.2.2) <|
  Sum.elim (fun q => .classProd q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) <|
  Sum.elim (fun q => .lineSum q.1 q.2.1 q.2.2.1 q.2.2.2) <|
  Sum.elim (fun q => .lineProd q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) <|
  fun q => .rtSum q.1 q.2.1 q.2.2

private theorem WPolyT_unary_length (u : List Unit) : unary u.length = u := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [unary, List.replicate_succ] at ih ⊢; exact ih

private theorem WPolyT_unary_comp : (unary ∘ List.length : List Unit → List Unit) = id :=
  funext WPolyT_unary_length

private theorem WPolyT_length_comp : (List.length ∘ unary : ℕ → ℕ) = id :=
  funext fun n => by simp [unary]

private theorem WPolyT_toV_ctx (ctx : Ctx) : Enc.toV ctx = Enc.toV (ctx.map Frame.rep) := by
  induction ctx with
  | nil => rfl
  | cons fr ctx ih =>
    show TM.V.cons (Enc.toV fr.rep) (Enc.toV ctx) =
      TM.V.cons (Enc.toV fr.rep) (Enc.toV (ctx.map Frame.rep))
    rw [ih]

private theorem WPolyT_toV_inl {α β : Type} [Enc α] [Enc β] (x : α) :
    Enc.toV (Sum.inl x : α ⊕ β) = TM.V.cons (.bit false) (Enc.toV x) := rfl

private theorem WPolyT_toV_inr {α β : Type} [Enc α] [Enc β] (x : β) :
    Enc.toV (Sum.inr x : α ⊕ β) = TM.V.cons (.bit true) (Enc.toV x) := rfl

private theorem WPolyT_toV_pair {α β : Type} [Enc α] [Enc β] (a : α) (b : β) :
    Enc.toV (a, b) = TM.V.cons (Enc.toV a) (Enc.toV b) := rfl

private theorem WPolyT_toV_frame (fr : Frame) : Enc.toV fr = Enc.toV fr.rep := rfl

set_option synthInstance.maxSize 2000 in
private theorem WPolyT_toV_node (n : Node) : Enc.toV n = Enc.toV (WPolyT_toNice n) := by
  cases n <;> simp only [WPolyT_toNice] <;>
    first
    | rfl
    | (show Enc.toV (Node.rep _) = _; simp only [Node.rep]; simp only [WPolyT_toV_inl, WPolyT_toV_inr, WPolyT_toV_pair, WPolyT_toV_ctx, WPolyT_toV_frame])

set_option synthInstance.maxSize 2000 in
private theorem WPolyT_toNice_ofNice (r : WPolyT_NiceRep) : WPolyT_toNice (WPolyT_ofNice r) = r := by
  rcases r with v | ⟨u, G⟩ | ⟨u, c⟩ | ⟨u, s, c⟩ | ⟨y, c⟩ | q | q | q | q | q <;>
    simp [WPolyT_ofNice, WPolyT_toNice, WPolyT_unary_comp]

private theorem WPolyT_ofNice_toNice (n : Node) : WPolyT_ofNice (WPolyT_toNice n) = n := by
  cases n <;> simp [WPolyT_ofNice, WPolyT_toNice, WPolyT_length_comp]

set_option synthInstance.maxSize 2000 in
private theorem WPolyT_wd_node (n : Node) : wd n = wd (WPolyT_toNice n) := by
  unfold wd; rw [WPolyT_toV_node]

set_option synthInstance.maxSize 2000 in
/-- Build a node from its nice representation. -/
private theorem WPolyT_mkNode {α : Type} [Enc α] {s : α → WPolyT_NiceRep} (hs : PolyT s) :
    PolyT fun x => WPolyT_ofNice (s x) :=
  PolyT.of_wd hs id (fun _ => rfl) (fun x => by rw [WPolyT_wd_node, WPolyT_toNice_ofNice]; rfl)

set_option synthInstance.maxSize 2000 in
private theorem WPolyT_node_ctx {γ β : Type} [Enc γ] [Enc β] (F : Node → γ → β)
    (h : PolyT fun p : WPolyT_NiceRep × γ => F (WPolyT_ofNice p.1) p.2) : PolyT fun p : Node × γ => F p.1 p.2 :=
  PolyT.of_wd h (fun p => (WPolyT_toNice p.1, p.2))
    (fun p => by
      show TM.code (TM.V.cons _ _) = TM.code (TM.V.cons _ _)
      rw [WPolyT_toV_node])
    (fun p => by simp only [WPolyT_ofNice_toNice])

private theorem WPolyT_sum_ctx {A B γ δ : Type} [Enc A] [Enc B] [Enc γ] [Enc δ] (F : A ⊕ B → γ → δ)
    (ha : PolyT fun p : A × γ => F (.inl p.1) p.2) (hb : PolyT fun p : B × γ => F (.inr p.1) p.2) :
    PolyT fun p : (A ⊕ B) × γ => F p.1 p.2 := by
  have h := sumElim (s := fun p : (A ⊕ B) × γ => p.1) (f := fun p a => F (.inl a) p.2)
    (g := fun p b => F (.inr b) p.2) (by fun_prop)
    (ha.comp (g := fun q : ((A ⊕ B) × γ) × A => (q.2, q.1.2)) (by fun_prop))
    (hb.comp (g := fun q : ((A ⊕ B) × γ) × B => (q.2, q.1.2)) (by fun_prop))
  exact h.congr fun p => by rcases p with ⟨a | b, c⟩ <;> rfl

set_option synthInstance.maxSize 2000 in
/-- Case split of a node function with a context. -/
private theorem WPolyT_node_cases {γ β : Type} [Enc γ] [Enc β] (F : Node → γ → β)
    (h1 : PolyT fun p : ℤ × γ => F (.leaf p.1) p.2)
    (h2 : PolyT fun p : (List (List Unit) × RCNF) × γ =>
      F (.root (p.1.1.map List.length) p.1.2) p.2)
    (h3 : PolyT fun p : (List (List Unit) × Ctx) × γ => F (.znf (p.1.1.map List.length) p.1.2) p.2)
    (h4 : PolyT fun p : (List (List Unit) × ℕ × Ctx) × γ =>
      F (.sigma (p.1.1.map List.length) p.1.2.1 p.1.2.2) p.2)
    (h5 : PolyT fun p : (ℕ × Ctx) × γ => F (.bfProd p.1.1 p.1.2) p.2)
    (h6 : PolyT fun p : (Frame × Ctx × ℕ × List ℕ) × γ =>
      F (.classSum p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) p.2)
    (h7 : PolyT fun p : (Frame × Ctx × ℕ × List ℕ × ℕ) × γ =>
      F (.classProd p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2) p.2)
    (h8 : PolyT fun p : (Frame × Ctx × ℕ × List ℕ) × γ =>
      F (.lineSum p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) p.2)
    (h9 : PolyT fun p : (Frame × Ctx × ℕ × List ℕ × ℕ) × γ =>
      F (.lineProd p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2) p.2)
    (h10 : PolyT fun p : (RCNF × ℕ × List ℕ) × γ => F (.rtSum p.1.1 p.1.2.1 p.1.2.2) p.2) :
    PolyT fun p : Node × γ => F p.1 p.2 := by
  refine WPolyT_node_ctx F ?_
  refine WPolyT_sum_ctx (fun r c => F (WPolyT_ofNice r) c) h1 ?_
  refine WPolyT_sum_ctx (fun r c => F (WPolyT_ofNice (.inr r)) c) h2 ?_
  refine WPolyT_sum_ctx (fun r c => F (WPolyT_ofNice (.inr (.inr r))) c) h3 ?_
  refine WPolyT_sum_ctx (fun r c => F (WPolyT_ofNice (.inr (.inr (.inr r)))) c) h4 ?_
  refine WPolyT_sum_ctx (fun r c => F (WPolyT_ofNice (.inr (.inr (.inr (.inr r))))) c) h5 ?_
  refine WPolyT_sum_ctx (fun r c => F (WPolyT_ofNice (.inr (.inr (.inr (.inr (.inr r)))))) c) h6 ?_
  refine WPolyT_sum_ctx (fun r c => F (WPolyT_ofNice (.inr (.inr (.inr (.inr (.inr (.inr r))))))) c) h7 ?_
  refine WPolyT_sum_ctx (fun r c => F (WPolyT_ofNice (.inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))) c) h8 ?_
  exact WPolyT_sum_ctx (fun r c => F (WPolyT_ofNice (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))))) c)
    h9 h10

set_option synthInstance.maxSize 2000 in
private theorem WPolyT_other {X : Type} [Enc X] {s : X → WPolyT_NiceRep} (hs : PolyT s)
    (h : ∀ x k, wChild (WPolyT_ofNice (s x)) k = Node.child (WPolyT_ofNice (s x)) k) :
    PolyT fun p : X × ℕ => wChild (WPolyT_ofNice (s p.1)) p.2 :=
  (polyT_child.comp (g := fun p : X × ℕ => (WPolyT_ofNice (s p.1), p.2))
    (prodMk (WPolyT_mkNode (hs.comp (by fun_prop))) (by fun_prop))).congr
    fun p => (h p.1 p.2).symm

/-- The children of the weighted tree are polynomial-time. -/
theorem polyT_wChild : PolyT fun p : Node × ℕ => wTree.child p.1 p.2 := by
  refine WPolyT_node_cases (fun n k => wTree.child n k) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact WPolyT_other (s := fun v => .inl v) (inl' id') fun _ _ => rfl
  · exact WPolyT_other (s := fun q => .inr (.inl q)) (inr' (inl' id')) fun _ _ => rfl
  · exact WPolyT_other (s := fun q => .inr (.inr (.inl q))) (inr' (inr' (inl' id'))) fun _ _ => rfl
  · exact WPolyT_other (s := fun q => .inr (.inr (.inr (.inl q)))) (inr' (inr' (inr' (inl' id'))))
      fun _ _ => rfl
  · exact WPolyT_other (s := fun q => .inr (.inr (.inr (.inr (.inl q)))))
      (inr' (inr' (inr' (inr' (inl' id'))))) fun _ _ => rfl
  · exact WPolyT_other (s := fun q => .inr (.inr (.inr (.inr (.inr (.inl q))))))
      (inr' (inr' (inr' (inr' (inr' (inl' id')))))) fun _ _ => rfl
  · exact WPolyT_other (s := fun q => .inr (.inr (.inr (.inr (.inr (.inr (.inl q)))))))
      (inr' (inr' (inr' (inr' (inr' (inr' (inl' id'))))))) fun _ _ => rfl
  · exact WPolyT_other (s := fun q => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl q))))))))
      (inr' (inr' (inr' (inr' (inr' (inr' (inr' (inl' id')))))))) fun _ _ => rfl
  · exact WPolyT_other (s := fun q => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl q)))))))))
      (inr' (inr' (inr' (inr' (inr' (inr' (inr' (inr' (inl' id'))))))))) fun _ _ => rfl
  · have hv : PolyT fun p : (RCNF × ℕ × List ℕ) × ℕ => wLeaf p.1.1 p.1.2.1 p.1.2.2 p.2 :=
      polyT_wLeaf.comp (g := fun p : (RCNF × ℕ × List ℕ) × ℕ => (p.1.1, p.1.2.1, p.1.2.2, p.2))
        (by fun_prop)
    exact (WPolyT_mkNode (s := fun p : (RCNF × ℕ × List ℕ) × ℕ =>
      .inl (wLeaf p.1.1 p.1.2.1 p.1.2.2 p.2)) (inl' hv)).congr fun _ => rfl

/-- **The weighted leaf machine is `IsPolyT`.** -/
theorem wLeafM_isPolyT : Nonempty (IsPolyT wLeafM) := by
  obtain ⟨h⟩ := wTree.evalM_isPolyT (polyT_kind.congr fun _ => rfl) (polyT_arity.congr fun _ => rfl)
    polyT_wChild (polyT_leaf.congr fun _ => rfl) (polyT_score.congr fun _ => rfl)
  have := h
  have hf : PolyT (fun p : ℕ × RCNF => (p.1, leafRoot p.2)) :=
    PolyT.prodMk PolyT.id'.fst (PolyT.comp polyT_leafRoot PolyT.id'.snd)
  exact ⟨IsPolyT.mapIn hf⟩

end RingCSP.Group3W
