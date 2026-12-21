module

public import RingCSP.Alg.PolyTFrame
public import RingCSP.Alg.PolyTLeaf
public import RingCSP.Alg.EvalPolyT
public import RingCSP.Alg.RateChoice

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front Groundwork

namespace PolyTNode

open Groundwork.PolyT RingCSP.Alg.PolyTProto

/-- A node with `ks` in unary and frames kept as frames (same words as `Node.rep`). -/
abbrev NiceRep : Type :=
  ℤ ⊕ (List (List Unit) × RCNF) ⊕ (List (List Unit) × Ctx) ⊕
    (List (List Unit) × ℕ × Ctx) ⊕ (ℕ × Ctx) ⊕
    (Frame × Ctx × ℕ × List ℕ) ⊕ (Frame × Ctx × ℕ × List ℕ × ℕ) ⊕
    (Frame × Ctx × ℕ × List ℕ) ⊕ (Frame × Ctx × ℕ × List ℕ × ℕ) ⊕
    (RCNF × ℕ × List ℕ)

private def toNice : Node → NiceRep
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

private def ofNice : NiceRep → Node :=
  Sum.elim (fun v => .leaf v) <| Sum.elim (fun q => .root (q.1.map List.length) q.2) <|
  Sum.elim (fun q => .znf (q.1.map List.length) q.2) <|
  Sum.elim (fun q => .sigma (q.1.map List.length) q.2.1 q.2.2) <|
  Sum.elim (fun q => .bfProd q.1 q.2) <|
  Sum.elim (fun q => .classSum q.1 q.2.1 q.2.2.1 q.2.2.2) <|
  Sum.elim (fun q => .classProd q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) <|
  Sum.elim (fun q => .lineSum q.1 q.2.1 q.2.2.1 q.2.2.2) <|
  Sum.elim (fun q => .lineProd q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) <|
  fun q => .rtSum q.1 q.2.1 q.2.2

private theorem unary_length (u : List Unit) : unary u.length = u := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [unary, List.replicate_succ] at ih ⊢; exact ih

private theorem unary_comp : (unary ∘ List.length : List Unit → List Unit) = id :=
  funext unary_length

private theorem length_comp : (List.length ∘ unary : ℕ → ℕ) = id :=
  funext fun n => by simp [unary]

private theorem toV_ctx (ctx : Ctx) : Enc.toV ctx = Enc.toV (ctx.map Frame.rep) := by
  induction ctx with
  | nil => rfl
  | cons fr ctx ih =>
    show TM.V.cons (Enc.toV fr.rep) (Enc.toV ctx) =
      TM.V.cons (Enc.toV fr.rep) (Enc.toV (ctx.map Frame.rep))
    rw [ih]

private theorem toV_inl {α β : Type} [Enc α] [Enc β] (x : α) :
    Enc.toV (Sum.inl x : α ⊕ β) = TM.V.cons (.bit false) (Enc.toV x) := rfl

private theorem toV_inr {α β : Type} [Enc α] [Enc β] (x : β) :
    Enc.toV (Sum.inr x : α ⊕ β) = TM.V.cons (.bit true) (Enc.toV x) := rfl

private theorem toV_pair {α β : Type} [Enc α] [Enc β] (a : α) (b : β) :
    Enc.toV (a, b) = TM.V.cons (Enc.toV a) (Enc.toV b) := rfl

private theorem toV_frame (fr : Frame) : Enc.toV fr = Enc.toV fr.rep := rfl

set_option synthInstance.maxSize 2000 in
private theorem toV_node (n : Node) : Enc.toV n = Enc.toV (toNice n) := by
  cases n <;> simp only [toNice] <;>
    first
    | rfl
    | (show Enc.toV (Node.rep _) = _; simp only [Node.rep]; simp only [toV_inl, toV_inr, toV_pair, toV_ctx, toV_frame])

set_option synthInstance.maxSize 2000 in
private theorem toNice_ofNice (r : NiceRep) : toNice (ofNice r) = r := by
  rcases r with v | ⟨u, G⟩ | ⟨u, c⟩ | ⟨u, s, c⟩ | ⟨y, c⟩ | q | q | q | q | q <;>
    simp [ofNice, toNice, unary_comp]

private theorem ofNice_toNice (n : Node) : ofNice (toNice n) = n := by
  cases n <;> simp [ofNice, toNice, length_comp]

set_option synthInstance.maxSize 2000 in
private theorem wd_node (n : Node) : wd n = wd (toNice n) := by
  unfold wd; rw [toV_node]

set_option synthInstance.maxSize 2000 in
/-- Build a node from its nice representation. -/
private theorem mkNode {α : Type} [Enc α] {s : α → NiceRep} (hs : PolyT s) :
    PolyT fun x => ofNice (s x) :=
  PolyT.of_wd hs id (fun _ => rfl) (fun x => by rw [wd_node, toNice_ofNice]; rfl)

set_option synthInstance.maxSize 2000 in
private theorem node_ctx {γ β : Type} [Enc γ] [Enc β] (F : Node → γ → β)
    (h : PolyT fun p : NiceRep × γ => F (ofNice p.1) p.2) : PolyT fun p : Node × γ => F p.1 p.2 :=
  PolyT.of_wd h (fun p => (toNice p.1, p.2))
    (fun p => by
      show TM.code (TM.V.cons _ _) = TM.code (TM.V.cons _ _)
      rw [toV_node])
    (fun p => by simp only [ofNice_toNice])

private theorem sum_ctx {A B γ δ : Type} [Enc A] [Enc B] [Enc γ] [Enc δ] (F : A ⊕ B → γ → δ)
    (ha : PolyT fun p : A × γ => F (.inl p.1) p.2) (hb : PolyT fun p : B × γ => F (.inr p.1) p.2) :
    PolyT fun p : (A ⊕ B) × γ => F p.1 p.2 := by
  have h := sumElim (s := fun p : (A ⊕ B) × γ => p.1) (f := fun p a => F (.inl a) p.2)
    (g := fun p b => F (.inr b) p.2) (by fun_prop)
    (ha.comp (g := fun q : ((A ⊕ B) × γ) × A => (q.2, q.1.2)) (by fun_prop))
    (hb.comp (g := fun q : ((A ⊕ B) × γ) × B => (q.2, q.1.2)) (by fun_prop))
  exact h.congr fun p => by rcases p with ⟨a | b, c⟩ <;> rfl

set_option synthInstance.maxSize 2000 in
/-- Case split of a node function with a context. -/
private theorem node_cases {γ β : Type} [Enc γ] [Enc β] (F : Node → γ → β)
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
  refine node_ctx F ?_
  refine sum_ctx (fun r c => F (ofNice r) c) h1 ?_
  refine sum_ctx (fun r c => F (ofNice (.inr r)) c) h2 ?_
  refine sum_ctx (fun r c => F (ofNice (.inr (.inr r))) c) h3 ?_
  refine sum_ctx (fun r c => F (ofNice (.inr (.inr (.inr r)))) c) h4 ?_
  refine sum_ctx (fun r c => F (ofNice (.inr (.inr (.inr (.inr r))))) c) h5 ?_
  refine sum_ctx (fun r c => F (ofNice (.inr (.inr (.inr (.inr (.inr r)))))) c) h6 ?_
  refine sum_ctx (fun r c => F (ofNice (.inr (.inr (.inr (.inr (.inr (.inr r))))))) c) h7 ?_
  refine sum_ctx (fun r c => F (ofNice (.inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))) c) h8 ?_
  exact sum_ctx (fun r c => F (ofNice (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))))) c)
    h9 h10

/-- Case split of a node function without context. -/
private theorem node_fun {β : Type} [Enc β] (F : Node → β)
    (h1 : PolyT fun p : ℤ => F (.leaf p))
    (h2 : PolyT fun p : List (List Unit) × RCNF => F (.root (p.1.map List.length) p.2))
    (h3 : PolyT fun p : List (List Unit) × Ctx => F (.znf (p.1.map List.length) p.2))
    (h4 : PolyT fun p : List (List Unit) × ℕ × Ctx => F (.sigma (p.1.map List.length) p.2.1 p.2.2))
    (h5 : PolyT fun p : ℕ × Ctx => F (.bfProd p.1 p.2))
    (h6 : PolyT fun p : Frame × Ctx × ℕ × List ℕ => F (.classSum p.1 p.2.1 p.2.2.1 p.2.2.2))
    (h7 : PolyT fun p : Frame × Ctx × ℕ × List ℕ × ℕ =>
      F (.classProd p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (h8 : PolyT fun p : Frame × Ctx × ℕ × List ℕ => F (.lineSum p.1 p.2.1 p.2.2.1 p.2.2.2))
    (h9 : PolyT fun p : Frame × Ctx × ℕ × List ℕ × ℕ =>
      F (.lineProd p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (h10 : PolyT fun p : RCNF × ℕ × List ℕ => F (.rtSum p.1 p.2.1 p.2.2)) :
    PolyT F := by
  have h := node_cases (γ := Unit) (fun n _ => F n)
    (h1.comp (g := fun p : ℤ × Unit => p.1) (by fun_prop))
    (h2.comp (g := fun p : (List (List Unit) × RCNF) × Unit => p.1) (by fun_prop))
    (h3.comp (g := fun p : (List (List Unit) × Ctx) × Unit => p.1) (by fun_prop))
    (h4.comp (g := fun p : (List (List Unit) × ℕ × Ctx) × Unit => p.1) (by fun_prop))
    (h5.comp (g := fun p : (ℕ × Ctx) × Unit => p.1) (by fun_prop))
    (h6.comp (g := fun p : (Frame × Ctx × ℕ × List ℕ) × Unit => p.1) (by fun_prop))
    (h7.comp (g := fun p : (Frame × Ctx × ℕ × List ℕ × ℕ) × Unit => p.1) (by fun_prop))
    (h8.comp (g := fun p : (Frame × Ctx × ℕ × List ℕ) × Unit => p.1) (by fun_prop))
    (h9.comp (g := fun p : (Frame × Ctx × ℕ × List ℕ × ℕ) × Unit => p.1) (by fun_prop))
    (h10.comp (g := fun p : (RCNF × ℕ × List ℕ) × Unit => p.1) (by fun_prop))
  exact h.comp (g := fun n : Node => (n, ())) (by fun_prop)

/-! #### Constructors -/

section ctors

variable {α : Type} [Enc α]

private theorem mk_leaf {v : α → ℤ} (hv : PolyT v) : PolyT fun x => Node.leaf (v x) :=
  (mkNode (s := fun x => .inl (v x)) (inl' hv)).congr fun _ => rfl

private theorem mk_root {u : α → List (List Unit)} {G : α → RCNF} (hu : PolyT u) (hG : PolyT G) :
    PolyT fun x => Node.root ((u x).map List.length) (G x) :=
  (mkNode (s := fun x => .inr (.inl (u x, G x))) (inr' (inl' (prodMk hu hG)))).congr fun _ => rfl

private theorem mk_znf {u : α → List (List Unit)} {c : α → Ctx} (hu : PolyT u) (hc : PolyT c) :
    PolyT fun x => Node.znf ((u x).map List.length) (c x) :=
  (mkNode (s := fun x => .inr (.inr (.inl (u x, c x)))) (inr' (inr' (inl' (prodMk hu hc))))).congr
    fun _ => rfl

private theorem mk_sigma {u : α → List (List Unit)} {k : α → ℕ} {c : α → Ctx} (hu : PolyT u)
    (hk : PolyT k) (hc : PolyT c) :
    PolyT fun x => Node.sigma ((u x).map List.length) (k x) (c x) :=
  (mkNode (s := fun x => .inr (.inr (.inr (.inl (u x, k x, c x)))))
    (by fun_prop)).congr fun _ => rfl

private theorem mk_bfProd {k : α → ℕ} {c : α → Ctx} (hk : PolyT k) (hc : PolyT c) :
    PolyT fun x => Node.bfProd (k x) (c x) :=
  (mkNode (s := fun x => .inr (.inr (.inr (.inr (.inl (k x, c x))))))
    (by fun_prop)).congr fun _ => rfl

private theorem mk_classSum {f : α → Frame} {c : α → Ctx} {A : α → ℕ} {z : α → List ℕ}
    (hf : PolyT f) (hc : PolyT c) (hA : PolyT A) (hz : PolyT z) :
    PolyT fun x => Node.classSum (f x) (c x) (A x) (z x) :=
  (mkNode (s := fun x => .inr (.inr (.inr (.inr (.inr (.inl (f x, c x, A x, z x)))))))
    (by fun_prop)).congr
    fun _ => rfl

private theorem mk_classProd {f : α → Frame} {c : α → Ctx} {A : α → ℕ} {z : α → List ℕ} {y : α → ℕ}
    (hf : PolyT f) (hc : PolyT c) (hA : PolyT A) (hz : PolyT z) (hy : PolyT y) :
    PolyT fun x => Node.classProd (f x) (c x) (A x) (z x) (y x) :=
  (mkNode (s := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inl (f x, c x, A x, z x, y x))))))))
    (by fun_prop)).congr fun _ => rfl

private theorem mk_lineSum {f : α → Frame} {c : α → Ctx} {A : α → ℕ} {z : α → List ℕ}
    (hf : PolyT f) (hc : PolyT c) (hA : PolyT A) (hz : PolyT z) :
    PolyT fun x => Node.lineSum (f x) (c x) (A x) (z x) :=
  (mkNode (s := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (f x, c x, A x, z x)))))))))
    (by fun_prop)).congr fun _ => rfl

private theorem mk_lineProd {f : α → Frame} {c : α → Ctx} {A : α → ℕ} {z : α → List ℕ} {y : α → ℕ}
    (hf : PolyT f) (hc : PolyT c) (hA : PolyT A) (hz : PolyT z) (hy : PolyT y) :
    PolyT fun x => Node.lineProd (f x) (c x) (A x) (z x) (y x) :=
  (mkNode (s := fun x =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (f x, c x, A x, z x, y x))))))))))
    (by fun_prop)).congr fun _ => rfl

private theorem mk_rtSum {G : α → RCNF} {c : α → ℕ} {w : α → List ℕ} (hG : PolyT G) (hc : PolyT c)
    (hw : PolyT w) : PolyT fun x => Node.rtSum (G x) (c x) (w x) :=
  (mkNode (s := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (G x, c x, w x))))))))))
    (by fun_prop)).congr
    fun _ => rfl

/-- The head level, in unary. -/
private theorem unary_head {u : α → List (List Unit)} (hu : PolyT u) :
    Unary fun x => ((u x).map List.length).headD 0 :=
  (Unary.of_length (w := fun x => (u x).headD []) (headD hu (const []))).congr fun x => by
    dsimp only; rcases u x with _ | ⟨v, l⟩ <;> rfl

end ctors

/-! #### Small predicates -/

private theorem polyT_rootOK : PolyT rootOK :=
  (listCases (l := fun ks : List ℕ => ks) (d := fun _ => false) (f := fun _ K _ => decide (1 ≤ K))
    id' (const false) (decide_le (const 1) (by fun_prop))).congr fun ks => by
    rcases ks with _ | ⟨K, ks⟩ <;> rfl

private theorem sigOK_eq (ks : List ℕ) (ctx : Ctx) : sigOK ks ctx = (rootOK ks && decide (0 < ctx.length)) := by
  rcases ks with _ | ⟨K, ks⟩ <;> rcases ctx with _ | ⟨fr, ctx⟩ <;> simp [sigOK, rootOK]

private theorem polyT_sigOK : PolyT fun p : List ℕ × Ctx => sigOK p.1 p.2 :=
  (and' (polyT_rootOK.comp (by fun_prop)) (decide_lt (const 0) (by fun_prop))).congr fun p =>
    (sigOK_eq p.1 p.2).symm

/-! #### Copies of small private helpers of P02/P03 -/

section helpers

variable {α : Type} [Enc α]

private theorem unary_pow6 {K : α → ℕ} (hK : Unary K) : Unary fun x => K x ^ 6 :=
  (((((hK.mul hK).mul hK).mul hK).mul hK).mul hK).congr fun x => by
    dsimp only; congr 1; ring

private theorem rects' {g : α → ℕ} (hg : Unary g) : PolyT fun x => rects (g x) := by
  unfold rects
  have hp : PolyT fun q : α × (ℕ × ℕ) => pairs (g q.1) := pairs_polyT (hg.comp (by fun_prop))
  exact flatMap (f := fun x p => (pairs (g x)).map fun p' => (p, p'))
    (map (f := fun (q : α × (ℕ × ℕ)) p' => (q.2, p')) (by fun_prop) hp) (pairs_polyT hg)

private theorem unary_nRect {g : α → ℕ} (hg : Unary g) : Unary fun x => nRect (g x) :=
  Unary.of_length (rects' hg)

private theorem scopes' {G : α → RCNF} (hG : PolyT G) : PolyT fun x => (G x).scopes := by
  unfold RCNF.scopes
  exact map (f := fun _ cl => (cl.map Prod.fst).dedup) (dedup (by fun_prop)) hG

private theorem scopeL' {sc : α → List (List ℕ)} {c : α → ℕ} (hsc : PolyT sc) (hc : PolyT c) :
    PolyT fun x => scopeL (sc x) (c x) := by
  unfold scopeL; fun_prop

/-- `K^(K^6)` for the head level. -/
private theorem rootArity {u : α → List (List Unit)} (hu : PolyT u) :
    PolyT fun x => ((u x).map List.length).headD 0 ^ (((u x).map List.length).headD 0 ^ 6) :=
  pow_unary (unary_head hu).poly (unary_pow6 (unary_head hu))

end helpers

/-! #### Frame case split (as in P02) -/

private def frOfRep : FrameRep → Frame
  | .inl (G, u, pi) => .gen G u.length pi
  | .inr (T, s, u, pi) => .amp T s u.length pi

private theorem frOfRep_rep (fr : Frame) : frOfRep fr.rep = fr := by
  cases fr <;> simp [Frame.rep, frOfRep, unary]

private theorem frame_ctx {γ β : Type} [Enc γ] [Enc β] (F : Frame → γ → β)
    (hg : PolyT fun p : (RCNF × List Unit × List ℕ) × γ => F (.gen p.1.1 p.1.2.1.length p.1.2.2) p.2)
    (ha : PolyT fun p : (List (List ℕ) × ℕ × List Unit × List ℕ) × γ =>
      F (.amp p.1.1 p.1.2.1 p.1.2.2.1.length p.1.2.2.2) p.2) :
    PolyT fun p : Frame × γ => F p.1 p.2 := by
  have h : PolyT fun p : FrameRep × γ => F (frOfRep p.1) p.2 := by
    have h1 := sumElim (s := fun p : FrameRep × γ => p.1)
      (f := fun p a => F (.gen a.1 a.2.1.length a.2.2) p.2)
      (g := fun p b => F (.amp b.1 b.2.1 b.2.2.1.length b.2.2.2) p.2) (by fun_prop)
      (hg.comp (g := fun q : (FrameRep × γ) × (RCNF × List Unit × List ℕ) => (q.2, q.1.2))
        (by fun_prop))
      (ha.comp (g := fun q : (FrameRep × γ) × (List (List ℕ) × ℕ × List Unit × List ℕ) =>
        (q.2, q.1.2)) (by fun_prop))
    exact h1.congr fun p => by rcases p with ⟨(⟨G, u, pi⟩ | ⟨T, s, u, pi⟩), c⟩ <;> rfl
  exact PolyT.of_wd h (fun p => (p.1.rep, p.2)) (fun p => rfl) (fun p => by simp [frOfRep_rep])

/-! #### Oracle and vertex nodes -/

private theorem polyT_oracleNode : PolyT fun p : Ctx × ℕ × List ℕ => Node.oracleNode p.1 p.2.1 p.2.2 :=
  (listCases (l := fun p : Ctx × ℕ × List ℕ => p.1) (d := fun _ => Node.leaf 0)
    (f := fun p fr c => Node.classSum fr c p.2.1 p.2.2) (by fun_prop) (const _)
    (mk_classSum (f := fun q : (Ctx × ℕ × List ℕ) × Frame × Ctx => q.2.1) (c := fun q => q.2.2)
      (A := fun q => q.1.2.1) (z := fun q => q.1.2.2) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop))).congr fun p => by
    rcases p with ⟨_ | ⟨fr, c⟩, A, z⟩ <;> rfl

private abbrev AmpX : Type := (List (List ℕ) × ℕ × List Unit × List ℕ) × Ctx × ℕ × List ℕ

private theorem polyT_vertexNode :
    PolyT fun p : Frame × Ctx × ℕ × List ℕ => Node.vertexNode p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  refine frame_ctx (fun fr (c : Ctx × ℕ × List ℕ) => Node.vertexNode fr c.1 c.2.1 c.2.2) ?_ ?_
  · exact (mk_rtSum (G := fun p : (RCNF × List Unit × List ℕ) × Ctx × ℕ × List ℕ => p.1.1)
      (c := fun p => p.2.2.1) (w := fun p => p.2.2.2) (by fun_prop) (by fun_prop)
      (by fun_prop)).congr fun _ => rfl
  · have hg : Unary fun p : AmpX => p.1.2.2.2.length := Unary.of_length (by fun_prop)
    have hgg : PolyT fun p : AmpX => p.1.2.2.2.length * p.1.2.2.2.length := (hg.mul hg).poly
    have hnr : PolyT fun p : AmpX => nRect p.1.2.2.2.length := (unary_nRect hg).poly
    have hcell : PolyT fun p : AmpX =>
        listOf (p.1.2.2.2.length * p.1.2.2.2.length)
          (cellViewN p.1.2.2.2.length (tbl p.1.1) (orientN p.1.2.2.2.length p.1.2.1.testBit) p.2.2.1
            (getL p.2.2.2)) :=
      polyT_cellView.comp (g := fun p : AmpX => (p.1.1, p.1.2.1, p.1.2.2.2, p.2.2.1, p.2.2.2))
        (by fun_prop)
    have hor : PolyT fun p : AmpX => Node.oracleNode p.2.1 p.2.2.1
        (listOf (p.1.2.2.2.length * p.1.2.2.2.length)
          (cellViewN p.1.2.2.2.length (tbl p.1.1) (orientN p.1.2.2.2.length p.1.2.1.testBit) p.2.2.1
            (getL p.2.2.2))) :=
      polyT_oracleNode.comp (prodMk (by fun_prop) (prodMk (by fun_prop) hcell))
    have hL : PolyT fun p : AmpX => Node.leaf (Node.ampL p.1.1 p.1.2.1 p.1.2.2.2.length
        (p.2.2.1 - p.1.2.2.2.length * p.1.2.2.2.length) (getL p.2.2.2)) :=
      mk_leaf (polyT_ampL.comp (g := fun p : AmpX =>
        (p.1.1, p.1.2.1, p.1.2.2.2, p.2.2.1 - p.1.2.2.2.length * p.1.2.2.2.length, p.2.2.2))
        (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk (by fun_prop)
          (prodMk (sub (by fun_prop) hgg) (by fun_prop))))))
    have hR : PolyT fun p : AmpX => Node.leaf (Node.ampR p.1.1 p.1.2.1 p.1.2.2.2.length
        (p.2.2.1 - p.1.2.2.2.length * p.1.2.2.2.length - nRect p.1.2.2.2.length) (getL p.2.2.2)) :=
      mk_leaf (polyT_ampR.comp (g := fun p : AmpX =>
        (p.1.1, p.1.2.1, p.1.2.2.2,
          p.2.2.1 - p.1.2.2.2.length * p.1.2.2.2.length - nRect p.1.2.2.2.length, p.2.2.2))
        (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk (by fun_prop)
          (prodMk (sub (sub (by fun_prop) hgg) hnr) (by fun_prop))))))
    have h : PolyT fun p : AmpX =>
        if p.2.2.1 < p.1.2.2.2.length * p.1.2.2.2.length then
          Node.oracleNode p.2.1 p.2.2.1
            (listOf (p.1.2.2.2.length * p.1.2.2.2.length)
              (cellViewN p.1.2.2.2.length (tbl p.1.1) (orientN p.1.2.2.2.length p.1.2.1.testBit)
                p.2.2.1 (getL p.2.2.2)))
        else if p.2.2.1 < p.1.2.2.2.length * p.1.2.2.2.length + nRect p.1.2.2.2.length then
          Node.leaf (Node.ampL p.1.1 p.1.2.1 p.1.2.2.2.length
            (p.2.2.1 - p.1.2.2.2.length * p.1.2.2.2.length) (getL p.2.2.2))
        else
          Node.leaf (Node.ampR p.1.1 p.1.2.1 p.1.2.2.2.length
            (p.2.2.1 - p.1.2.2.2.length * p.1.2.2.2.length - nRect p.1.2.2.2.length)
            (getL p.2.2.2)) :=
      ite' (decide_lt (by fun_prop) hgg) hor (ite' (decide_lt (by fun_prop) (add hgg hnr)) hL hR)
    exact h.congr fun _ => rfl

/-! #### The root of a leaf formula -/

private theorem foldrMax {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).foldr max 0 := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  refine foldr_add (g := fun _ e c => max e c) hl (by fun_prop) (by fun_prop) ⟨b, hb, ?_⟩
  intro x c e he
  have := hfb x e he
  rcases max_cases e c with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h] <;> omega

private def lrL (G : RCNF) : ℕ := totalLen G.scopes
private def lrB (G : RCNF) : ℕ := maxLen G.scopes
private def lrX (G : RCNF) : ℕ := Nat.log 2 (lrL G / lrB G)
private def lrJ (G : RCNF) : ℕ := jOf (lrL G) (lrB G)

private theorem jfold_eq (c : ℕ → Bool) : ∀ (l : List ℕ) (acc : ℕ),
    l.foldl (fun acc j => if c j = true then j else acc) acc = ((l.filter c).reverse).headD acc
  | [], _ => rfl
  | x :: l, acc => by
    rw [List.foldl_cons, jfold_eq c l]
    by_cases h : c x = true
    · simp only [h, ↓reduceIte]
      rw [List.filter_cons_of_pos h, List.reverse_cons]
      rcases (l.filter c).reverse with _ | ⟨y, r⟩ <;> rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [List.filter_cons_of_neg h]

private theorem lrJ_eq (G : RCNF) : lrJ G =
    (((List.range (Nat.size (lrX G))).filter fun j =>
      decide (128 * 12 ^ min j (Nat.size (lrX G)) ≤ lrX G)).reverse).headD 0 := by
  unfold lrJ jOf
  have := jfold_eq (fun j => decide (128 * 12 ^ j ≤ lrX G)) (List.range (Nat.size (lrX G))) 0
  simp only [decide_eq_true_eq] at this
  rw [show Nat.log 2 (lrL G / lrB G) = lrX G from rfl, this]
  have hf : (List.range (Nat.size (lrX G))).filter (fun j => decide (128 * 12 ^ j ≤ lrX G)) =
      (List.range (Nat.size (lrX G))).filter
        (fun j => decide (128 * 12 ^ min j (Nat.size (lrX G)) ≤ lrX G)) := by
    refine List.filter_congr fun j hj => ?_
    rw [List.mem_range] at hj
    rw [min_eq_left hj.le]
  rw [hf]

private theorem lrX_le (G : RCNF) : lrX G ≤ lrL G :=
  (Nat.log_le_self 2 _).trans (Nat.div_le_self _ _)

private theorem lrJ_bound (G : RCNF) : 8 * 12 ^ lrJ G ≤ 8 + lrL G := by
  by_cases h : 128 ≤ lrX G
  · have := (jOf_spec (lrL G) (lrB G) h).1
    have := lrX_le G
    unfold lrJ
    unfold lrX at *
    omega
  · rw [lrJ, jOf_zero_of_lt _ _ (by unfold lrX at h; omega)]
    omega

private theorem lrJ_le (G : RCNF) : lrJ G ≤ 8 + lrL G := by
  have h1 : lrJ G < 12 ^ lrJ G := Nat.lt_pow_self (by norm_num)
  have := lrJ_bound G
  omega

private theorem Kseq_mono {a b : ℕ} (h : a ≤ b) : Kseq a ≤ Kseq b := by
  rw [Kseq_eq, Kseq_eq]
  exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h))

private theorem polyT_lr_u : PolyT fun G : RCNF =>
    (List.range (lrJ G + 1)).reverse.map fun i => unary (Kseq (min i (lrJ G))) := by
  have hsc : PolyT fun G : RCNF => G.scopes := scopes' id'
  have hL : Unary lrL := (Unary.of_length (flatten hsc)).congr fun G => by
    simp [lrL, totalLen, List.length_flatten]
  have hB : PolyT lrB := (foldrMax (l := fun G : RCNF => G.scopes.map List.length)
    (by fun_prop)).congr fun _ => rfl
  have hX : PolyT lrX := (log2' (div hL.poly hB)).congr fun G => Nat.log2_eq_log_two
  have hn : Unary fun G => Nat.size (lrX G) := Unary.of_le hL (size' hX) fun G =>
    (Nat.size_le.2 Nat.lt_two_pow_self).trans (lrX_le G)
  have hmin : Unary fun p : RCNF × ℕ => min p.2 (Nat.size (lrX p.1)) :=
    Unary.of_le (hn.comp (by fun_prop)) (min' (by fun_prop) (hn.poly.comp (by fun_prop)))
      fun _ => min_le_right _ _
  have hJ : PolyT lrJ := by
    have h := headD (reverse (filter (f := fun G j =>
        decide (128 * 12 ^ min j (Nat.size (lrX G)) ≤ lrX G))
      (decide_le (mul (const 128) (pow_unary (const 12) hmin)) (hX.comp (by fun_prop)))
      (range hn))) (const 0)
    exact h.congr fun G => (lrJ_eq G).symm
  have hJu : Unary lrJ := Unary.of_le ((Unary.const 8).add hL) hJ lrJ_le
  have hm : Unary fun p : RCNF × ℕ => min p.2 (lrJ p.1) :=
    Unary.of_le (hJu.comp (by fun_prop)) (min' (by fun_prop) (hJ.comp (by fun_prop)))
      fun _ => min_le_right _ _
  have hE : Unary fun p : RCNF × ℕ => 8 * 12 ^ min p.2 (lrJ p.1) :=
    Unary.of_le (((Unary.const 8).add hL).comp (by fun_prop))
      (mul (const 8) (pow_unary (const 12) hm)) fun p =>
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _))).trans
          (lrJ_bound p.1)
  have hK : Unary fun p : RCNF × ℕ => Kseq (min p.2 (lrJ p.1)) :=
    Unary.of_le (((Unary.const 256).add hL).comp (by fun_prop))
      ((two_pow hE).congr fun p => (Kseq_eq _).symm) fun p =>
        ((Kseq_mono (min_le_right _ _)).trans (Kseq_jOf_le _ _)).trans
          (Nat.add_le_add_left (Nat.div_le_self _ _) _)
  exact map (f := fun G i => unary (Kseq (min i (lrJ G)))) hK
    (reverse (range (hJu.add (Unary.const 1))))

end PolyTNode

open PolyTNode Groundwork.PolyT RingCSP.Alg.PolyTProto in
theorem polyT_kind : PolyT fun n : Node => (rcspTree.kind n).idx := by
  have h2 : PolyT fun p : List (List Unit) × RCNF =>
      if rootOK (p.1.map List.length) = true then 3 else 2 :=
    ite' (decide_eq_true (polyT_rootOK.comp (by fun_prop))) (const 3) (const 2)
  have h3 : PolyT fun p : List (List Unit) × Ctx => if 0 < p.2.length then 0 else 2 :=
    ite' (decide_lt (const 0) (by fun_prop)) (const 0) (const 2)
  have h4 : PolyT fun p : List (List Unit) × ℕ × Ctx =>
      if sigOK (p.1.map List.length) p.2.2 = true then 3 else 2 :=
    ite' (decide_eq_true (polyT_sigOK.comp
      (g := fun p : List (List Unit) × ℕ × Ctx => (p.1.map List.length, p.2.2)) (by fun_prop)))
      (const 3) (const 2)
  have h5 : PolyT fun p : ℕ × Ctx => if 0 < p.2.length then 1 else 2 :=
    ite' (decide_lt (const 0) (by fun_prop)) (const 1) (const 2)
  refine node_fun (fun n => (rcspTree.kind n).idx) (const 2) ?_ ?_ ?_ ?_ (const 0) (const 1)
    (const 0) (const 1) (const 0)
  · refine h2.congr fun p => ?_
    simp only [rcspTree, Node.kind]
    split <;> rfl
  · refine h3.congr fun p => ?_
    rcases p with ⟨u, _ | ⟨fr, c⟩⟩ <;> rfl
  · refine h4.congr fun p => ?_
    simp only [rcspTree, Node.kind]
    split <;> rfl
  · refine h5.congr fun p => ?_
    rcases p with ⟨y, _ | ⟨fr, c⟩⟩ <;> rfl

open PolyTNode Groundwork.PolyT RingCSP.Alg.PolyTProto in
theorem polyT_arity : PolyT rcspTree.arity := by
  refine node_fun rcspTree.arity (const 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (rootArity (u := fun p : List (List Unit) × RCNF => p.1) (by fun_prop)).congr fun _ => rfl
  · have hK : Unary fun q : (List (List Unit) × Ctx) × Frame × Ctx =>
        (q.1.1.map List.length).headD 0 :=
      unary_head (u := fun q : (List (List Unit) × Ctx) × Frame × Ctx => q.1.1) (by fun_prop)
    have hf : PolyT fun q : (List (List Unit) × Ctx) × Frame × Ctx =>
        if ampOK (q.1.1.map List.length) q.2.1 = true
        then 2 ^ nRect ((q.1.1.map List.length).headD 0 ^ 6)
        else q.2.1.shape.cdProd (fun _ => 0) 0 0 :=
      ite' (decide_eq_true (polyT_ampOK.comp
          (g := fun q : (List (List Unit) × Ctx) × Frame × Ctx => (q.1.1.map List.length, q.2.1))
          (by fun_prop)))
        (two_pow (unary_nRect (unary_pow6 hK))) (polyT_bfArity.comp (by fun_prop))
    refine (listCases (l := fun p : List (List Unit) × Ctx => p.2) (d := fun _ => 0)
      (f := fun p fr _ => if ampOK (p.1.map List.length) fr = true
        then 2 ^ nRect ((p.1.map List.length).headD 0 ^ 6)
        else fr.shape.cdProd (fun _ => 0) 0 0) (by fun_prop) (const 0) hf).congr fun p => ?_
    rcases p with ⟨u, _ | ⟨fr, c⟩⟩ <;> rfl
  · exact (rootArity (u := fun p : List (List Unit) × ℕ × Ctx => p.1) (by fun_prop)).congr
      fun _ => rfl
  · refine (listCases (l := fun p : ℕ × Ctx => p.2) (d := fun _ => 0)
      (f := fun _ fr _ => fr.K) (by fun_prop) (const 0)
      (polyT_frame_K.comp (by fun_prop))).congr fun p => ?_
    rcases p with ⟨y, _ | ⟨fr, c⟩⟩ <;> rfl
  · exact (polyT_frame_d.comp (g := fun p : Frame × Ctx × ℕ × List ℕ => (p.1, p.2.2.1, p.2.2.1))
      (by fun_prop)).congr fun _ => rfl
  · exact (length (polyT_members_class.comp
      (g := fun p : Frame × Ctx × ℕ × List ℕ × ℕ => (p.1, p.2.2.1)) (by fun_prop))).congr
      fun _ => rfl
  · exact (polyT_frame_lineD.comp (g := fun p : Frame × Ctx × ℕ × List ℕ => (p.1, p.2.2.1, p.2.2.1))
      (by fun_prop)).congr fun _ => rfl
  · exact (length (polyT_members_line.comp
      (g := fun p : Frame × Ctx × ℕ × List ℕ × ℕ => (p.1, p.2.2.1)) (by fun_prop))).congr
      fun _ => rfl
  · exact (two_pow (Unary.of_length (scopeL' (sc := fun p : RCNF × ℕ × List ℕ => p.1.scopes)
      (c := fun p => p.2.1) (scopes' (by fun_prop)) (by fun_prop)))).congr fun _ => rfl

open PolyTNode Groundwork.PolyT RingCSP.Alg.PolyTProto in
theorem polyT_child : PolyT fun p : Node × ℕ => rcspTree.child p.1 p.2 := by
  refine node_cases (fun n k => rcspTree.child n k) (const (Node.leaf 0)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- root
    refine (mk_znf (u := fun p : (List (List Unit) × RCNF) × ℕ => p.1.1.tail)
      (c := fun p => [genFrame p.1.2 (p.1.1.headD []).length p.2]) (by fun_prop)
      (cons' (polyT_genFrame.comp
        (g := fun p : (List (List Unit) × RCNF) × ℕ => (p.1.2, p.1.1.headD [], p.2)) (by fun_prop))
        (const []))).congr fun p => ?_
    rcases p with ⟨⟨_ | ⟨v, l⟩, G⟩, k⟩ <;> rfl
  · -- znf
    have hf : PolyT fun q : ((List (List Unit) × Ctx) × ℕ) × Frame × Ctx =>
        if ampOK (q.1.1.1.map List.length) q.2.1 = true
        then Node.sigma (q.1.1.1.map List.length) q.1.2 (q.2.1 :: q.2.2)
        else Node.bfProd q.1.2 (q.2.1 :: q.2.2) :=
      ite' (decide_eq_true (polyT_ampOK.comp
          (g := fun q : ((List (List Unit) × Ctx) × ℕ) × Frame × Ctx =>
            (q.1.1.1.map List.length, q.2.1)) (by fun_prop)))
        (mk_sigma (u := fun q : ((List (List Unit) × Ctx) × ℕ) × Frame × Ctx => q.1.1.1)
          (k := fun q => q.1.2) (c := fun q => q.2.1 :: q.2.2) (by fun_prop) (by fun_prop)
          (by fun_prop))
        (mk_bfProd (k := fun q : ((List (List Unit) × Ctx) × ℕ) × Frame × Ctx => q.1.2)
          (c := fun q => q.2.1 :: q.2.2) (by fun_prop) (by fun_prop))
    refine (listCases (l := fun p : (List (List Unit) × Ctx) × ℕ => p.1.2)
      (d := fun _ => Node.leaf 0)
      (f := fun p fr c => if ampOK (p.1.1.map List.length) fr = true
        then Node.sigma (p.1.1.map List.length) p.2 (fr :: c)
        else Node.bfProd p.2 (fr :: c)) (by fun_prop) (const _) hf).congr fun p => ?_
    rcases p with ⟨⟨u, _ | ⟨fr, c⟩⟩, k⟩ <;> rfl
  · -- sigma
    have hf : PolyT fun q : ((List (List Unit) × ℕ × Ctx) × ℕ) × Frame × Ctx =>
        Node.znf (q.1.1.1.tail.map List.length)
          (sigFrame (q.1.1.1.map List.length) q.1.1.2.1 q.2.1 q.1.2 :: q.2.1 :: q.2.2) :=
      mk_znf (u := fun q : ((List (List Unit) × ℕ × Ctx) × ℕ) × Frame × Ctx => q.1.1.1.tail)
        (c := fun q => sigFrame (q.1.1.1.map List.length) q.1.1.2.1 q.2.1 q.1.2 :: q.2.1 :: q.2.2)
        (by fun_prop)
        (cons' (polyT_sigFrame.comp
          (g := fun q : ((List (List Unit) × ℕ × Ctx) × ℕ) × Frame × Ctx =>
            (q.1.1.1, q.1.1.2.1, q.2.1, q.1.2)) (by fun_prop)) (by fun_prop))
    refine (listCases (l := fun p : (List (List Unit) × ℕ × Ctx) × ℕ => p.1.2.2)
      (d := fun _ => Node.leaf 0)
      (f := fun p fr c => Node.znf (p.1.1.tail.map List.length)
        (sigFrame (p.1.1.map List.length) p.1.2.1 fr p.2 :: fr :: c)) (by fun_prop) (const _)
      hf).congr fun p => ?_
    rcases p with ⟨⟨u, s, _ | ⟨fr, c⟩⟩, k⟩
    · rfl
    · simp only [rcspTree, Node.child, List.map_tail]
  · -- bfProd
    have hf : PolyT fun q : ((ℕ × Ctx) × ℕ) × Frame × Ctx =>
        Node.classSum q.2.1 q.2.2 q.1.2
          (listOf q.2.1.K (q.2.1.shape.mview (fun _ => 0) 0 (fun _ => 0) q.1.1.1 q.1.2)) :=
      mk_classSum (f := fun q : ((ℕ × Ctx) × ℕ) × Frame × Ctx => q.2.1) (c := fun q => q.2.2)
        (A := fun q => q.1.2) (by fun_prop) (by fun_prop) (by fun_prop)
        (polyT_classView.comp (g := fun q : ((ℕ × Ctx) × ℕ) × Frame × Ctx => (q.2.1, q.1.1.1, q.1.2))
          (by fun_prop))
    refine (listCases (l := fun p : (ℕ × Ctx) × ℕ => p.1.2) (d := fun _ => Node.leaf 0)
      (f := fun p fr c => Node.classSum fr c p.2
        (listOf fr.K (fr.shape.mview (fun _ => 0) 0 (fun _ => 0) p.1.1 p.2))) (by fun_prop)
      (const _) hf).congr fun p => ?_
    rcases p with ⟨⟨y, _ | ⟨fr, c⟩⟩, k⟩ <;> rfl
  · -- classSum
    exact (mk_classProd (f := fun p : (Frame × Ctx × ℕ × List ℕ) × ℕ => p.1.1) (c := fun p => p.1.2.1)
      (A := fun p => p.1.2.2.1) (z := fun p => p.1.2.2.2) (y := fun p => p.2) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).congr fun _ => rfl
  · -- classProd
    have hm : PolyT fun p : (Frame × Ctx × ℕ × List ℕ × ℕ) × ℕ =>
        (members p.1.1.g p.1.1.piF p.1.2.2.1).getD p.2 0 :=
      getD (polyT_members_class.comp
        (g := fun p : (Frame × Ctx × ℕ × List ℕ × ℕ) × ℕ => (p.1.1, p.1.2.2.1)) (by fun_prop))
        (by fun_prop) (const 0)
    exact (mk_lineSum (f := fun p : (Frame × Ctx × ℕ × List ℕ × ℕ) × ℕ => p.1.1)
      (c := fun p => p.1.2.1) (A := fun p => (members p.1.1.g p.1.1.piF p.1.2.2.1).getD p.2 0)
      (by fun_prop) (by fun_prop) hm
      (polyT_lineView.comp (g := fun p : (Frame × Ctx × ℕ × List ℕ × ℕ) × ℕ =>
        (p.1.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2, (members p.1.1.g p.1.1.piF p.1.2.2.1).getD p.2 0))
        (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk (by fun_prop)
          (prodMk (by fun_prop) hm)))))).congr fun _ => rfl
  · -- lineSum
    exact (mk_lineProd (f := fun p : (Frame × Ctx × ℕ × List ℕ) × ℕ => p.1.1) (c := fun p => p.1.2.1)
      (A := fun p => p.1.2.2.1) (z := fun p => p.1.2.2.2) (y := fun p => p.2) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).congr fun _ => rfl
  · -- lineProd
    have hm : PolyT fun p : (Frame × Ctx × ℕ × List ℕ × ℕ) × ℕ =>
        (members p.1.1.bN p.1.1.mu p.1.2.2.1).getD p.2 0 :=
      getD (polyT_members_line.comp
        (g := fun p : (Frame × Ctx × ℕ × List ℕ × ℕ) × ℕ => (p.1.1, p.1.2.2.1)) (by fun_prop))
        (by fun_prop) (const 0)
    exact (polyT_vertexNode.comp (g := fun p : (Frame × Ctx × ℕ × List ℕ × ℕ) × ℕ =>
      (p.1.1, p.1.2.1, (members p.1.1.bN p.1.1.mu p.1.2.2.1).getD p.2 0,
        listOf p.1.1.bN (p.1.1.baseShape.mview p.1.1.mu p.1.2.2.1 (getL p.1.2.2.2.1) p.1.2.2.2.2
          ((members p.1.1.bN p.1.1.mu p.1.2.2.1).getD p.2 0))))
      (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk hm
        (polyT_baseView.comp (g := fun p : (Frame × Ctx × ℕ × List ℕ × ℕ) × ℕ =>
          (p.1.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2,
            (members p.1.1.bN p.1.1.mu p.1.2.2.1).getD p.2 0))
          (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk (by fun_prop)
            (prodMk (by fun_prop) hm))))))))).congr fun _ => rfl
  · -- rtSum
    exact (mk_leaf (polyT_rtLeaf.comp (g := fun p : (RCNF × ℕ × List ℕ) × ℕ =>
      (p.1.1, p.1.2.1, p.1.2.2, p.2)) (by fun_prop))).congr fun _ => rfl

open PolyTNode Groundwork.PolyT in
theorem polyT_leaf : PolyT rcspTree.leaf :=
  node_fun rcspTree.leaf id' (const 0) (const 0) (const 0) (const 0) (const 0) (const 0) (const 0)
    (const 0) (const 0)

open PolyTNode Groundwork.PolyT RingCSP.Alg.PolyTProto in
theorem polyT_score : PolyT fun p : Node × ℕ => rcspTree.score p.1 p.2 := by
  refine node_cases (fun n k => rcspTree.score n k) (const 0) ?_ (const 0) ?_ (const 0) (const 0)
    (const 0) (const 0) (const 0) (const 0)
  · refine (polyT_frame_score.comp (polyT_genFrame.comp
      (g := fun p : (List (List Unit) × RCNF) × ℕ => (p.1.2, p.1.1.headD [], p.2))
      (by fun_prop))).congr fun p => ?_
    rcases p with ⟨⟨_ | ⟨v, l⟩, G⟩, k⟩ <;> rfl
  · have hf : PolyT fun q : ((List (List Unit) × ℕ × Ctx) × ℕ) × Frame × Ctx =>
        (sigFrame (q.1.1.1.map List.length) q.1.1.2.1 q.2.1 q.1.2).score :=
      polyT_frame_score.comp (polyT_sigFrame.comp
        (g := fun q : ((List (List Unit) × ℕ × Ctx) × ℕ) × Frame × Ctx =>
          (q.1.1.1, q.1.1.2.1, q.2.1, q.1.2)) (by fun_prop))
    refine (listCases (l := fun p : (List (List Unit) × ℕ × Ctx) × ℕ => p.1.2.2) (d := fun _ => 0)
      (f := fun p fr _ => (sigFrame (p.1.1.map List.length) p.1.2.1 fr p.2).score) (by fun_prop)
      (const 0) hf).congr fun p => ?_
    rcases p with ⟨⟨u, s, _ | ⟨fr, c⟩⟩, k⟩ <;> rfl

open PolyTNode Groundwork.PolyT in
theorem polyT_leafRoot : PolyT leafRoot := by
  refine (mk_root polyT_lr_u id').congr fun G => ?_
  show Node.root _ G = Node.root (ksOf (lrJ G)) G
  congr 1
  simp only [ksOf, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_reverse, List.mem_range] at hi
  simp [unary, min_eq_left (Nat.lt_succ_iff.1 hi)]

/-- **The evaluator of the tree of the algorithm is `IsPolyT`.** -/
theorem rcsp_evalM_isPolyT : Nonempty (IsPolyT rcspTree.evalM) :=
  rcspTree.evalM_isPolyT polyT_kind polyT_arity polyT_child polyT_leaf polyT_score

end RingCSP.Alg
