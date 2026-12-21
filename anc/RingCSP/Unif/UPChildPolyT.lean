module

public import RingCSP.Unif.UPAuxPolyT
public import RingCSP.Unif.UPTabPolyT

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Alg Groundwork

/-! ### Helpers (private to this file) -/

namespace UPChildPolyT

open Groundwork.PolyT RingCSP.Alg.PolyTProto

/-- Levels from their unary representation. -/
private def ofKs (u : KsRep) : List (ℕ × ℕ) := u.map fun q => (q.1.length, q.2.length)

/-- A node with the levels in unary and frames, tables, shape data kept as they are (same words
as `UNode.rep`). -/
private abbrev NiceRep : Type :=
  ℤ ⊕ UO ⊕ SData ⊕ (SData × ℕ) ⊕ (KsRep × SData) ⊕ (KsRep × UCtx) ⊕ (KsRep × PTab × UCtx) ⊕
    (KsRep × PTab × ℕ × UCtx) ⊕ (ℕ × UCtx) ⊕ (UFrame × UCtx × ℕ × List ℕ) ⊕
    (UFrame × UCtx × ℕ × List ℕ × ℕ) ⊕ (UFrame × UCtx × ℕ × List ℕ) ⊕
    (UFrame × UCtx × ℕ × List ℕ × ℕ) ⊕ (SData × ℕ × List ℕ)

private def toNice : UNode → NiceRep
  | .cst v => .inl v
  | .ev q => .inr (.inl q)
  | .bfAll sd => .inr (.inr (.inl sd))
  | .bfAsg sd φ => .inr (.inr (.inr (.inl (sd, φ))))
  | .root ks sd => .inr (.inr (.inr (.inr (.inl (ksRep ks, sd)))))
  | .znf ks ctx => .inr (.inr (.inr (.inr (.inr (.inl (ksRep ks, ctx))))))
  | .ampSum ks tab ctx => .inr (.inr (.inr (.inr (.inr (.inr (.inl (ksRep ks, tab, ctx)))))))
  | .sigma ks tab s ctx =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (ksRep ks, tab, s, ctx))))))))
  | .bfProd y ctx => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (y, ctx)))))))))
  | .classSum fr ctx A z =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (fr, ctx, A, z))))))))))
  | .classProd fr ctx A z y =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (fr, ctx, A, z, y)))))))))))
  | .lineSum fr ctx a w =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (fr, ctx, a,
      w))))))))))))
  | .lineProd fr ctx a w y =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (fr, ctx, a, w,
      y)))))))))))))
  | .rtSumS sd c w =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (sd, c,
      w)))))))))))))

private def ofNice : NiceRep → UNode :=
  Sum.elim (fun v => .cst v) <| Sum.elim (fun q => .ev q) <| Sum.elim (fun sd => .bfAll sd) <|
  Sum.elim (fun q => .bfAsg q.1 q.2) <| Sum.elim (fun q => .root (ofKs q.1) q.2) <|
  Sum.elim (fun q => .znf (ofKs q.1) q.2) <|
  Sum.elim (fun q => .ampSum (ofKs q.1) q.2.1 q.2.2) <|
  Sum.elim (fun q => .sigma (ofKs q.1) q.2.1 q.2.2.1 q.2.2.2) <|
  Sum.elim (fun q => .bfProd q.1 q.2) <|
  Sum.elim (fun q => .classSum q.1 q.2.1 q.2.2.1 q.2.2.2) <|
  Sum.elim (fun q => .classProd q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) <|
  Sum.elim (fun q => .lineSum q.1 q.2.1 q.2.2.1 q.2.2.2) <|
  Sum.elim (fun q => .lineProd q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) <|
  fun q => .rtSumS q.1 q.2.1 q.2.2

private theorem unaryU_length (u : List Unit) : unaryU u.length = u := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [unaryU, List.replicate_succ] at ih ⊢; exact ih

private theorem ksRep_ofKs (u : KsRep) : ksRep (ofKs u) = u := by
  simp [ksRep, ofKs, Function.comp_def, unaryU_length]

private theorem ofKs_ksRep (ks : List (ℕ × ℕ)) : ofKs (ksRep ks) = ks := by
  simp [ksRep, ofKs, Function.comp_def, unaryU]

private theorem toV_ctx (ctx : UCtx) : Enc.toV ctx = Enc.toV (ctx.map UFrame.rep) := by
  induction ctx with
  | nil => rfl
  | cons fr ctx ih =>
    show TM.V.cons (Enc.toV fr.rep) (Enc.toV ctx) =
      TM.V.cons (Enc.toV fr.rep) (Enc.toV (ctx.map UFrame.rep))
    rw [ih]

private theorem toV_inl {α β : Type} [Enc α] [Enc β] (x : α) :
    Enc.toV (Sum.inl x : α ⊕ β) = TM.V.cons (.bit false) (Enc.toV x) := rfl

private theorem toV_inr {α β : Type} [Enc α] [Enc β] (x : β) :
    Enc.toV (Sum.inr x : α ⊕ β) = TM.V.cons (.bit true) (Enc.toV x) := rfl

private theorem toV_pair {α β : Type} [Enc α] [Enc β] (a : α) (b : β) :
    Enc.toV (a, b) = TM.V.cons (Enc.toV a) (Enc.toV b) := rfl

private theorem toV_frame (fr : UFrame) : Enc.toV fr = Enc.toV fr.rep := rfl
private theorem toV_tab (t : PTab) : Enc.toV t = Enc.toV t.rep := rfl

set_option synthInstance.maxSize 4000 in
private theorem toV_node (n : UNode) : Enc.toV n = Enc.toV (toNice n) := by
  cases n <;> simp only [toNice] <;>
    first
    | rfl
    | (show Enc.toV (UNode.rep _) = _; simp only [UNode.rep]
       simp only [toV_inl, toV_inr, toV_pair, toV_ctx, toV_frame, toV_tab])

set_option synthInstance.maxSize 4000 in
private theorem toNice_ofNice (r : NiceRep) : toNice (ofNice r) = r := by
  rcases r with v | q | sd | q | ⟨u, sd⟩ | ⟨u, c⟩ | ⟨u, t, c⟩ | ⟨u, t, s, c⟩ | q | q | q | q | q |
    q <;> simp [ofNice, toNice, ksRep_ofKs]

private theorem ofNice_toNice (n : UNode) : ofNice (toNice n) = n := by
  cases n <;> simp [ofNice, toNice, ofKs_ksRep]

set_option synthInstance.maxSize 4000 in
private theorem wd_node (n : UNode) : wd n = wd (toNice n) := by
  unfold wd; rw [toV_node]

set_option synthInstance.maxSize 4000 in
/-- Build a node from its nice representation. -/
private theorem mkNode {α : Type} [Enc α] {s : α → NiceRep} (hs : PolyT s) :
    PolyT fun x => ofNice (s x) :=
  PolyT.of_wd hs id (fun _ => rfl) (fun x => by rw [wd_node, toNice_ofNice]; rfl)

set_option synthInstance.maxSize 4000 in
private theorem node_ctx {γ β : Type} [Enc γ] [Enc β] (F : UNode → γ → β)
    (h : PolyT fun p : NiceRep × γ => F (ofNice p.1) p.2) :
    PolyT fun p : UNode × γ => F p.1 p.2 :=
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

set_option synthInstance.maxSize 4000 in
/-- Case split of a node function with a context. -/
private theorem node_cases {γ β : Type} [Enc γ] [Enc β] (F : UNode → γ → β)
    (h1 : PolyT fun p : ℤ × γ => F (.cst p.1) p.2)
    (h2 : PolyT fun p : UO × γ => F (.ev p.1) p.2)
    (h3 : PolyT fun p : SData × γ => F (.bfAll p.1) p.2)
    (h4 : PolyT fun p : (SData × ℕ) × γ => F (.bfAsg p.1.1 p.1.2) p.2)
    (h5 : PolyT fun p : (KsRep × SData) × γ => F (.root (ofKs p.1.1) p.1.2) p.2)
    (h6 : PolyT fun p : (KsRep × UCtx) × γ => F (.znf (ofKs p.1.1) p.1.2) p.2)
    (h7 : PolyT fun p : (KsRep × PTab × UCtx) × γ =>
      F (.ampSum (ofKs p.1.1) p.1.2.1 p.1.2.2) p.2)
    (h8 : PolyT fun p : (KsRep × PTab × ℕ × UCtx) × γ =>
      F (.sigma (ofKs p.1.1) p.1.2.1 p.1.2.2.1 p.1.2.2.2) p.2)
    (h9 : PolyT fun p : (ℕ × UCtx) × γ => F (.bfProd p.1.1 p.1.2) p.2)
    (h10 : PolyT fun p : (UFrame × UCtx × ℕ × List ℕ) × γ =>
      F (.classSum p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) p.2)
    (h11 : PolyT fun p : (UFrame × UCtx × ℕ × List ℕ × ℕ) × γ =>
      F (.classProd p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2) p.2)
    (h12 : PolyT fun p : (UFrame × UCtx × ℕ × List ℕ) × γ =>
      F (.lineSum p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) p.2)
    (h13 : PolyT fun p : (UFrame × UCtx × ℕ × List ℕ × ℕ) × γ =>
      F (.lineProd p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2) p.2)
    (h14 : PolyT fun p : (SData × ℕ × List ℕ) × γ => F (.rtSumS p.1.1 p.1.2.1 p.1.2.2) p.2) :
    PolyT fun p : UNode × γ => F p.1 p.2 := by
  refine node_ctx F ?_
  refine sum_ctx (fun r c => F (ofNice r) c) h1 ?_
  refine sum_ctx (fun r c => F (ofNice (.inr r)) c) h2 ?_
  refine sum_ctx (fun r c => F (ofNice (.inr (.inr r))) c) h3 ?_
  refine sum_ctx (fun r c => F (ofNice (.inr (.inr (.inr r)))) c) h4 ?_
  refine sum_ctx (fun r c => F (ofNice (.inr (.inr (.inr (.inr r))))) c) h5 ?_
  refine sum_ctx (fun r c => F (ofNice (.inr (.inr (.inr (.inr (.inr r)))))) c) h6 ?_
  refine sum_ctx (fun r c => F (ofNice (.inr (.inr (.inr (.inr (.inr (.inr r))))))) c) h7 ?_
  refine sum_ctx (fun r c => F (ofNice (.inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))) c)
    h8 ?_
  refine sum_ctx
    (fun r c => F (ofNice (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))))) c) h9 ?_
  refine sum_ctx
    (fun r c => F (ofNice (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))))) c)
    h10 ?_
  refine sum_ctx (fun r c => F (ofNice
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))))))) c) h11 ?_
  refine sum_ctx (fun r c => F (ofNice
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))))))) c) h12 ?_
  exact sum_ctx (fun r c => F (ofNice
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))))))))) c)
    h13 h14

/-! #### Constructors -/

section ctors

variable {α : Type} [Enc α]

set_option synthInstance.maxSize 4000

private theorem mk_cst {v : α → ℤ} (hv : PolyT v) : PolyT fun x => UNode.cst (v x) :=
  (mkNode (s := fun x => .inl (v x)) (by fun_prop)).congr fun _ => rfl

private theorem mk_ev {q : α → UO} (hq : PolyT q) : PolyT fun x => UNode.ev (q x) :=
  (mkNode (s := fun x => .inr (.inl (q x))) (by fun_prop)).congr fun _ => rfl

private theorem mk_bfAsg {sd : α → SData} {k : α → ℕ} (hs : PolyT sd) (hk : PolyT k) :
    PolyT fun x => UNode.bfAsg (sd x) (k x) :=
  (mkNode (s := fun x => .inr (.inr (.inr (.inl (sd x, k x))))) (by fun_prop)).congr
    fun _ => rfl

private theorem mk_znf {u : α → KsRep} {c : α → UCtx} (hu : PolyT u) (hc : PolyT c) :
    PolyT fun x => UNode.znf (ofKs (u x)) (c x) :=
  (mkNode (s := fun x => .inr (.inr (.inr (.inr (.inr (.inl (u x, c x)))))))
    (by fun_prop)).congr fun _ => rfl

private theorem mk_ampSum {u : α → KsRep} {t : α → PTab} {c : α → UCtx} (hu : PolyT u)
    (ht : PolyT t) (hc : PolyT c) :
    PolyT fun x => UNode.ampSum (ofKs (u x)) (t x) (c x) :=
  (mkNode (s := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inl (u x, t x, c x))))))))
    (by fun_prop)).congr fun _ => rfl

private theorem mk_sigma {u : α → KsRep} {t : α → PTab} {k : α → ℕ} {c : α → UCtx}
    (hu : PolyT u) (ht : PolyT t) (hk : PolyT k) (hc : PolyT c) :
    PolyT fun x => UNode.sigma (ofKs (u x)) (t x) (k x) (c x) :=
  (mkNode (s := fun x =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (u x, t x, k x, c x)))))))))
    (by fun_prop)).congr fun _ => rfl

private theorem mk_bfProd {k : α → ℕ} {c : α → UCtx} (hk : PolyT k) (hc : PolyT c) :
    PolyT fun x => UNode.bfProd (k x) (c x) :=
  (mkNode (s := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k x, c x))))))))))
    (by fun_prop)).congr fun _ => rfl

private theorem mk_classSum {f : α → UFrame} {c : α → UCtx} {A : α → ℕ} {z : α → List ℕ}
    (hf : PolyT f) (hc : PolyT c) (hA : PolyT A) (hz : PolyT z) :
    PolyT fun x => UNode.classSum (f x) (c x) (A x) (z x) :=
  (mkNode (s := fun x =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (f x, c x, A x, z x)))))))))))
    (by fun_prop)).congr fun _ => rfl

private theorem mk_classProd {f : α → UFrame} {c : α → UCtx} {A : α → ℕ} {z : α → List ℕ}
    {y : α → ℕ} (hf : PolyT f) (hc : PolyT c) (hA : PolyT A) (hz : PolyT z) (hy : PolyT y) :
    PolyT fun x => UNode.classProd (f x) (c x) (A x) (z x) (y x) :=
  (mkNode (s := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl (f x, c x, A x, z x, y x))))))))))))
    (by fun_prop)).congr fun _ => rfl

private theorem mk_lineSum {f : α → UFrame} {c : α → UCtx} {A : α → ℕ} {z : α → List ℕ}
    (hf : PolyT f) (hc : PolyT c) (hA : PolyT A) (hz : PolyT z) :
    PolyT fun x => UNode.lineSum (f x) (c x) (A x) (z x) :=
  (mkNode (s := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl (f x, c x, A x, z x)))))))))))))
    (by fun_prop)).congr fun _ => rfl

private theorem mk_lineProd {f : α → UFrame} {c : α → UCtx} {A : α → ℕ} {z : α → List ℕ}
    {y : α → ℕ} (hf : PolyT f) (hc : PolyT c) (hA : PolyT A) (hz : PolyT z) (hy : PolyT y) :
    PolyT fun x => UNode.lineProd (f x) (c x) (A x) (z x) (y x) :=
  (mkNode (s := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl (f x, c x, A x, z x, y x))))))))))))))
    (by fun_prop)).congr fun _ => rfl

end ctors

/-! #### Frame helpers -/

private abbrev FrNice : Type :=
  (SData × List Unit × List ℕ) ⊕ (List (List ℕ) × ℕ × PTab × List Unit × List ℕ)

private def frOfNice : FrNice → UFrame
  | .inl (sd, u, pi) => .gen sd u.length pi
  | .inr (T, s, t, u, pi) => .amp T s t u.length pi

private def frToNice : UFrame → FrNice
  | .gen sd K pi => .inl (sd, unaryU K, pi)
  | .amp T s t K pi => .inr (T, s, t, unaryU K, pi)

private theorem frOfNice_toNice (fr : UFrame) : frOfNice (frToNice fr) = fr := by
  cases fr <;> simp [frToNice, frOfNice, unaryU]

private theorem frame_ctx {γ β : Type} [Enc γ] [Enc β] (F : UFrame → γ → β)
    (hg : PolyT fun p : (SData × List Unit × List ℕ) × γ =>
      F (.gen p.1.1 p.1.2.1.length p.1.2.2) p.2)
    (ha : PolyT fun p : (List (List ℕ) × ℕ × PTab × List Unit × List ℕ) × γ =>
      F (.amp p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1.length p.1.2.2.2.2) p.2) :
    PolyT fun p : UFrame × γ => F p.1 p.2 := by
  have h : PolyT fun p : FrNice × γ => F (frOfNice p.1) p.2 :=
    (sum_ctx (fun r c => F (frOfNice r) c) hg ha).congr fun p => by
      rcases p with ⟨(⟨sd, u, pi⟩ | ⟨T, s, t, u, pi⟩), c⟩ <;> rfl
  exact PolyT.of_wd h (fun p => (frToNice p.1, p.2))
    (fun p => by rcases p with ⟨(_ | _), c⟩ <;> rfl)
    (fun p => by simp [frOfNice_toNice])

private theorem sd_rep : PolyT fun sd : SData => sd.rep :=
  PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)

section generic

variable {α : Type} [Enc α]

private theorem sd_sc {sd : α → SData} (h : PolyT sd) : PolyT fun x => (sd x).sc :=
  (snd (snd (snd (sd_rep.comp h)))).congr fun _ => rfl

private theorem rects' {g : α → ℕ} (hg : Unary g) : PolyT fun x => rects (g x) := by
  unfold rects
  have hp : PolyT fun q : α × (ℕ × ℕ) => pairs (g q.1) := pairs_polyT (hg.comp (by fun_prop))
  exact flatMap (f := fun x p => (pairs (g x)).map fun p' => (p, p'))
    (map (f := fun (q : α × (ℕ × ℕ)) p' => (q.2, p')) (by fun_prop) hp) (pairs_polyT hg)

private theorem unary_nRect {g : α → ℕ} (hg : Unary g) : Unary fun x => nRect (g x) :=
  Unary.of_length (rects' hg)

private theorem edgesOver' {N : α → ℕ} {μ : α → ℕ → ℕ} {A B : α → ℕ} (hN : Unary N)
    (hμ : PolyT fun p : α × ℕ => μ p.1 p.2) (hA : PolyT A) (hB : PolyT B) :
    PolyT fun x => edgesOver (N x) (μ x) (A x) (B x) := by
  unfold edgesOver
  have h1 : PolyT fun p : α × (ℕ × ℕ) => μ p.1 p.2.1 :=
    hμ.comp (g := fun p : α × (ℕ × ℕ) => (p.1, p.2.1)) (by fun_prop)
  have h2 : PolyT fun p : α × (ℕ × ℕ) => μ p.1 p.2.2 :=
    hμ.comp (g := fun p : α × (ℕ × ℕ) => (p.1, p.2.2)) (by fun_prop)
  have hA' : PolyT fun p : α × (ℕ × ℕ) => A p.1 := hA.comp (by fun_prop)
  have hB' : PolyT fun p : α × (ℕ × ℕ) => B p.1 := hB.comp (by fun_prop)
  exact filter (f := fun x (e : ℕ × ℕ) =>
      decide ((μ x e.1 = A x ∧ μ x e.2 = B x) ∨ (μ x e.1 = B x ∧ μ x e.2 = A x)))
    (decide_or (decide_and (decide_eq h1 hA') (decide_eq h2 hB'))
      (decide_and (decide_eq h1 hB') (decide_eq h2 hA'))) (pairs_polyT hN)

private theorem members' {N : α → ℕ} {μ : α → ℕ → ℕ} {A : α → ℕ} (hN : Unary N)
    (hμ : PolyT fun p : α × ℕ => μ p.1 p.2) (hA : PolyT A) :
    PolyT fun x => members (N x) (μ x) (A x) :=
  filter (f := fun x a => decide (μ x a = A x)) (decide_eq hμ (hA.comp (by fun_prop))) (range hN)

private theorem listOf' {N : α → ℕ} {w : α → ℕ → ℕ} (hN : Unary N)
    (hw : PolyT fun p : α × ℕ => w p.1 p.2) : PolyT fun x => listOf (N x) (w x) :=
  map hw (range hN)

private theorem edgeDigit' {N : α → ℕ} {d : α → ℕ → ℕ → ℕ} {μ : α → ℕ → ℕ} {A B c a b : α → ℕ}
    (hN : Unary N) (hd : PolyT fun p : α × ℕ × ℕ => d p.1 p.2.1 p.2.2)
    (hμ : PolyT fun p : α × ℕ => μ p.1 p.2) (hA : PolyT A) (hB : PolyT B) (hc : PolyT c)
    (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => (shapeCG (N x) (d x)).edgeDigit (edgesOver (N x) (μ x) (A x) (B x)) (c x)
      (min (a x) (b x), max (a x) (b x)) := by
  have hE := edgesOver' hN hμ hA hB
  have hl := map (f := fun x (e : ℕ × ℕ) => d x e.1 e.2) hd hE
  have hi : PolyT fun x =>
      (edgesOver (N x) (μ x) (A x) (B x)).idxOf (min (a x) (b x), max (a x) (b x)) :=
    idxOf (by fun_prop) hE
  exact (mrDigit_polyT.comp (g := fun x => (_, c x, _)) (prodMk hl (prodMk hc hi))).congr
    fun _ => rfl

private theorem mview' {N : α → ℕ} {d : α → ℕ → ℕ → ℕ} {μ : α → ℕ → ℕ} {z : α → ℕ → ℕ}
    {A y a : α → ℕ}
    (hN : Unary N) (hd : PolyT fun p : α × ℕ × ℕ => d p.1 p.2.1 p.2.2)
    (hμ : PolyT fun p : α × ℕ => μ p.1 p.2) (hz : PolyT fun p : α × ℕ => z p.1 p.2)
    (hA : PolyT A) (hy : PolyT y) (ha : PolyT a) :
    PolyT fun p : α × ℕ =>
      (shapeCG (N p.1) (d p.1)).mview (μ p.1) (A p.1) (z p.1) (y p.1) (a p.1) p.2 := by
  have hN' : Unary fun p : α × ℕ => N p.1 := hN.comp (by fun_prop)
  have hd' : PolyT fun q : (α × ℕ) × ℕ × ℕ => d q.1.1 q.2.1 q.2.2 :=
    hd.comp (g := fun q : (α × ℕ) × ℕ × ℕ => (q.1.1, q.2)) (by fun_prop)
  have hμ' : PolyT fun q : (α × ℕ) × ℕ => μ q.1.1 q.2 :=
    hμ.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop)
  have hA' : PolyT fun p : α × ℕ => A p.1 := hA.comp (by fun_prop)
  have hy' : PolyT fun p : α × ℕ => y p.1 := hy.comp (by fun_prop)
  have ha' : PolyT fun p : α × ℕ => a p.1 := ha.comp (by fun_prop)
  have hb' : PolyT fun p : α × ℕ => p.2 := by fun_prop
  have hμb : PolyT fun p : α × ℕ => μ p.1 p.2 := hμ
  have hzb : PolyT fun p : α × ℕ => z p.1 (μ p.1 p.2) :=
    hz.comp (g := fun p : α × ℕ => (p.1, μ p.1 p.2)) (prodMk (by fun_prop) hμb)
  have e1 := edgeDigit' (N := fun p : α × ℕ => N p.1) (d := fun p => d p.1) (μ := fun p => μ p.1)
    (A := fun p => A p.1) (B := fun p => A p.1) (c := fun p => y p.1) (a := fun p => a p.1)
    (b := fun p => p.2) hN' hd' hμ' hA' hA' hy' ha' hb'
  have e2 := edgeDigit' (N := fun p : α × ℕ => N p.1) (d := fun p => d p.1) (μ := fun p => μ p.1)
    (A := fun p => A p.1) (B := fun p => μ p.1 p.2) (c := fun p => z p.1 (μ p.1 p.2))
    (a := fun p => a p.1) (b := fun p => p.2) hN' hd' hμ' hA' hμb hzb ha' hb'
  have h := ite' (c := fun p : α × ℕ => p.2 < N p.1 ∧ p.2 ≠ a p.1)
    (decide_and (decide_lt hb' (Unary.poly hN')) (decide_ne hb' ha'))
    (ite' (c := fun p : α × ℕ => μ p.1 p.2 = A p.1) (decide_eq hμb hA') e1 e2) (const 0)
  exact h

end generic

private theorem unary_bN : Unary UFrame.bN := by
  have hg : Unary fun p : (SData × List Unit × List ℕ) × Unit => p.1.1.sc.length :=
    Unary.of_length (sd_sc (by fun_prop))
  have hgl : Unary fun p : (List (List ℕ) × ℕ × PTab × List Unit × List ℕ) × Unit =>
      p.1.2.2.2.2.length := Unary.of_length (by fun_prop)
  have ha : Unary fun p : (List (List ℕ) × ℕ × PTab × List Unit × List ℕ) × Unit =>
      p.1.2.2.2.2.length * p.1.2.2.2.2.length + 2 * nRect p.1.2.2.2.2.length :=
    (hgl.mul hgl).add ((Unary.const 2).mul (unary_nRect hgl))
  have hb : PolyT fun p : UFrame × Unit => List.replicate p.1.bN () :=
    frame_ctx (fun fr _ => List.replicate fr.bN ()) (hg.congr fun _ => rfl)
      (ha.congr fun _ => rfl)
  exact hb.comp (g := fun fr : UFrame => (fr, ())) (by fun_prop)

private theorem polyT_classView :
    PolyT fun p : UFrame × ℕ × ℕ =>
      listOf p.1.K (p.1.shape.mview (fun _ => 0) 0 (fun _ => 0) p.2.1 p.2.2) := by
  have hK : Unary fun p : UFrame × ℕ × ℕ => p.1.K := unary_frame_K.comp (by fun_prop)
  exact listOf' (N := fun p : UFrame × ℕ × ℕ => p.1.K)
    (w := fun p => (shapeCG p.1.K p.1.d).mview (fun _ => 0) 0 (fun _ => 0) p.2.1 p.2.2) hK
    (mview' (N := fun p : UFrame × ℕ × ℕ => p.1.K) (d := fun p => p.1.d) (μ := fun _ _ => 0)
      (z := fun _ _ => 0) (A := fun _ => 0) (y := fun p => p.2.1) (a := fun p => p.2.2) hK
      (polyT_frame_d.comp (g := fun q : (UFrame × ℕ × ℕ) × ℕ × ℕ => (q.1.1, q.2)) (by fun_prop))
      (const 0) (const 0) (const 0) (by fun_prop) (by fun_prop))

private theorem polyT_lineView :
    PolyT fun p : UFrame × ℕ × List ℕ × ℕ × ℕ =>
      listOf p.1.g (p.1.lineShape.mview p.1.piF p.2.1 (getL p.2.2.1) p.2.2.2.1 p.2.2.2.2) := by
  have hN : Unary fun p : UFrame × ℕ × List ℕ × ℕ × ℕ => p.1.g :=
    unary_frame_g.comp (by fun_prop)
  unfold getL
  exact listOf' (N := fun p : UFrame × ℕ × List ℕ × ℕ × ℕ => p.1.g)
    (w := fun p => (shapeCG p.1.g p.1.lineD).mview p.1.piF p.2.1 (fun b => p.2.2.1.getD b 0)
      p.2.2.2.1 p.2.2.2.2) hN
    (mview' (N := fun p : UFrame × ℕ × List ℕ × ℕ × ℕ => p.1.g) (d := fun p => p.1.lineD)
      (μ := fun p => p.1.piF) (z := fun p b => p.2.2.1.getD b 0) (A := fun p => p.2.1)
      (y := fun p => p.2.2.2.1) (a := fun p => p.2.2.2.2) hN
      (polyT_frame_lineD.comp (g := fun q : (UFrame × ℕ × List ℕ × ℕ × ℕ) × ℕ × ℕ => (q.1.1, q.2))
        (by fun_prop))
      (polyT_frame_piF.comp (g := fun q : (UFrame × ℕ × List ℕ × ℕ × ℕ) × ℕ => (q.1.1, q.2))
        (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

private theorem polyT_baseView :
    PolyT fun p : UFrame × ℕ × List ℕ × ℕ × ℕ =>
      listOf p.1.bN (p.1.baseShape.mview p.1.mu p.2.1 (getL p.2.2.1) p.2.2.2.1 p.2.2.2.2) := by
  have hN : Unary fun p : UFrame × ℕ × List ℕ × ℕ × ℕ => p.1.bN := unary_bN.comp (by fun_prop)
  unfold getL
  exact listOf' (N := fun p : UFrame × ℕ × List ℕ × ℕ × ℕ => p.1.bN)
    (w := fun p => (shapeCG p.1.bN p.1.bD).mview p.1.mu p.2.1 (fun b => p.2.2.1.getD b 0)
      p.2.2.2.1 p.2.2.2.2) hN
    (mview' (N := fun p : UFrame × ℕ × List ℕ × ℕ × ℕ => p.1.bN) (d := fun p => p.1.bD)
      (μ := fun p => p.1.mu) (z := fun p b => p.2.2.1.getD b 0) (A := fun p => p.2.1)
      (y := fun p => p.2.2.2.1) (a := fun p => p.2.2.2.2) hN
      (polyT_frame_bD.comp (g := fun q : (UFrame × ℕ × List ℕ × ℕ × ℕ) × ℕ × ℕ => (q.1.1, q.2))
        (by fun_prop))
      (polyT_frame_mu.comp (g := fun q : (UFrame × ℕ × List ℕ × ℕ × ℕ) × ℕ => (q.1.1, q.2))
        (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

private theorem polyT_members_line : PolyT fun p : UFrame × ℕ => members p.1.bN p.1.mu p.2 :=
  members' (N := fun p : UFrame × ℕ => p.1.bN) (μ := fun p => p.1.mu) (A := fun p => p.2)
    (unary_bN.comp (by fun_prop))
    (polyT_frame_mu.comp (g := fun q : (UFrame × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop))
    (by fun_prop)

private theorem polyT_members_class : PolyT fun p : UFrame × ℕ => members p.1.g p.1.piF p.2 :=
  members' (N := fun p : UFrame × ℕ => p.1.g) (μ := fun p => p.1.piF) (A := fun p => p.2)
    (unary_frame_g.comp (by fun_prop))
    (polyT_frame_piF.comp (g := fun q : (UFrame × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop))
    (by fun_prop)

end UPChildPolyT

open UPChildPolyT Groundwork.PolyT RingCSP.Alg.PolyTProto in
/-- **P12.** -/
theorem polyT_childU (c1 cp : ℕ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    PolyT fun p : UNode × ℕ × List Unit =>
      if needU cp p.1 ≤ p.2.2.length then (uTree c1).child p.1 p.2.1 else p.1 := by
  refine (node_cases (γ := ℕ × List Unit)
    (fun n γ => if needU cp n ≤ γ.2.length then (uTree c1).child n γ.1 else n)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).congr fun _ => rfl
  · -- cst
    exact (mk_cst (const 0)).congr fun p => by simp only [needU, Nat.zero_le, ↓reduceIte]; rfl
  · -- ev
    exact (mk_cst (const 0)).congr fun p => by simp only [needU, Nat.zero_le, ↓reduceIte]; rfl
  · -- bfAll
    exact (mk_bfAsg (sd := fun p : SData × ℕ × List Unit => p.1) (k := fun p => p.2.1)
      (by fun_prop) (by fun_prop)).congr fun p => by
        simp only [needU, Nat.zero_le, ↓reduceIte]; rfl
  · -- bfAsg
    exact (mk_ev (polyT_bfQuery.comp (g := fun p : (SData × ℕ) × ℕ × List Unit =>
      (p.1.1, p.1.2, p.2.1)) (by fun_prop))).congr fun p => by
        simp only [needU, Nat.zero_le, ↓reduceIte]; rfl
  · -- root
    refine (mk_znf (u := fun p : (KsRep × SData) × ℕ × List Unit => p.1.1.tail)
      (c := fun p => [genFrameU p.1.2 (p.1.1.headD ([], [])).1.length p.2.1]) (by fun_prop)
      (cons' (polyT_genFrameU.comp
        (g := fun p : (KsRep × SData) × ℕ × List Unit => (p.1.2, (p.1.1.headD ([], [])).1, p.2.1))
        (by fun_prop)) (const []))).congr fun p => ?_
    simp only [needU, Nat.zero_le, ↓reduceIte]
    rcases p with ⟨⟨_ | ⟨v, l⟩, sd⟩, k, pad⟩ <;> rfl
  · -- znf
    have hf : PolyT fun q : ((KsRep × UCtx) × ℕ × List Unit) × UFrame × UCtx =>
        if ampOKU (ofKs q.1.1.1) q.2.1 = true then
          (if cp * lamFr q.2.1 < Nat.size q.1.2.2.length then
            UNode.ampSum (ofKs q.1.1.1)
              ((fun p : List Unit × ℕ =>
                if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default)
                (q.1.2.2, lamFr q.2.1)) (q.2.1 :: q.2.2)
          else UNode.znf (ofKs q.1.1.1) (q.2.1 :: q.2.2))
        else UNode.bfProd q.1.2.1 (q.2.1 :: q.2.2) := by
      have hlam : PolyT fun q : ((KsRep × UCtx) × ℕ × List Unit) × UFrame × UCtx =>
          lamFr q.2.1 := polyT_lamFr.comp (by fun_prop)
      refine ite' (decide_eq_true (polyT_ampOKU.comp
          (g := fun q : ((KsRep × UCtx) × ℕ × List Unit) × UFrame × UCtx => (q.1.1.1, q.2.1))
          (by fun_prop))) (ite' (decide_lt (mul (const cp) hlam) (size' (length (by fun_prop))))
          ?_ ?_) ?_
      · exact mk_ampSum (u := fun q : ((KsRep × UCtx) × ℕ × List Unit) × UFrame × UCtx =>
          q.1.1.1) (c := fun q => q.2.1 :: q.2.2) (by fun_prop)
          (htab.comp (g := fun q : ((KsRep × UCtx) × ℕ × List Unit) × UFrame × UCtx =>
            (q.1.2.2, lamFr q.2.1)) (prodMk (by fun_prop) hlam)) (by fun_prop)
      · exact mk_znf (u := fun q : ((KsRep × UCtx) × ℕ × List Unit) × UFrame × UCtx => q.1.1.1)
          (c := fun q => q.2.1 :: q.2.2) (by fun_prop) (by fun_prop)
      · exact mk_bfProd (k := fun q : ((KsRep × UCtx) × ℕ × List Unit) × UFrame × UCtx => q.1.2.1)
          (c := fun q => q.2.1 :: q.2.2) (by fun_prop) (by fun_prop)
    refine (listCases (l := fun p : (KsRep × UCtx) × ℕ × List Unit => p.1.2)
      (d := fun _ => UNode.cst 0)
      (f := fun p fr c => if ampOKU (ofKs p.1.1) fr = true then
          (if cp * lamFr fr < Nat.size p.2.2.length then
            UNode.ampSum (ofKs p.1.1)
              ((fun p : List Unit × ℕ =>
                if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default)
                (p.2.2, lamFr fr)) (fr :: c)
          else UNode.znf (ofKs p.1.1) (fr :: c))
        else UNode.bfProd p.2.1 (fr :: c)) (by fun_prop) (const _) hf).congr fun p => ?_
    rcases p with ⟨⟨u, _ | ⟨fr, c⟩⟩, k, pad⟩
    · simp only [needU, Nat.zero_le, ↓reduceIte]; rfl
    · show (if ampOKU (ofKs u) fr = true then _ else _) = _
      simp only [needU, uTree, UNode.child]
      by_cases ha : ampOKU (ofKs u) fr = true
      · simp only [ha, ↓reduceIte]
        by_cases hs : cp * lamFr fr < Nat.size pad.length
        · have hs' := Nat.lt_size.1 hs
          simp only [hs, hs', ↓reduceIte]
        · have hs' : ¬ 2 ^ (cp * lamFr fr) ≤ pad.length := fun h => hs (Nat.lt_size.2 h)
          simp only [hs, hs', ↓reduceIte]
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, Nat.zero_le]
  · -- ampSum
    exact (mk_sigma (u := fun p : (KsRep × PTab × UCtx) × ℕ × List Unit => p.1.1)
      (t := fun p => p.1.2.1) (k := fun p => p.2.1) (c := fun p => p.1.2.2) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop)).congr fun p => by
        simp only [needU, Nat.zero_le, ↓reduceIte]; rfl
  · -- sigma
    have hf : PolyT fun q : ((KsRep × PTab × ℕ × UCtx) × ℕ × List Unit) × UFrame × UCtx =>
        UNode.znf (ofKs q.1.1.1.tail)
          (ampFrame (ofKs q.1.1.1) q.1.1.2.1 q.1.1.2.2.1 q.2.1 q.1.2.1 :: q.2.1 :: q.2.2) :=
      mk_znf (u := fun q : ((KsRep × PTab × ℕ × UCtx) × ℕ × List Unit) × UFrame × UCtx =>
          q.1.1.1.tail) (by fun_prop)
        (cons' (polyT_ampFrame.comp
          (g := fun q : ((KsRep × PTab × ℕ × UCtx) × ℕ × List Unit) × UFrame × UCtx =>
            (q.1.1.1, q.1.1.2.1, q.1.1.2.2.1, q.2.1, q.1.2.1)) (by fun_prop)) (by fun_prop))
    refine (listCases (l := fun p : (KsRep × PTab × ℕ × UCtx) × ℕ × List Unit => p.1.2.2.2)
      (d := fun _ => UNode.cst 0)
      (f := fun p fr c => UNode.znf (ofKs p.1.1.tail)
        (ampFrame (ofKs p.1.1) p.1.2.1 p.1.2.2.1 fr p.2.1 :: fr :: c)) (by fun_prop) (const _)
      hf).congr fun p => ?_
    simp only [needU, Nat.zero_le, ↓reduceIte]
    rcases p with ⟨⟨u, t, s, _ | ⟨fr, c⟩⟩, k, pad⟩
    · rfl
    · simp only [uTree, UNode.child, ofKs, List.map_tail]
  · -- bfProd
    have hf : PolyT fun q : ((ℕ × UCtx) × ℕ × List Unit) × UFrame × UCtx =>
        UNode.classSum q.2.1 q.2.2 q.1.2.1
          (listOf q.2.1.K (q.2.1.shape.mview (fun _ => 0) 0 (fun _ => 0) q.1.1.1 q.1.2.1)) :=
      mk_classSum (f := fun q : ((ℕ × UCtx) × ℕ × List Unit) × UFrame × UCtx => q.2.1)
        (c := fun q => q.2.2) (A := fun q => q.1.2.1) (by fun_prop) (by fun_prop) (by fun_prop)
        (polyT_classView.comp (g := fun q : ((ℕ × UCtx) × ℕ × List Unit) × UFrame × UCtx =>
          (q.2.1, q.1.1.1, q.1.2.1)) (by fun_prop))
    refine (listCases (l := fun p : (ℕ × UCtx) × ℕ × List Unit => p.1.2)
      (d := fun _ => UNode.cst 0)
      (f := fun p fr c => UNode.classSum fr c p.2.1
        (listOf fr.K (fr.shape.mview (fun _ => 0) 0 (fun _ => 0) p.1.1 p.2.1)))
      (by fun_prop) (const _) hf).congr fun p => ?_
    simp only [needU, Nat.zero_le, ↓reduceIte]
    rcases p with ⟨⟨y, _ | ⟨fr, c⟩⟩, k, pad⟩ <;> rfl
  · -- classSum
    exact (mk_classProd (f := fun p : (UFrame × UCtx × ℕ × List ℕ) × ℕ × List Unit => p.1.1)
      (c := fun p => p.1.2.1) (A := fun p => p.1.2.2.1) (z := fun p => p.1.2.2.2)
      (y := fun p => p.2.1) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)).congr fun p => by
        simp only [needU, Nat.zero_le, ↓reduceIte]; rfl
  · -- classProd
    have hm : PolyT fun p : (UFrame × UCtx × ℕ × List ℕ × ℕ) × ℕ × List Unit =>
        (members p.1.1.g p.1.1.piF p.1.2.2.1).getD p.2.1 0 :=
      getD (polyT_members_class.comp
        (g := fun p : (UFrame × UCtx × ℕ × List ℕ × ℕ) × ℕ × List Unit => (p.1.1, p.1.2.2.1))
        (by fun_prop)) (by fun_prop) (const 0)
    exact (mk_lineSum (f := fun p : (UFrame × UCtx × ℕ × List ℕ × ℕ) × ℕ × List Unit => p.1.1)
      (c := fun p => p.1.2.1) (A := fun p => (members p.1.1.g p.1.1.piF p.1.2.2.1).getD p.2.1 0)
      (by fun_prop) (by fun_prop) hm
      (polyT_lineView.comp (g := fun p : (UFrame × UCtx × ℕ × List ℕ × ℕ) × ℕ × List Unit =>
        (p.1.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2,
          (members p.1.1.g p.1.1.piF p.1.2.2.1).getD p.2.1 0))
        (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk (by fun_prop)
          (prodMk (by fun_prop) hm)))))).congr fun p => by
        simp only [needU, Nat.zero_le, ↓reduceIte]; rfl
  · -- lineSum
    exact (mk_lineProd (f := fun p : (UFrame × UCtx × ℕ × List ℕ) × ℕ × List Unit => p.1.1)
      (c := fun p => p.1.2.1) (A := fun p => p.1.2.2.1) (z := fun p => p.1.2.2.2)
      (y := fun p => p.2.1) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)).congr fun p => by
        simp only [needU, Nat.zero_le, ↓reduceIte]; rfl
  · -- lineProd
    have hm : PolyT fun p : (UFrame × UCtx × ℕ × List ℕ × ℕ) × ℕ × List Unit =>
        (members p.1.1.bN p.1.1.mu p.1.2.2.1).getD p.2.1 0 :=
      getD (polyT_members_line.comp
        (g := fun p : (UFrame × UCtx × ℕ × List ℕ × ℕ) × ℕ × List Unit => (p.1.1, p.1.2.2.1))
        (by fun_prop)) (by fun_prop) (const 0)
    exact (polyT_vertexNode.comp (g := fun p : (UFrame × UCtx × ℕ × List ℕ × ℕ) × ℕ × List Unit =>
      (p.1.1, p.1.2.1, (members p.1.1.bN p.1.1.mu p.1.2.2.1).getD p.2.1 0,
        listOf p.1.1.bN (p.1.1.baseShape.mview p.1.1.mu p.1.2.2.1 (getL p.1.2.2.2.1) p.1.2.2.2.2
          ((members p.1.1.bN p.1.1.mu p.1.2.2.1).getD p.2.1 0))))
      (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk hm
        (polyT_baseView.comp (g := fun p : (UFrame × UCtx × ℕ × List ℕ × ℕ) × ℕ × List Unit =>
          (p.1.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2,
            (members p.1.1.bN p.1.1.mu p.1.2.2.1).getD p.2.1 0))
          (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk (by fun_prop)
            (prodMk (by fun_prop) hm))))))))).congr fun p => by
        simp only [needU, Nat.zero_le, ↓reduceIte]; rfl
  · -- rtSumS
    have h := ite' (c := fun p : (SData × ℕ × List ℕ) × ℕ × List Unit =>
        agreeS p.1.1 p.1.2.1 (getL p.1.2.2) p.2.1 = true)
      (decide_eq_true (polyT_agreeS.comp (g := fun p : (SData × ℕ × List ℕ) × ℕ × List Unit =>
        (p.1.1, p.1.2.1, p.1.2.2, p.2.1)) (by fun_prop)))
      (mk_ev (prodMk (f := fun p : (SData × ℕ × List ℕ) × ℕ × List Unit => p.1.2.1) (by fun_prop)
        (polyT_digitsS.comp
        (g := fun p : (SData × ℕ × List ℕ) × ℕ × List Unit => (p.1.1, p.1.2.1, p.2.1))
        (by fun_prop))))
      (mk_cst (const 0))
    exact h.congr fun p => by simp only [needU, Nat.zero_le, ↓reduceIte]; rfl

end RingCSP.Unif
