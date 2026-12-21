module

public import RingCSP.UnifSeg.SPAuxPolyT
public import RingCSP.Unif.UPNodePolyT

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif RingCSPSpecUniform Groundwork Groundwork.PolyT

namespace SPNodePolyT

open Groundwork.PolyT RingCSP.Alg.PolyTProto

/-- A node with the levels as `KsSRep`, and shape data, tables and frames kept as they are. -/
abbrev NiceRep : Type :=
  ℤ ⊕ UO ⊕ SData ⊕ (SData × ℕ) ⊕ (KsSRep × List Unit × SData) ⊕ (KsSRep × List Unit × SCtx) ⊕
    (KsSRep × List Unit × STab × SCtx) ⊕ (KsSRep × List Unit × STab × ℕ × SCtx) ⊕ (ℕ × SCtx) ⊕
    (SFrame × SCtx × ℕ × List ℕ) ⊕ (SFrame × SCtx × ℕ × List ℕ × ℕ) ⊕
    (SFrame × SCtx × ℕ × List ℕ) ⊕ (SFrame × SCtx × ℕ × List ℕ × ℕ) ⊕ (SData × ℕ × List ℕ)

/-- The levels of a `KsSRep`. -/
private def SPNodePolyT_ks (u : KsSRep) : List SLevel :=
  u.map fun q => (q.1.length, q.2.1.length, q.2.2.length)

private def SPNodePolyT_toNice : SNode → NiceRep
  | .cst v => .inl v
  | .ev q => .inr (.inl q)
  | .bfAll sd => .inr (.inr (.inl sd))
  | .bfAsg sd φ => .inr (.inr (.inr (.inl (sd, φ))))
  | .root ks pad sd => .inr (.inr (.inr (.inr (.inl (ksSRep ks, pad, sd)))))
  | .znf ks pad ctx => .inr (.inr (.inr (.inr (.inr (.inl (ksSRep ks, pad, ctx))))))
  | .ampSum ks pad st ctx =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inl (ksSRep ks, pad, st, ctx)))))))
  | .sigma ks pad st s ctx =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (ksSRep ks, pad, st, s, ctx))))))))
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

private def SPNodePolyT_ofNice : NiceRep → SNode :=
  Sum.elim (fun v => .cst v) <| Sum.elim (fun q => .ev q) <| Sum.elim (fun q => .bfAll q) <|
  Sum.elim (fun q => .bfAsg q.1 q.2) <|
  Sum.elim (fun q => .root (SPNodePolyT_ks q.1) q.2.1 q.2.2) <|
  Sum.elim (fun q => .znf (SPNodePolyT_ks q.1) q.2.1 q.2.2) <|
  Sum.elim (fun q => .ampSum (SPNodePolyT_ks q.1) q.2.1 q.2.2.1 q.2.2.2) <|
  Sum.elim (fun q => .sigma (SPNodePolyT_ks q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) <|
  Sum.elim (fun q => .bfProd q.1 q.2) <|
  Sum.elim (fun q => .classSum q.1 q.2.1 q.2.2.1 q.2.2.2) <|
  Sum.elim (fun q => .classProd q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) <|
  Sum.elim (fun q => .lineSum q.1 q.2.1 q.2.2.1 q.2.2.2) <|
  Sum.elim (fun q => .lineProd q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) <|
  fun q => .rtSumS q.1 q.2.1 q.2.2

private theorem SPNodePolyT_ks_rep (ks : List SLevel) : SPNodePolyT_ks (ksSRep ks) = ks := by
  simp [SPNodePolyT_ks, ksSRep, unaryU, Function.comp_def]

private theorem SPNodePolyT_ofNice_toNice (n : SNode) :
    SPNodePolyT_ofNice (SPNodePolyT_toNice n) = n := by
  cases n <;> simp [SPNodePolyT_ofNice, SPNodePolyT_toNice, SPNodePolyT_ks_rep]

private theorem SPNodePolyT_toV_ctx (ctx : SCtx) :
    Enc.toV ctx = Enc.toV (ctx.map SFrame.rep) := by
  induction ctx with
  | nil => rfl
  | cons fr ctx ih =>
    show TM.V.cons (Enc.toV fr.rep) (Enc.toV ctx) =
      TM.V.cons (Enc.toV fr.rep) (Enc.toV (ctx.map SFrame.rep))
    rw [ih]

private theorem SPNodePolyT_toV_inl {α β : Type} [Enc α] [Enc β] (x : α) :
    Enc.toV (Sum.inl x : α ⊕ β) = TM.V.cons (.bit false) (Enc.toV x) := rfl

private theorem SPNodePolyT_toV_inr {α β : Type} [Enc α] [Enc β] (x : β) :
    Enc.toV (Sum.inr x : α ⊕ β) = TM.V.cons (.bit true) (Enc.toV x) := rfl

private theorem SPNodePolyT_toV_pair {α β : Type} [Enc α] [Enc β] (a : α) (b : β) :
    Enc.toV (a, b) = TM.V.cons (Enc.toV a) (Enc.toV b) := rfl

private theorem SPNodePolyT_toV_frame (fr : SFrame) : Enc.toV fr = Enc.toV fr.rep := rfl
private theorem SPNodePolyT_toV_sd (sd : SData) : Enc.toV sd = Enc.toV sd.rep := rfl
private theorem SPNodePolyT_toV_tab (t : STab) : Enc.toV t = Enc.toV t.rep := rfl

set_option synthInstance.maxSize 4000 in
private theorem SPNodePolyT_toV_node (n : SNode) :
    Enc.toV n = Enc.toV (SPNodePolyT_toNice n) := by
  cases n <;> simp only [SPNodePolyT_toNice] <;>
    (show Enc.toV (SNode.rep _) = _; simp only [SNode.rep]
     simp only [SPNodePolyT_toV_inl, SPNodePolyT_toV_inr, SPNodePolyT_toV_pair,
      SPNodePolyT_toV_ctx, SPNodePolyT_toV_frame, SPNodePolyT_toV_sd, SPNodePolyT_toV_tab])

set_option synthInstance.maxSize 4000 in
private theorem SPNodePolyT_node_ctx {γ β : Type} [Enc γ] [Enc β] (F : SNode → γ → β)
    (h : PolyT fun p : NiceRep × γ => F (SPNodePolyT_ofNice p.1) p.2) :
    PolyT fun p : SNode × γ => F p.1 p.2 :=
  PolyT.of_wd h (fun p => (SPNodePolyT_toNice p.1, p.2))
    (fun p => by
      show TM.code (TM.V.cons _ _) = TM.code (TM.V.cons _ _)
      rw [SPNodePolyT_toV_node])
    (fun p => by simp only [SPNodePolyT_ofNice_toNice])

private theorem SPNodePolyT_sum_ctx {A B γ δ : Type} [Enc A] [Enc B] [Enc γ] [Enc δ]
    (F : A ⊕ B → γ → δ)
    (ha : PolyT fun p : A × γ => F (.inl p.1) p.2) (hb : PolyT fun p : B × γ => F (.inr p.1) p.2) :
    PolyT fun p : (A ⊕ B) × γ => F p.1 p.2 := by
  have h := sumElim (s := fun p : (A ⊕ B) × γ => p.1) (f := fun p a => F (.inl a) p.2)
    (g := fun p b => F (.inr b) p.2) (by fun_prop)
    (ha.comp (g := fun q : ((A ⊕ B) × γ) × A => (q.2, q.1.2)) (by fun_prop))
    (hb.comp (g := fun q : ((A ⊕ B) × γ) × B => (q.2, q.1.2)) (by fun_prop))
  exact h.congr fun p => by rcases p with ⟨a | b, c⟩ <;> rfl

set_option synthInstance.maxSize 4000 in
/-- Case split of a node function with a context. -/
private theorem SPNodePolyT_node_cases {γ β : Type} [Enc γ] [Enc β] (F : SNode → γ → β)
    (h1 : PolyT fun p : ℤ × γ => F (.cst p.1) p.2)
    (h2 : PolyT fun p : UO × γ => F (.ev p.1) p.2)
    (h3 : PolyT fun p : SData × γ => F (.bfAll p.1) p.2)
    (h4 : PolyT fun p : (SData × ℕ) × γ => F (.bfAsg p.1.1 p.1.2) p.2)
    (h5 : PolyT fun p : (KsSRep × List Unit × SData) × γ =>
      F (.root (SPNodePolyT_ks p.1.1) p.1.2.1 p.1.2.2) p.2)
    (h6 : PolyT fun p : (KsSRep × List Unit × SCtx) × γ =>
      F (.znf (SPNodePolyT_ks p.1.1) p.1.2.1 p.1.2.2) p.2)
    (h7 : PolyT fun p : (KsSRep × List Unit × STab × SCtx) × γ =>
      F (.ampSum (SPNodePolyT_ks p.1.1) p.1.2.1 p.1.2.2.1 p.1.2.2.2) p.2)
    (h8 : PolyT fun p : (KsSRep × List Unit × STab × ℕ × SCtx) × γ =>
      F (.sigma (SPNodePolyT_ks p.1.1) p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2) p.2)
    (h9 : PolyT fun p : (ℕ × SCtx) × γ => F (.bfProd p.1.1 p.1.2) p.2)
    (h10 : PolyT fun p : (SFrame × SCtx × ℕ × List ℕ) × γ =>
      F (.classSum p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) p.2)
    (h11 : PolyT fun p : (SFrame × SCtx × ℕ × List ℕ × ℕ) × γ =>
      F (.classProd p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2) p.2)
    (h12 : PolyT fun p : (SFrame × SCtx × ℕ × List ℕ) × γ =>
      F (.lineSum p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) p.2)
    (h13 : PolyT fun p : (SFrame × SCtx × ℕ × List ℕ × ℕ) × γ =>
      F (.lineProd p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2) p.2)
    (h14 : PolyT fun p : (SData × ℕ × List ℕ) × γ => F (.rtSumS p.1.1 p.1.2.1 p.1.2.2) p.2) :
    PolyT fun p : SNode × γ => F p.1 p.2 := by
  refine SPNodePolyT_node_ctx F ?_
  refine SPNodePolyT_sum_ctx (fun r c => F (SPNodePolyT_ofNice r) c) h1 ?_
  refine SPNodePolyT_sum_ctx (fun r c => F (SPNodePolyT_ofNice (.inr r)) c) h2 ?_
  refine SPNodePolyT_sum_ctx (fun r c => F (SPNodePolyT_ofNice (.inr (.inr r))) c) h3 ?_
  refine SPNodePolyT_sum_ctx (fun r c => F (SPNodePolyT_ofNice (.inr (.inr (.inr r)))) c) h4 ?_
  refine SPNodePolyT_sum_ctx
    (fun r c => F (SPNodePolyT_ofNice (.inr (.inr (.inr (.inr r))))) c) h5 ?_
  refine SPNodePolyT_sum_ctx
    (fun r c => F (SPNodePolyT_ofNice (.inr (.inr (.inr (.inr (.inr r)))))) c) h6 ?_
  refine SPNodePolyT_sum_ctx
    (fun r c => F (SPNodePolyT_ofNice (.inr (.inr (.inr (.inr (.inr (.inr r))))))) c) h7 ?_
  refine SPNodePolyT_sum_ctx
    (fun r c => F (SPNodePolyT_ofNice (.inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))) c)
    h8 ?_
  refine SPNodePolyT_sum_ctx
    (fun r c => F (SPNodePolyT_ofNice
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))))) c) h9 ?_
  refine SPNodePolyT_sum_ctx
    (fun r c => F (SPNodePolyT_ofNice
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))))) c) h10 ?_
  refine SPNodePolyT_sum_ctx
    (fun r c => F (SPNodePolyT_ofNice
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))))))) c) h11 ?_
  refine SPNodePolyT_sum_ctx
    (fun r c => F (SPNodePolyT_ofNice
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))))))) c) h12 ?_
  exact SPNodePolyT_sum_ctx
    (fun r c => F (SPNodePolyT_ofNice
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))))))))) c)
    h13 h14

set_option synthInstance.maxSize 4000 in
/-- Case split of a node function without context. -/
private theorem SPNodePolyT_node_fun {β : Type} [Enc β] (F : SNode → β)
    (h1 : PolyT fun p : ℤ => F (.cst p))
    (h2 : PolyT fun p : UO => F (.ev p))
    (h3 : PolyT fun p : SData => F (.bfAll p))
    (h4 : PolyT fun p : SData × ℕ => F (.bfAsg p.1 p.2))
    (h5 : PolyT fun p : KsSRep × List Unit × SData => F (.root (SPNodePolyT_ks p.1) p.2.1 p.2.2))
    (h6 : PolyT fun p : KsSRep × List Unit × SCtx => F (.znf (SPNodePolyT_ks p.1) p.2.1 p.2.2))
    (h7 : PolyT fun p : KsSRep × List Unit × STab × SCtx =>
      F (.ampSum (SPNodePolyT_ks p.1) p.2.1 p.2.2.1 p.2.2.2))
    (h8 : PolyT fun p : KsSRep × List Unit × STab × ℕ × SCtx =>
      F (.sigma (SPNodePolyT_ks p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (h9 : PolyT fun p : ℕ × SCtx => F (.bfProd p.1 p.2))
    (h10 : PolyT fun p : SFrame × SCtx × ℕ × List ℕ => F (.classSum p.1 p.2.1 p.2.2.1 p.2.2.2))
    (h11 : PolyT fun p : SFrame × SCtx × ℕ × List ℕ × ℕ =>
      F (.classProd p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (h12 : PolyT fun p : SFrame × SCtx × ℕ × List ℕ => F (.lineSum p.1 p.2.1 p.2.2.1 p.2.2.2))
    (h13 : PolyT fun p : SFrame × SCtx × ℕ × List ℕ × ℕ =>
      F (.lineProd p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (h14 : PolyT fun p : SData × ℕ × List ℕ => F (.rtSumS p.1 p.2.1 p.2.2)) :
    PolyT F := by
  have h := SPNodePolyT_node_cases (γ := Unit) (fun n _ => F n)
    (h1.comp (g := fun p : ℤ × Unit => p.1) (by fun_prop))
    (h2.comp (g := fun p : UO × Unit => p.1) (by fun_prop))
    (h3.comp (g := fun p : SData × Unit => p.1) (by fun_prop))
    (h4.comp (g := fun p : (SData × ℕ) × Unit => p.1) (by fun_prop))
    (h5.comp (g := fun p : (KsSRep × List Unit × SData) × Unit => p.1) (by fun_prop))
    (h6.comp (g := fun p : (KsSRep × List Unit × SCtx) × Unit => p.1) (by fun_prop))
    (h7.comp (g := fun p : (KsSRep × List Unit × STab × SCtx) × Unit => p.1) (by fun_prop))
    (h8.comp (g := fun p : (KsSRep × List Unit × STab × ℕ × SCtx) × Unit => p.1) (by fun_prop))
    (h9.comp (g := fun p : (ℕ × SCtx) × Unit => p.1) (by fun_prop))
    (h10.comp (g := fun p : (SFrame × SCtx × ℕ × List ℕ) × Unit => p.1) (by fun_prop))
    (h11.comp (g := fun p : (SFrame × SCtx × ℕ × List ℕ × ℕ) × Unit => p.1) (by fun_prop))
    (h12.comp (g := fun p : (SFrame × SCtx × ℕ × List ℕ) × Unit => p.1) (by fun_prop))
    (h13.comp (g := fun p : (SFrame × SCtx × ℕ × List ℕ × ℕ) × Unit => p.1) (by fun_prop))
    (h14.comp (g := fun p : (SData × ℕ × List ℕ) × Unit => p.1) (by fun_prop))
  exact h.comp (g := fun n : SNode => (n, ())) (by fun_prop)

section helpers

variable {α : Type} [Enc α]

private theorem SPNodePolyT_rootOK_eq (u : KsSRep) :
    rootOKS (SPNodePolyT_ks u) =
      (match u with | [] => false | q :: _ => decide (1 ≤ q.1.length)) := by
  rcases u with _ | ⟨q, u⟩ <;> rfl

private theorem SPNodePolyT_rootOK {u : α → KsSRep} (hu : PolyT u) :
    PolyT fun x => rootOKS (SPNodePolyT_ks (u x)) :=
  (listCases (l := u) (d := fun _ => false) (f := fun _ q _ => decide (1 ≤ q.1.length)) hu
    (const false) (decide_le (const 1) (by fun_prop))).congr fun x => by
    rw [SPNodePolyT_rootOK_eq]; rcases u x with _ | ⟨q, l⟩ <;> rfl

private theorem SPNodePolyT_sigOK_eq (u : KsSRep) (ctx : SCtx) :
    sigOKS (SPNodePolyT_ks u) ctx = (rootOKS (SPNodePolyT_ks u) && decide (0 < ctx.length)) := by
  rcases u with _ | ⟨q, u⟩ <;> rcases ctx with _ | ⟨fr, ctx⟩ <;>
    simp [sigOKS, rootOKS, SPNodePolyT_ks]

/-- The head level's `K`, in unary. -/
private theorem SPNodePolyT_hK {u : α → KsSRep} (hu : PolyT u) :
    Unary fun x => hK (SPNodePolyT_ks (u x)) :=
  (Unary.of_length (w := fun x => ((u x).headD ([], [], [])).1) (by fun_prop)).congr fun x => by
    dsimp only; rcases u x with _ | ⟨v, l⟩ <;> rfl

/-- The head level's `g`, in unary. -/
private theorem SPNodePolyT_hG {u : α → KsSRep} (hu : PolyT u) :
    Unary fun x => hG (SPNodePolyT_ks (u x)) :=
  (Unary.of_length (w := fun x => ((u x).headD ([], [], [])).2.1) (by fun_prop)).congr fun x => by
    dsimp only; rcases u x with _ | ⟨v, l⟩ <;> rfl

private theorem SPNodePolyT_sdRep : PolyT fun sd : SData => sd.rep :=
  PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)

private theorem SPNodePolyT_frRep : PolyT fun fr : SFrame => fr.rep :=
  PolyT.of_wd (f := fun r : SFrameRep => r) (by fun_prop) SFrame.rep (fun _ => rfl) (fun _ => rfl)

private theorem SPNodePolyT_rects {g : α → ℕ} (hg : Unary g) : PolyT fun x => rects (g x) := by
  unfold rects
  have hp : PolyT fun q : α × (ℕ × ℕ) => pairs (g q.1) := pairs_polyT (hg.comp (by fun_prop))
  exact flatMap (f := fun x p => (pairs (g x)).map fun p' => (p, p'))
    (map (f := fun (q : α × (ℕ × ℕ)) p' => (q.2, p')) (by fun_prop) hp) (pairs_polyT hg)

private theorem SPNodePolyT_nRect {g : α → ℕ} (hg : Unary g) : Unary fun x => nRect (g x) :=
  Unary.of_length (SPNodePolyT_rects hg)

private theorem SPNodePolyT_edgesOver {N : α → ℕ} {μ : α → ℕ → ℕ} {A B : α → ℕ} (hN : Unary N)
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

private theorem SPNodePolyT_cdProd {N : α → ℕ} {d : α → ℕ → ℕ → ℕ} {μ : α → ℕ → ℕ} {A B : α → ℕ}
    (hN : Unary N) (hd : PolyT fun p : α × ℕ × ℕ => d p.1 p.2.1 p.2.2)
    (hμ : PolyT fun p : α × ℕ => μ p.1 p.2) (hA : PolyT A) (hB : PolyT B) :
    PolyT fun x => (shapeCG (N x) (d x)).cdProd (μ x) (A x) (B x) :=
  (prodN (map (f := fun x (e : ℕ × ℕ) => d x e.1 e.2) hd
    (SPNodePolyT_edgesOver hN hμ hA hB))).congr fun _ => rfl

private theorem SPNodePolyT_members {N : α → ℕ} {μ : α → ℕ → ℕ} {A : α → ℕ} (hN : Unary N)
    (hμ : PolyT fun p : α × ℕ => μ p.1 p.2) (hA : PolyT A) :
    PolyT fun x => members (N x) (μ x) (A x) :=
  filter (f := fun x a => decide (μ x a = A x)) (decide_eq hμ (hA.comp (by fun_prop))) (range hN)

end helpers

private def SPNodePolyT_bNr : SFrameRep → List Unit :=
  Sum.elim (fun q => List.replicate q.1.2.2.2.length ())
    (fun q => List.replicate (q.2.2.2.2.length * q.2.2.2.2.length + 2 * nRect q.2.2.2.2.length) ())

private theorem SPNodePolyT_unary_bN : Unary SFrame.bN := by
  have h : PolyT fun fr : SFrame => SPNodePolyT_bNr fr.rep := by
    unfold SPNodePolyT_bNr
    refine sumElim (s := fun fr : SFrame => fr.rep) SPNodePolyT_frRep ?_ ?_
    · exact Unary.of_length (w := fun q : SFrame × (SDataRep × List Unit × List ℕ) => q.2.1.2.2.2)
        (by fun_prop)
    · have hg : Unary fun q : SFrame × (List (List ℕ) × ℕ × STabRep × List Unit × List ℕ) =>
          q.2.2.2.2.2.length := Unary.of_length (by fun_prop)
      exact (hg.mul hg).add ((Unary.const 2).mul (SPNodePolyT_nRect hg))
  refine h.congr fun fr => ?_
  rcases fr with ⟨sd, K, pi⟩ | ⟨T, s, tab, K, pi⟩ <;> rfl

end SPNodePolyT

open SPNodePolyT Groundwork.PolyT RingCSP.Alg.PolyTProto

variable (c1 cp : ℕ)

/-- **P05.** -/
theorem polyT_kindS : PolyT fun n : SNode => ((uTreeS c1 cp).kind n).idx := by
  refine SPNodePolyT_node_fun (fun n => ((uTreeS c1 cp).kind n).idx) (const 2) (const 3) (const 0)
    (const 1) ?_ ?_ ?_ ?_ ?_ (const 0) (const 1) (const 0) (const 1) (const 0)
  · refine (ite' (decide_eq_true (SPNodePolyT_rootOK (u := fun p : KsSRep × List Unit × SData => p.1)
      (by fun_prop))) (const 4) (const 2)).congr fun p => ?_
    simp only [uTreeS, SNode.kind]
    split <;> rfl
  · refine (listCases (l := fun p : KsSRep × List Unit × SCtx => p.2.2) (d := fun _ => 2)
      (f := fun _ _ _ => 0) (by fun_prop) (const 2) (const 0)).congr fun p => ?_
    rcases p with ⟨u, pad, _ | ⟨fr, c⟩⟩ <;> rfl
  · refine (listCases (l := fun p : KsSRep × List Unit × STab × SCtx => p.2.2.2) (d := fun _ => 2)
      (f := fun _ _ _ => 0) (by fun_prop) (const 2) (const 0)).congr fun p => ?_
    rcases p with ⟨u, pad, t, _ | ⟨fr, c⟩⟩ <;> rfl
  · refine (ite' (decide_eq_true (and' (SPNodePolyT_rootOK
      (u := fun p : KsSRep × List Unit × STab × ℕ × SCtx => p.1) (by fun_prop))
      (decide_lt (f := fun _ => 0) (g := fun p : KsSRep × List Unit × STab × ℕ × SCtx =>
        p.2.2.2.2.length) (const 0) (by fun_prop)))) (const 4) (const 2)).congr fun p => ?_
    simp only [uTreeS, SNode.kind, SPNodePolyT_sigOK_eq]
    split <;> rfl
  · refine (listCases (l := fun p : ℕ × SCtx => p.2) (d := fun _ => 2) (f := fun _ _ _ => 1)
      (by fun_prop) (const 2) (const 1)).congr fun p => ?_
    rcases p with ⟨y, _ | ⟨fr, c⟩⟩ <;> rfl

theorem polyT_arityS : PolyT (uTreeS c1 cp).arity := by
  refine SPNodePolyT_node_fun (uTreeS c1 cp).arity (const 0) (const 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · exact (prodN (fst (snd (snd SPNodePolyT_sdRep)))).congr fun _ => rfl
  · exact (length (snd (snd (snd (SPNodePolyT_sdRep.comp (g := fun p : SData × ℕ => p.1)
      (by fun_prop)))))).congr fun _ => rfl
  · have hKu := SPNodePolyT_hK (u := fun p : KsSRep × List Unit × SData => p.1) (by fun_prop)
    have h6 : Unary fun p : KsSRep × List Unit × SData => hK (SPNodePolyT_ks p.1) ^ 6 :=
      (((((hKu.mul hKu).mul hKu).mul hKu).mul hKu).mul hKu).congr fun x => by
        dsimp only; ring_nf
    exact (pow_unary hKu.poly h6).congr fun _ => rfl
  · have hcd : PolyT fun q : (KsSRep × List Unit × SCtx) × SFrame × SCtx =>
        (shapeCG q.2.1.K q.2.1.d).cdProd (fun _ => 0) 0 0 :=
      SPNodePolyT_cdProd (N := fun q : (KsSRep × List Unit × SCtx) × SFrame × SCtx => q.2.1.K)
        (d := fun q => q.2.1.d) (μ := fun _ _ => 0) (A := fun _ => 0) (B := fun _ => 0)
        (unary_frameS_K.comp (by fun_prop))
        (polyT_frameS_d.comp (g := fun r : ((KsSRep × List Unit × SCtx) × SFrame × SCtx) × ℕ × ℕ =>
          (r.1.2.1, r.2)) (by fun_prop)) (const 0) (const 0) (const 0)
    have hf : PolyT fun q : (KsSRep × List Unit × SCtx) × SFrame × SCtx =>
        if ampOKS (SPNodePolyT_ks q.1.1) q.2.1 = true then 1
        else (shapeCG q.2.1.K q.2.1.d).cdProd (fun _ => 0) 0 0 :=
      ite' (decide_eq_true ((polyT_ampOKS.comp
        (g := fun q : (KsSRep × List Unit × SCtx) × SFrame × SCtx => (q.1.1, q.2.1))
          (by fun_prop)).congr fun _ => rfl)) (const 1) hcd
    refine (listCases (l := fun p : KsSRep × List Unit × SCtx => p.2.2) (d := fun _ => 0)
      (f := fun p fr _ => if ampOKS (SPNodePolyT_ks p.1) fr = true then 1
        else (shapeCG fr.K fr.d).cdProd (fun _ => 0) 0 0) (by fun_prop) (const 0) hf).congr
      fun p => ?_
    rcases p with ⟨u, pad, _ | ⟨fr, c⟩⟩ <;> rfl
  · have hg := SPNodePolyT_hG
      (u := fun q : (KsSRep × List Unit × STab × SCtx) × SFrame × SCtx => q.1.1) (by fun_prop)
    have hN : PolyT fun q : (KsSRep × List Unit × STab × SCtx) × SFrame × SCtx => q.1.2.2.1.NC :=
      polyT_NC.comp (by fun_prop)
    refine (listCases (l := fun p : KsSRep × List Unit × STab × SCtx => p.2.2.2) (d := fun _ => 0)
      (f := fun p _ _ => p.2.2.1.NC ^ nRect (hG (SPNodePolyT_ks p.1))) (by fun_prop)
      (const 0) (pow_unary hN (SPNodePolyT_nRect hg))).congr fun p => ?_
    rcases p with ⟨u, pad, t, _ | ⟨fr, c⟩⟩ <;> rfl
  · exact (pow_unary (SPNodePolyT_hK (u := fun p : KsSRep × List Unit × STab × ℕ × SCtx => p.1)
      (by fun_prop)).poly (SPNodePolyT_hG (u := fun p : KsSRep × List Unit × STab × ℕ × SCtx => p.1)
      (by fun_prop))).congr fun _ => rfl
  · refine (listCases (l := fun p : ℕ × SCtx => p.2) (d := fun _ => 0)
      (f := fun _ fr _ => fr.K) (by fun_prop) (const 0)
      (unary_frameS_K.poly.comp (by fun_prop))).congr fun p => ?_
    rcases p with ⟨y, _ | ⟨fr, c⟩⟩ <;> rfl
  · exact (polyT_frameS_d.comp (g := fun p : SFrame × SCtx × ℕ × List ℕ => (p.1, p.2.2.1, p.2.2.1))
      (by fun_prop)).congr fun _ => rfl
  · exact (length (SPNodePolyT_members (N := fun p : SFrame × SCtx × ℕ × List ℕ × ℕ => p.1.g)
      (μ := fun p => p.1.piF) (A := fun p => p.2.2.1) (unary_frameS_g.comp (by fun_prop))
      (polyT_frameS_piF.comp (g := fun q : (SFrame × SCtx × ℕ × List ℕ × ℕ) × ℕ => (q.1.1, q.2))
        (by fun_prop)) (by fun_prop))).congr fun _ => rfl
  · exact (polyT_frameS_lineD.comp
      (g := fun p : SFrame × SCtx × ℕ × List ℕ => (p.1, p.2.2.1, p.2.2.1))
      (by fun_prop)).congr fun _ => rfl
  · exact (length (SPNodePolyT_members (N := fun p : SFrame × SCtx × ℕ × List ℕ × ℕ => p.1.bN)
      (μ := fun p => p.1.mu) (A := fun p => p.2.2.1) (SPNodePolyT_unary_bN.comp (by fun_prop))
      (polyT_frameS_mu.comp (g := fun q : (SFrame × SCtx × ℕ × List ℕ × ℕ) × ℕ => (q.1.1, q.2))
        (by fun_prop)) (by fun_prop))).congr fun _ => rfl
  · exact (polyT_cProd.comp (g := fun p : SData × ℕ × List ℕ => (p.1, p.2.1))
      (by fun_prop)).congr fun _ => rfl

theorem polyT_cvalS : PolyT (uTreeS c1 cp).cval :=
  SPNodePolyT_node_fun (uTreeS c1 cp).cval id' (const 0) (const 0) (const 0) (const 0) (const 0)
    (const 0) (const 0) (const 0) (const 0) (const 0) (const 0) (const 0) (const 0)

theorem polyT_evS : PolyT fun n : SNode => (uTreeS c1 cp).ev n :=
  SPNodePolyT_node_fun (fun n : SNode => (uTreeS c1 cp).ev n) (const (0, [])) id'
    (const (0, [])) (const (0, [])) (const (0, [])) (const (0, [])) (const (0, []))
    (const (0, [])) (const (0, [])) (const (0, [])) (const (0, [])) (const (0, []))
    (const (0, [])) (const (0, []))

theorem polyT_scoreS : PolyT fun p : SNode × ℕ => (uTreeS c1 cp).score p.1 p.2 := by
  refine SPNodePolyT_node_cases (fun n k => (uTreeS c1 cp).score n k) (const 0) (const 0)
    (const 0) (const 0) ?_ (const 0) (const 0) ?_ (const 0) (const 0) (const 0) (const 0)
    (const 0) (const 0)
  · refine (polyT_frameS_score.comp (polyT_genFrameS.comp
      (g := fun p : (KsSRep × List Unit × SData) × ℕ =>
        (p.1.2.2, (p.1.1.headD ([], [], [])).1, p.2)) (by fun_prop))).congr fun p => ?_
    rcases p with ⟨⟨_ | ⟨v, l⟩, pad, sd⟩, k⟩ <;> rfl
  · have hf : PolyT fun q : ((KsSRep × List Unit × STab × ℕ × SCtx) × ℕ) × SFrame × SCtx =>
        (ampFrameS (SPNodePolyT_ks q.1.1.1) q.1.1.2.2.1 q.1.1.2.2.2.1 q.2.1 q.1.2).score :=
      polyT_frameS_score.comp ((polyT_ampFrameS.comp
        (g := fun q : ((KsSRep × List Unit × STab × ℕ × SCtx) × ℕ) × SFrame × SCtx =>
          (q.1.1.1, q.1.1.2.2.1, q.1.1.2.2.2.1, q.2.1, q.1.2)) (by fun_prop)).congr fun _ => rfl)
    refine (listCases (l := fun p : (KsSRep × List Unit × STab × ℕ × SCtx) × ℕ => p.1.2.2.2.2)
      (d := fun _ => 0)
      (f := fun p fr _ => (ampFrameS (SPNodePolyT_ks p.1.1) p.1.2.2.1 p.1.2.2.2.1 fr p.2).score)
      (by fun_prop) (const 0) hf).congr fun p => ?_
    rcases p with ⟨⟨u, pad, t, s, _ | ⟨fr, c⟩⟩, k⟩ <;> rfl

end RingCSP.UnifSeg
