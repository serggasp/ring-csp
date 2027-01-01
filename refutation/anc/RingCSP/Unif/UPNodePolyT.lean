module

public import RingCSP.Unif.UPAuxPolyT

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Alg Groundwork

namespace UPNodePolyT

open Groundwork.PolyT RingCSP.Alg.PolyTProto

/-- A node with the levels as `KsRep`, and shape data, tables and frames kept as they are (same
words as `UNode.rep`). -/
abbrev NiceRep : Type :=
  ℤ ⊕ UO ⊕ SData ⊕ (SData × ℕ) ⊕ (KsRep × SData) ⊕ (KsRep × UCtx) ⊕ (KsRep × PTab × UCtx) ⊕
    (KsRep × PTab × ℕ × UCtx) ⊕ (ℕ × UCtx) ⊕ (UFrame × UCtx × ℕ × List ℕ) ⊕
    (UFrame × UCtx × ℕ × List ℕ × ℕ) ⊕ (UFrame × UCtx × ℕ × List ℕ) ⊕
    (UFrame × UCtx × ℕ × List ℕ × ℕ) ⊕ (SData × ℕ × List ℕ)

/-- The levels of a `KsRep`. -/
private def UPNodePolyT_ks (u : KsRep) : List (ℕ × ℕ) := u.map fun q => (q.1.length, q.2.length)

private def UPNodePolyT_toNice : UNode → NiceRep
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

private def UPNodePolyT_ofNice : NiceRep → UNode :=
  Sum.elim (fun v => .cst v) <| Sum.elim (fun q => .ev q) <| Sum.elim (fun q => .bfAll q) <|
  Sum.elim (fun q => .bfAsg q.1 q.2) <|
  Sum.elim (fun q => .root (UPNodePolyT_ks q.1) q.2) <|
  Sum.elim (fun q => .znf (UPNodePolyT_ks q.1) q.2) <|
  Sum.elim (fun q => .ampSum (UPNodePolyT_ks q.1) q.2.1 q.2.2) <|
  Sum.elim (fun q => .sigma (UPNodePolyT_ks q.1) q.2.1 q.2.2.1 q.2.2.2) <|
  Sum.elim (fun q => .bfProd q.1 q.2) <|
  Sum.elim (fun q => .classSum q.1 q.2.1 q.2.2.1 q.2.2.2) <|
  Sum.elim (fun q => .classProd q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) <|
  Sum.elim (fun q => .lineSum q.1 q.2.1 q.2.2.1 q.2.2.2) <|
  Sum.elim (fun q => .lineProd q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) <|
  fun q => .rtSumS q.1 q.2.1 q.2.2

private theorem UPNodePolyT_ks_rep (ks : List (ℕ × ℕ)) : UPNodePolyT_ks (ksRep ks) = ks := by
  simp [UPNodePolyT_ks, ksRep, unaryU, Function.comp_def]

private theorem UPNodePolyT_ofNice_toNice (n : UNode) :
    UPNodePolyT_ofNice (UPNodePolyT_toNice n) = n := by
  cases n <;> simp [UPNodePolyT_ofNice, UPNodePolyT_toNice, UPNodePolyT_ks_rep]

private theorem UPNodePolyT_toV_ctx (ctx : UCtx) :
    Enc.toV ctx = Enc.toV (ctx.map UFrame.rep) := by
  induction ctx with
  | nil => rfl
  | cons fr ctx ih =>
    show TM.V.cons (Enc.toV fr.rep) (Enc.toV ctx) =
      TM.V.cons (Enc.toV fr.rep) (Enc.toV (ctx.map UFrame.rep))
    rw [ih]

private theorem UPNodePolyT_toV_inl {α β : Type} [Enc α] [Enc β] (x : α) :
    Enc.toV (Sum.inl x : α ⊕ β) = TM.V.cons (.bit false) (Enc.toV x) := rfl

private theorem UPNodePolyT_toV_inr {α β : Type} [Enc α] [Enc β] (x : β) :
    Enc.toV (Sum.inr x : α ⊕ β) = TM.V.cons (.bit true) (Enc.toV x) := rfl

private theorem UPNodePolyT_toV_pair {α β : Type} [Enc α] [Enc β] (a : α) (b : β) :
    Enc.toV (a, b) = TM.V.cons (Enc.toV a) (Enc.toV b) := rfl

private theorem UPNodePolyT_toV_frame (fr : UFrame) : Enc.toV fr = Enc.toV fr.rep := rfl
private theorem UPNodePolyT_toV_sd (sd : SData) : Enc.toV sd = Enc.toV sd.rep := rfl
private theorem UPNodePolyT_toV_tab (t : PTab) : Enc.toV t = Enc.toV t.rep := rfl

set_option synthInstance.maxSize 4000 in
private theorem UPNodePolyT_toV_node (n : UNode) :
    Enc.toV n = Enc.toV (UPNodePolyT_toNice n) := by
  cases n <;> simp only [UPNodePolyT_toNice] <;>
    (show Enc.toV (UNode.rep _) = _; simp only [UNode.rep]
     simp only [UPNodePolyT_toV_inl, UPNodePolyT_toV_inr, UPNodePolyT_toV_pair,
      UPNodePolyT_toV_ctx, UPNodePolyT_toV_frame, UPNodePolyT_toV_sd, UPNodePolyT_toV_tab])

set_option synthInstance.maxSize 4000 in
private theorem UPNodePolyT_wd_node (n : UNode) : wd n = wd (UPNodePolyT_toNice n) := by
  unfold wd; rw [UPNodePolyT_toV_node]

set_option synthInstance.maxSize 4000 in
private theorem UPNodePolyT_node_ctx {γ β : Type} [Enc γ] [Enc β] (F : UNode → γ → β)
    (h : PolyT fun p : NiceRep × γ => F (UPNodePolyT_ofNice p.1) p.2) :
    PolyT fun p : UNode × γ => F p.1 p.2 :=
  PolyT.of_wd h (fun p => (UPNodePolyT_toNice p.1, p.2))
    (fun p => by
      show TM.code (TM.V.cons _ _) = TM.code (TM.V.cons _ _)
      rw [UPNodePolyT_toV_node])
    (fun p => by simp only [UPNodePolyT_ofNice_toNice])

private theorem UPNodePolyT_sum_ctx {A B γ δ : Type} [Enc A] [Enc B] [Enc γ] [Enc δ]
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
private theorem UPNodePolyT_node_cases {γ β : Type} [Enc γ] [Enc β] (F : UNode → γ → β)
    (h1 : PolyT fun p : ℤ × γ => F (.cst p.1) p.2)
    (h2 : PolyT fun p : UO × γ => F (.ev p.1) p.2)
    (h3 : PolyT fun p : SData × γ => F (.bfAll p.1) p.2)
    (h4 : PolyT fun p : (SData × ℕ) × γ => F (.bfAsg p.1.1 p.1.2) p.2)
    (h5 : PolyT fun p : (KsRep × SData) × γ => F (.root (UPNodePolyT_ks p.1.1) p.1.2) p.2)
    (h6 : PolyT fun p : (KsRep × UCtx) × γ => F (.znf (UPNodePolyT_ks p.1.1) p.1.2) p.2)
    (h7 : PolyT fun p : (KsRep × PTab × UCtx) × γ =>
      F (.ampSum (UPNodePolyT_ks p.1.1) p.1.2.1 p.1.2.2) p.2)
    (h8 : PolyT fun p : (KsRep × PTab × ℕ × UCtx) × γ =>
      F (.sigma (UPNodePolyT_ks p.1.1) p.1.2.1 p.1.2.2.1 p.1.2.2.2) p.2)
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
  refine UPNodePolyT_node_ctx F ?_
  refine UPNodePolyT_sum_ctx (fun r c => F (UPNodePolyT_ofNice r) c) h1 ?_
  refine UPNodePolyT_sum_ctx (fun r c => F (UPNodePolyT_ofNice (.inr r)) c) h2 ?_
  refine UPNodePolyT_sum_ctx (fun r c => F (UPNodePolyT_ofNice (.inr (.inr r))) c) h3 ?_
  refine UPNodePolyT_sum_ctx (fun r c => F (UPNodePolyT_ofNice (.inr (.inr (.inr r)))) c) h4 ?_
  refine UPNodePolyT_sum_ctx
    (fun r c => F (UPNodePolyT_ofNice (.inr (.inr (.inr (.inr r))))) c) h5 ?_
  refine UPNodePolyT_sum_ctx
    (fun r c => F (UPNodePolyT_ofNice (.inr (.inr (.inr (.inr (.inr r)))))) c) h6 ?_
  refine UPNodePolyT_sum_ctx
    (fun r c => F (UPNodePolyT_ofNice (.inr (.inr (.inr (.inr (.inr (.inr r))))))) c) h7 ?_
  refine UPNodePolyT_sum_ctx
    (fun r c => F (UPNodePolyT_ofNice (.inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))) c)
    h8 ?_
  refine UPNodePolyT_sum_ctx
    (fun r c => F (UPNodePolyT_ofNice
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))))) c) h9 ?_
  refine UPNodePolyT_sum_ctx
    (fun r c => F (UPNodePolyT_ofNice
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))))) c) h10 ?_
  refine UPNodePolyT_sum_ctx
    (fun r c => F (UPNodePolyT_ofNice
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))))))) c) h11 ?_
  refine UPNodePolyT_sum_ctx
    (fun r c => F (UPNodePolyT_ofNice
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))))))) c) h12 ?_
  exact UPNodePolyT_sum_ctx
    (fun r c => F (UPNodePolyT_ofNice
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))))))))) c)
    h13 h14

set_option synthInstance.maxSize 4000 in
/-- Case split of a node function without context. -/
private theorem UPNodePolyT_node_fun {β : Type} [Enc β] (F : UNode → β)
    (h1 : PolyT fun p : ℤ => F (.cst p))
    (h2 : PolyT fun p : UO => F (.ev p))
    (h3 : PolyT fun p : SData => F (.bfAll p))
    (h4 : PolyT fun p : SData × ℕ => F (.bfAsg p.1 p.2))
    (h5 : PolyT fun p : KsRep × SData => F (.root (UPNodePolyT_ks p.1) p.2))
    (h6 : PolyT fun p : KsRep × UCtx => F (.znf (UPNodePolyT_ks p.1) p.2))
    (h7 : PolyT fun p : KsRep × PTab × UCtx => F (.ampSum (UPNodePolyT_ks p.1) p.2.1 p.2.2))
    (h8 : PolyT fun p : KsRep × PTab × ℕ × UCtx =>
      F (.sigma (UPNodePolyT_ks p.1) p.2.1 p.2.2.1 p.2.2.2))
    (h9 : PolyT fun p : ℕ × UCtx => F (.bfProd p.1 p.2))
    (h10 : PolyT fun p : UFrame × UCtx × ℕ × List ℕ => F (.classSum p.1 p.2.1 p.2.2.1 p.2.2.2))
    (h11 : PolyT fun p : UFrame × UCtx × ℕ × List ℕ × ℕ =>
      F (.classProd p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (h12 : PolyT fun p : UFrame × UCtx × ℕ × List ℕ => F (.lineSum p.1 p.2.1 p.2.2.1 p.2.2.2))
    (h13 : PolyT fun p : UFrame × UCtx × ℕ × List ℕ × ℕ =>
      F (.lineProd p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (h14 : PolyT fun p : SData × ℕ × List ℕ => F (.rtSumS p.1 p.2.1 p.2.2)) :
    PolyT F := by
  have h := UPNodePolyT_node_cases (γ := Unit) (fun n _ => F n)
    (h1.comp (g := fun p : ℤ × Unit => p.1) (by fun_prop))
    (h2.comp (g := fun p : UO × Unit => p.1) (by fun_prop))
    (h3.comp (g := fun p : SData × Unit => p.1) (by fun_prop))
    (h4.comp (g := fun p : (SData × ℕ) × Unit => p.1) (by fun_prop))
    (h5.comp (g := fun p : (KsRep × SData) × Unit => p.1) (by fun_prop))
    (h6.comp (g := fun p : (KsRep × UCtx) × Unit => p.1) (by fun_prop))
    (h7.comp (g := fun p : (KsRep × PTab × UCtx) × Unit => p.1) (by fun_prop))
    (h8.comp (g := fun p : (KsRep × PTab × ℕ × UCtx) × Unit => p.1) (by fun_prop))
    (h9.comp (g := fun p : (ℕ × UCtx) × Unit => p.1) (by fun_prop))
    (h10.comp (g := fun p : (UFrame × UCtx × ℕ × List ℕ) × Unit => p.1) (by fun_prop))
    (h11.comp (g := fun p : (UFrame × UCtx × ℕ × List ℕ × ℕ) × Unit => p.1) (by fun_prop))
    (h12.comp (g := fun p : (UFrame × UCtx × ℕ × List ℕ) × Unit => p.1) (by fun_prop))
    (h13.comp (g := fun p : (UFrame × UCtx × ℕ × List ℕ × ℕ) × Unit => p.1) (by fun_prop))
    (h14.comp (g := fun p : (SData × ℕ × List ℕ) × Unit => p.1) (by fun_prop))
  exact h.comp (g := fun n : UNode => (n, ())) (by fun_prop)

section helpers

variable {α : Type} [Enc α]

private theorem UPNodePolyT_rootOK_eq (u : KsRep) :
    rootOKU (UPNodePolyT_ks u) = (match u with | [] => false | q :: _ => decide (1 ≤ q.1.length)) := by
  rcases u with _ | ⟨q, u⟩ <;> rfl

private theorem UPNodePolyT_rootOK {u : α → KsRep} (hu : PolyT u) :
    PolyT fun x => rootOKU (UPNodePolyT_ks (u x)) :=
  (listCases (l := u) (d := fun _ => false) (f := fun _ q _ => decide (1 ≤ q.1.length)) hu
    (const false) (decide_le (const 1) (by fun_prop))).congr fun x => by
    rw [UPNodePolyT_rootOK_eq]; rcases u x with _ | ⟨q, l⟩ <;> rfl

private theorem UPNodePolyT_sigOK_eq (u : KsRep) (ctx : UCtx) :
    sigOKU (UPNodePolyT_ks u) ctx = (rootOKU (UPNodePolyT_ks u) && decide (0 < ctx.length)) := by
  rcases u with _ | ⟨q, u⟩ <;> rcases ctx with _ | ⟨fr, ctx⟩ <;> simp [sigOKU, rootOKU, UPNodePolyT_ks]

/-- The head level's first entry, in unary. -/
private theorem UPNodePolyT_head1 {u : α → KsRep} (hu : PolyT u) :
    Unary fun x => ((UPNodePolyT_ks (u x)).headD (0, 0)).1 :=
  (Unary.of_length (w := fun x => ((u x).headD ([], [])).1) (by fun_prop)).congr fun x => by
    dsimp only; rcases u x with _ | ⟨v, l⟩ <;> rfl

/-- The head level's second entry, in unary. -/
private theorem UPNodePolyT_head2 {u : α → KsRep} (hu : PolyT u) :
    Unary fun x => ((UPNodePolyT_ks (u x)).headD (0, 0)).2 :=
  (Unary.of_length (w := fun x => ((u x).headD ([], [])).2) (by fun_prop)).congr fun x => by
    dsimp only; rcases u x with _ | ⟨v, l⟩ <;> rfl

private theorem UPNodePolyT_sdRep : PolyT fun sd : SData => sd.rep :=
  PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)

private theorem UPNodePolyT_tabRep : PolyT fun t : PTab => t.rep :=
  PolyT.of_wd (f := fun r : PTabRep => r) (by fun_prop) PTab.rep (fun _ => rfl) (fun _ => rfl)

private theorem UPNodePolyT_frRep : PolyT fun fr : UFrame => fr.rep :=
  PolyT.of_wd (f := fun r : UFrameRep => r) (by fun_prop) UFrame.rep (fun _ => rfl) (fun _ => rfl)

private theorem UPNodePolyT_rects {g : α → ℕ} (hg : Unary g) : PolyT fun x => rects (g x) := by
  unfold rects
  have hp : PolyT fun q : α × (ℕ × ℕ) => pairs (g q.1) := pairs_polyT (hg.comp (by fun_prop))
  exact flatMap (f := fun x p => (pairs (g x)).map fun p' => (p, p'))
    (map (f := fun (q : α × (ℕ × ℕ)) p' => (q.2, p')) (by fun_prop) hp) (pairs_polyT hg)

private theorem UPNodePolyT_nRect {g : α → ℕ} (hg : Unary g) : Unary fun x => nRect (g x) :=
  Unary.of_length (UPNodePolyT_rects hg)

private theorem UPNodePolyT_edgesOver {N : α → ℕ} {μ : α → ℕ → ℕ} {A B : α → ℕ} (hN : Unary N)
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

private theorem UPNodePolyT_cdProd {N : α → ℕ} {d : α → ℕ → ℕ → ℕ} {μ : α → ℕ → ℕ} {A B : α → ℕ}
    (hN : Unary N) (hd : PolyT fun p : α × ℕ × ℕ => d p.1 p.2.1 p.2.2)
    (hμ : PolyT fun p : α × ℕ => μ p.1 p.2) (hA : PolyT A) (hB : PolyT B) :
    PolyT fun x => (shapeCG (N x) (d x)).cdProd (μ x) (A x) (B x) :=
  (prodN (map (f := fun x (e : ℕ × ℕ) => d x e.1 e.2) hd
    (UPNodePolyT_edgesOver hN hμ hA hB))).congr fun _ => rfl

private theorem UPNodePolyT_members {N : α → ℕ} {μ : α → ℕ → ℕ} {A : α → ℕ} (hN : Unary N)
    (hμ : PolyT fun p : α × ℕ => μ p.1 p.2) (hA : PolyT A) :
    PolyT fun x => members (N x) (μ x) (A x) :=
  filter (f := fun x a => decide (μ x a = A x)) (decide_eq hμ (hA.comp (by fun_prop))) (range hN)

end helpers

private def UPNodePolyT_bNr : UFrameRep → List Unit :=
  Sum.elim (fun q => List.replicate q.1.2.2.2.length ())
    (fun q => List.replicate (q.2.2.2.2.length * q.2.2.2.2.length + 2 * nRect q.2.2.2.2.length) ())

private theorem UPNodePolyT_unary_bN : Unary UFrame.bN := by
  have h : PolyT fun fr : UFrame => UPNodePolyT_bNr fr.rep := by
    unfold UPNodePolyT_bNr
    refine sumElim (s := fun fr : UFrame => fr.rep) UPNodePolyT_frRep ?_ ?_
    · exact Unary.of_length (w := fun q : UFrame × (SDataRep × List Unit × List ℕ) => q.2.1.2.2.2)
        (by fun_prop)
    · have hg : Unary fun q : UFrame × (List (List ℕ) × ℕ × PTabRep × List Unit × List ℕ) =>
          q.2.2.2.2.2.length := Unary.of_length (by fun_prop)
      exact (hg.mul hg).add ((Unary.const 2).mul (UPNodePolyT_nRect hg))
  refine h.congr fun fr => ?_
  rcases fr with ⟨sd, K, pi⟩ | ⟨T, s, tab, K, pi⟩ <;> rfl

private theorem UPNodePolyT_maxTable {α : Type} [Enc α] {T : α → List (List ℕ)} (hT : PolyT T) :
    PolyT fun x => maxTable (T x) := by
  have hfm : ∀ {β : Type} [Enc β] {l : β → List ℕ}, PolyT l → PolyT fun x => (l x).foldr max 0 := by
    intro β _ l hl
    obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
    refine foldr_add (g := fun _ e c => max e c) hl (by fun_prop) (by fun_prop) ⟨b, hb, ?_⟩
    intro x c e he
    have := hfb x e he
    rcases max_cases e c with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h] <;> omega
  unfold maxTable
  exact hfm (map (f := fun _ (r : List ℕ) => r.foldr max 0) (hfm (by fun_prop)) hT)

private theorem UPNodePolyT_unary_lamFr : Unary lamFr := by
  have hK : Unary fun p : UFrame × ℕ => p.1.K := unary_frame_K.comp (by fun_prop)
  have hd : PolyT fun q : (UFrame × ℕ) × ℕ => if q.1.2 = q.2 then 1 else q.1.1.d q.1.2 q.2 :=
    ite' (decide_eq (by fun_prop) (by fun_prop)) (const 1)
      (polyT_frame_d.comp (g := fun q : (UFrame × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) (by fun_prop))
  have hT : PolyT fun fr : UFrame => offTable fr.K fr.d :=
    (map (f := fun fr a => (List.range fr.K).map fun b => if a = b then 1 else fr.d a b)
      (map (f := fun (p : UFrame × ℕ) b => if p.2 = b then 1 else p.1.d p.2 b) hd (range hK))
      (range unary_frame_K)).congr fun _ => rfl
  have hM := UPNodePolyT_maxTable hT
  have hB : PolyT fun fr : UFrame => Nat.bits (maxTable (offTable fr.K fr.d)) := bits hM
  have hL : Unary fun fr : UFrame => (Nat.bits (maxTable (offTable fr.K fr.d))).length :=
    Unary.of_length hB
  have hS : Unary fun fr : UFrame => 1 + (Nat.bits (maxTable (offTable fr.K fr.d))).length :=
    Unary.add (f := fun _ => 1) (Unary.const 1) hL
  refine Unary.of_le hS polyT_lamFr fun fr => ?_
  unfold lamFr lamOf
  have : Nat.clog 2 (maxTable (offTable fr.K fr.d)) ≤ Nat.size (maxTable (offTable fr.K fr.d)) := by
    exact Nat.clog_le_of_le_pow (Nat.lt_size_self _).le
  rw [Nat.size_eq_bits_len]
  omega

end UPNodePolyT

open UPNodePolyT Groundwork.PolyT RingCSP.Alg.PolyTProto

variable (c1 cp : ℕ)

theorem polyT_kindU : PolyT fun n : UNode => ((uTree c1).kind n).idx := by
  refine UPNodePolyT_node_fun (fun n => ((uTree c1).kind n).idx) (const 2) (const 3) (const 0)
    (const 1) ?_ ?_ ?_ ?_ ?_ (const 0) (const 1) (const 0) (const 1) (const 0)
  · refine (ite' (decide_eq_true (UPNodePolyT_rootOK (u := fun p : KsRep × SData => p.1)
      (by fun_prop))) (const 4) (const 2)).congr fun p => ?_
    simp only [uTree, UNode.kind]
    split <;> rfl
  · refine (listCases (l := fun p : KsRep × UCtx => p.2) (d := fun _ => 2) (f := fun _ _ _ => 0)
      (by fun_prop) (const 2) (const 0)).congr fun p => ?_
    rcases p with ⟨u, _ | ⟨fr, c⟩⟩ <;> rfl
  · refine (listCases (l := fun p : KsRep × PTab × UCtx => p.2.2) (d := fun _ => 2)
      (f := fun _ _ _ => 0) (by fun_prop) (const 2) (const 0)).congr fun p => ?_
    rcases p with ⟨u, t, _ | ⟨fr, c⟩⟩ <;> rfl
  · refine (ite' (decide_eq_true (and' (UPNodePolyT_rootOK
      (u := fun p : KsRep × PTab × ℕ × UCtx => p.1) (by fun_prop))
      (decide_lt (f := fun _ => 0) (g := fun p : KsRep × PTab × ℕ × UCtx => p.2.2.2.length)
        (const 0) (by fun_prop)))) (const 4) (const 2)).congr fun p => ?_
    simp only [uTree, UNode.kind, UPNodePolyT_sigOK_eq]
    split <;> rfl
  · refine (listCases (l := fun p : ℕ × UCtx => p.2) (d := fun _ => 2) (f := fun _ _ _ => 1)
      (by fun_prop) (const 2) (const 1)).congr fun p => ?_
    rcases p with ⟨y, _ | ⟨fr, c⟩⟩ <;> rfl

theorem polyT_arityU : PolyT (uTree c1).arity := by
  refine UPNodePolyT_node_fun (uTree c1).arity (const 0) (const 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · exact (prodN (fst (snd (snd UPNodePolyT_sdRep)))).congr fun _ => rfl
  · exact (length (snd (snd (snd (UPNodePolyT_sdRep.comp (g := fun p : SData × ℕ => p.1)
      (by fun_prop)))))).congr fun _ => rfl
  · have hK := UPNodePolyT_head1 (u := fun p : KsRep × SData => p.1) (by fun_prop)
    have h6 : Unary fun p : KsRep × SData => ((UPNodePolyT_ks p.1).headD (0, 0)).1 ^ 6 :=
      (((((hK.mul hK).mul hK).mul hK).mul hK).mul hK).congr fun x => by
        dsimp only; ring_nf
    exact (pow_unary hK.poly h6).congr fun _ => rfl
  · have hcd : PolyT fun q : (KsRep × UCtx) × UFrame × UCtx =>
        (shapeCG q.2.1.K q.2.1.d).cdProd (fun _ => 0) 0 0 :=
      UPNodePolyT_cdProd (N := fun q : (KsRep × UCtx) × UFrame × UCtx => q.2.1.K)
        (d := fun q => q.2.1.d) (μ := fun _ _ => 0) (A := fun _ => 0) (B := fun _ => 0)
        (unary_frame_K.comp (by fun_prop))
        (polyT_frame_d.comp (g := fun r : ((KsRep × UCtx) × UFrame × UCtx) × ℕ × ℕ =>
          (r.1.2.1, r.2)) (by fun_prop)) (const 0) (const 0) (const 0)
    have hf : PolyT fun q : (KsRep × UCtx) × UFrame × UCtx =>
        if ampOKU (UPNodePolyT_ks q.1.1) q.2.1 = true then 1
        else (shapeCG q.2.1.K q.2.1.d).cdProd (fun _ => 0) 0 0 :=
      ite' (decide_eq_true ((polyT_ampOKU.comp
        (g := fun q : (KsRep × UCtx) × UFrame × UCtx => (q.1.1, q.2.1)) (by fun_prop)).congr
          fun _ => rfl)) (const 1) hcd
    refine (listCases (l := fun p : KsRep × UCtx => p.2) (d := fun _ => 0)
      (f := fun p fr _ => if ampOKU (UPNodePolyT_ks p.1) fr = true then 1
        else (shapeCG fr.K fr.d).cdProd (fun _ => 0) 0 0) (by fun_prop) (const 0) hf).congr
      fun p => ?_
    rcases p with ⟨u, _ | ⟨fr, c⟩⟩ <;> rfl
  · have hg := UPNodePolyT_head2 (u := fun q : (KsRep × PTab × UCtx) × UFrame × UCtx => q.1.1)
      (by fun_prop)
    have hN : PolyT fun q : (KsRep × PTab × UCtx) × UFrame × UCtx => q.1.2.1.N :=
      (fst (snd (UPNodePolyT_tabRep.comp (g := fun q : (KsRep × PTab × UCtx) × UFrame × UCtx =>
        q.1.2.1) (by fun_prop)))).congr fun _ => rfl
    refine (listCases (l := fun p : KsRep × PTab × UCtx => p.2.2) (d := fun _ => 0)
      (f := fun p _ _ => p.2.1.N ^ nRect ((UPNodePolyT_ks p.1).headD (0, 0)).2) (by fun_prop)
      (const 0) (pow_unary hN (UPNodePolyT_nRect hg))).congr fun p => ?_
    rcases p with ⟨u, t, _ | ⟨fr, c⟩⟩ <;> rfl
  · exact (pow_unary (UPNodePolyT_head1 (u := fun p : KsRep × PTab × ℕ × UCtx => p.1)
      (by fun_prop)).poly (UPNodePolyT_head2 (u := fun p : KsRep × PTab × ℕ × UCtx => p.1)
      (by fun_prop))).congr fun _ => rfl
  · refine (listCases (l := fun p : ℕ × UCtx => p.2) (d := fun _ => 0)
      (f := fun _ fr _ => fr.K) (by fun_prop) (const 0)
      (unary_frame_K.poly.comp (by fun_prop))).congr fun p => ?_
    rcases p with ⟨y, _ | ⟨fr, c⟩⟩ <;> rfl
  · exact (polyT_frame_d.comp (g := fun p : UFrame × UCtx × ℕ × List ℕ => (p.1, p.2.2.1, p.2.2.1))
      (by fun_prop)).congr fun _ => rfl
  · exact (length (UPNodePolyT_members (N := fun p : UFrame × UCtx × ℕ × List ℕ × ℕ => p.1.g)
      (μ := fun p => p.1.piF) (A := fun p => p.2.2.1) (unary_frame_g.comp (by fun_prop))
      (polyT_frame_piF.comp (g := fun q : (UFrame × UCtx × ℕ × List ℕ × ℕ) × ℕ => (q.1.1, q.2))
        (by fun_prop)) (by fun_prop))).congr fun _ => rfl
  · exact (polyT_frame_lineD.comp
      (g := fun p : UFrame × UCtx × ℕ × List ℕ => (p.1, p.2.2.1, p.2.2.1))
      (by fun_prop)).congr fun _ => rfl
  · exact (length (UPNodePolyT_members (N := fun p : UFrame × UCtx × ℕ × List ℕ × ℕ => p.1.bN)
      (μ := fun p => p.1.mu) (A := fun p => p.2.2.1) (UPNodePolyT_unary_bN.comp (by fun_prop))
      (polyT_frame_mu.comp (g := fun q : (UFrame × UCtx × ℕ × List ℕ × ℕ) × ℕ => (q.1.1, q.2))
        (by fun_prop)) (by fun_prop))).congr fun _ => rfl
  · exact (polyT_cProd.comp (g := fun p : SData × ℕ × List ℕ => (p.1, p.2.1))
      (by fun_prop)).congr fun _ => rfl

theorem polyT_cvalU : PolyT (uTree c1).cval :=
  UPNodePolyT_node_fun (uTree c1).cval id' (const 0) (const 0) (const 0) (const 0) (const 0)
    (const 0) (const 0) (const 0) (const 0) (const 0) (const 0) (const 0) (const 0)

theorem polyT_evU : PolyT fun n : UNode => onats (.eval ((uTree c1).ev n)) :=
  UPNodePolyT_node_fun (fun n : UNode => onats (.eval ((uTree c1).ev n))) (const [5, 0])
    ((cons' (f := fun _ => 5) (l := fun q : UO => q.1 :: q.2) (const 5) (by fun_prop)).congr fun _ => rfl)
    (const [5, 0]) (const [5, 0]) (const [5, 0]) (const [5, 0]) (const [5, 0]) (const [5, 0])
    (const [5, 0]) (const [5, 0]) (const [5, 0]) (const [5, 0]) (const [5, 0]) (const [5, 0])

theorem polyT_scoreU : PolyT fun p : UNode × ℕ => (uTree c1).score p.1 p.2 := by
  refine UPNodePolyT_node_cases (fun n k => (uTree c1).score n k) (const 0) (const 0) (const 0)
    (const 0) ?_ (const 0) (const 0) ?_ (const 0) (const 0) (const 0) (const 0) (const 0)
    (const 0)
  · refine (polyT_frame_score.comp (polyT_genFrameU.comp
      (g := fun p : (KsRep × SData) × ℕ => (p.1.2, (p.1.1.headD ([], [])).1, p.2))
      (by fun_prop))).congr fun p => ?_
    rcases p with ⟨⟨_ | ⟨v, l⟩, sd⟩, k⟩ <;> rfl
  · have hf : PolyT fun q : ((KsRep × PTab × ℕ × UCtx) × ℕ) × UFrame × UCtx =>
        (ampFrame (UPNodePolyT_ks q.1.1.1) q.1.1.2.1 q.1.1.2.2.1 q.2.1 q.1.2).score :=
      polyT_frame_score.comp ((polyT_ampFrame.comp
        (g := fun q : ((KsRep × PTab × ℕ × UCtx) × ℕ) × UFrame × UCtx =>
          (q.1.1.1, q.1.1.2.1, q.1.1.2.2.1, q.2.1, q.1.2)) (by fun_prop)).congr fun _ => rfl)
    refine (listCases (l := fun p : (KsRep × PTab × ℕ × UCtx) × ℕ => p.1.2.2.2) (d := fun _ => 0)
      (f := fun p fr _ => (ampFrame (UPNodePolyT_ks p.1.1) p.1.2.1 p.1.2.2.1 fr p.2).score)
      (by fun_prop) (const 0) hf).congr fun p => ?_
    rcases p with ⟨⟨u, t, s, _ | ⟨fr, c⟩⟩, k⟩ <;> rfl

theorem polyT_needU : PolyT (needU cp) := by
  refine UPNodePolyT_node_fun (needU cp) (const 0) (const 0) (const 0) (const 0) (const 0) ?_
    (const 0) (const 0) (const 0) (const 0) (const 0) (const 0) (const 0) (const 0)
  have hf : PolyT fun q : (KsRep × UCtx) × UFrame × UCtx =>
      if ampOKU (UPNodePolyT_ks q.1.1) q.2.1 = true then 2 ^ (cp * lamFr q.2.1) else 0 :=
    ite' (decide_eq_true ((polyT_ampOKU.comp
      (g := fun q : (KsRep × UCtx) × UFrame × UCtx => (q.1.1, q.2.1)) (by fun_prop)).congr
        fun _ => rfl))
      (two_pow ((Unary.const cp).mul (UPNodePolyT_unary_lamFr.comp (by fun_prop)))) (const 0)
  refine (listCases (l := fun p : KsRep × UCtx => p.2) (d := fun _ => 0)
    (f := fun p fr _ => if ampOKU (UPNodePolyT_ks p.1) fr = true then 2 ^ (cp * lamFr fr) else 0)
    (by fun_prop) (const 0) hf).congr fun p => ?_
  rcases p with ⟨u, _ | ⟨fr, c⟩⟩ <;> rfl

end RingCSP.Unif
