module

public import RingCSP.UnifSeg.SPAuxPolyT
public import RingCSP.Unif.UPChildPolyT

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif RingCSPSpecUniform Groundwork Groundwork.PolyT

namespace SPChildPolyT

open Groundwork.PolyT RingCSP.Alg.PolyTProto

/-- Levels from their unary representation. -/
private def SPChildPolyT_ofKs (u : KsSRep) : List SLevel :=
  u.map fun q => (q.1.length, q.2.1.length, q.2.2.length)

private abbrev SPChildPolyT_Nice : Type :=
  ℤ ⊕ UO ⊕ SData ⊕ (SData × ℕ) ⊕ (KsSRep × List Unit × SData) ⊕ (KsSRep × List Unit × SCtx) ⊕
    (KsSRep × List Unit × STab × SCtx) ⊕ (KsSRep × List Unit × STab × ℕ × SCtx) ⊕ (ℕ × SCtx) ⊕
    (SFrame × SCtx × ℕ × List ℕ) ⊕ (SFrame × SCtx × ℕ × List ℕ × ℕ) ⊕
    (SFrame × SCtx × ℕ × List ℕ) ⊕ (SFrame × SCtx × ℕ × List ℕ × ℕ) ⊕ (SData × ℕ × List ℕ)

private def SPChildPolyT_toNice : SNode → SPChildPolyT_Nice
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

private def SPChildPolyT_ofNice : SPChildPolyT_Nice → SNode :=
  Sum.elim (fun v => .cst v) <| Sum.elim (fun q => .ev q) <| Sum.elim (fun sd => .bfAll sd) <|
  Sum.elim (fun q => .bfAsg q.1 q.2) <|
  Sum.elim (fun q => .root (SPChildPolyT_ofKs q.1) q.2.1 q.2.2) <|
  Sum.elim (fun q => .znf (SPChildPolyT_ofKs q.1) q.2.1 q.2.2) <|
  Sum.elim (fun q => .ampSum (SPChildPolyT_ofKs q.1) q.2.1 q.2.2.1 q.2.2.2) <|
  Sum.elim (fun q => .sigma (SPChildPolyT_ofKs q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) <|
  Sum.elim (fun q => .bfProd q.1 q.2) <|
  Sum.elim (fun q => .classSum q.1 q.2.1 q.2.2.1 q.2.2.2) <|
  Sum.elim (fun q => .classProd q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) <|
  Sum.elim (fun q => .lineSum q.1 q.2.1 q.2.2.1 q.2.2.2) <|
  Sum.elim (fun q => .lineProd q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) <|
  fun q => .rtSumS q.1 q.2.1 q.2.2

private theorem SPChildPolyT_unaryU_length (u : List Unit) : unaryU u.length = u := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [unaryU, List.replicate_succ] at ih ⊢; exact ih

private theorem SPChildPolyT_ksRep_ofKs (u : KsSRep) : ksSRep (SPChildPolyT_ofKs u) = u := by
  simp [ksSRep, SPChildPolyT_ofKs, Function.comp_def, SPChildPolyT_unaryU_length]

private theorem SPChildPolyT_ofKs_ksRep (ks : List SLevel) : SPChildPolyT_ofKs (ksSRep ks) = ks := by
  simp [ksSRep, SPChildPolyT_ofKs, Function.comp_def, unaryU]

private theorem SPChildPolyT_toV_ctx (ctx : SCtx) :
    Enc.toV ctx = Enc.toV (ctx.map SFrame.rep) := by
  induction ctx with
  | nil => rfl
  | cons fr ctx ih =>
    show TM.V.cons (Enc.toV fr.rep) (Enc.toV ctx) =
      TM.V.cons (Enc.toV fr.rep) (Enc.toV (ctx.map SFrame.rep))
    rw [ih]

private theorem SPChildPolyT_toV_inl {α β : Type} [Enc α] [Enc β] (x : α) :
    Enc.toV (Sum.inl x : α ⊕ β) = TM.V.cons (.bit false) (Enc.toV x) := rfl

private theorem SPChildPolyT_toV_inr {α β : Type} [Enc α] [Enc β] (x : β) :
    Enc.toV (Sum.inr x : α ⊕ β) = TM.V.cons (.bit true) (Enc.toV x) := rfl

private theorem SPChildPolyT_toV_pair {α β : Type} [Enc α] [Enc β] (a : α) (b : β) :
    Enc.toV (a, b) = TM.V.cons (Enc.toV a) (Enc.toV b) := rfl

private theorem SPChildPolyT_toV_frame (fr : SFrame) : Enc.toV fr = Enc.toV fr.rep := rfl
private theorem SPChildPolyT_toV_tab (t : STab) : Enc.toV t = Enc.toV t.rep := rfl
private theorem SPChildPolyT_toV_sd (sd : SData) : Enc.toV sd = Enc.toV sd.rep := rfl

set_option synthInstance.maxSize 4000 in
private theorem SPChildPolyT_toV_node (n : SNode) :
    Enc.toV n = Enc.toV (SPChildPolyT_toNice n) := by
  cases n <;> simp only [SPChildPolyT_toNice] <;>
    first
    | rfl
    | (show Enc.toV (SNode.rep _) = _; simp only [SNode.rep]
       simp only [SPChildPolyT_toV_inl, SPChildPolyT_toV_inr, SPChildPolyT_toV_pair,
         SPChildPolyT_toV_ctx, SPChildPolyT_toV_frame, SPChildPolyT_toV_tab])

set_option synthInstance.maxSize 4000 in
private theorem SPChildPolyT_toNice_ofNice (r : SPChildPolyT_Nice) :
    SPChildPolyT_toNice (SPChildPolyT_ofNice r) = r := by
  rcases r with v | q | sd | q | ⟨u, sd⟩ | ⟨u, c⟩ | ⟨u, t, c⟩ | ⟨u, t, s, c⟩ | q | q | q | q | q |
    q <;> simp [SPChildPolyT_ofNice, SPChildPolyT_toNice, SPChildPolyT_ksRep_ofKs]

private theorem SPChildPolyT_ofNice_toNice (n : SNode) :
    SPChildPolyT_ofNice (SPChildPolyT_toNice n) = n := by
  cases n <;> simp [SPChildPolyT_ofNice, SPChildPolyT_toNice, SPChildPolyT_ofKs_ksRep]

set_option synthInstance.maxSize 4000 in
private theorem SPChildPolyT_wd_node (n : SNode) : wd n = wd (SPChildPolyT_toNice n) := by
  unfold wd; rw [SPChildPolyT_toV_node]

set_option synthInstance.maxSize 4000 in
private theorem SPChildPolyT_mkNode {α : Type} [Enc α] {s : α → SPChildPolyT_Nice} (hs : PolyT s) :
    PolyT fun x => SPChildPolyT_ofNice (s x) :=
  PolyT.of_wd hs id (fun _ => rfl)
    (fun x => by rw [SPChildPolyT_wd_node, SPChildPolyT_toNice_ofNice]; rfl)

set_option synthInstance.maxSize 4000 in
private theorem SPChildPolyT_node_ctx {γ β : Type} [Enc γ] [Enc β] (F : SNode → γ → β)
    (h : PolyT fun p : SPChildPolyT_Nice × γ => F (SPChildPolyT_ofNice p.1) p.2) :
    PolyT fun p : SNode × γ => F p.1 p.2 :=
  PolyT.of_wd h (fun p => (SPChildPolyT_toNice p.1, p.2))
    (fun p => by
      show TM.code (TM.V.cons _ _) = TM.code (TM.V.cons _ _)
      rw [SPChildPolyT_toV_node])
    (fun p => by simp only [SPChildPolyT_ofNice_toNice])

private theorem SPChildPolyT_sum_ctx {A B γ δ : Type} [Enc A] [Enc B] [Enc γ] [Enc δ]
    (F : A ⊕ B → γ → δ)
    (ha : PolyT fun p : A × γ => F (.inl p.1) p.2) (hb : PolyT fun p : B × γ => F (.inr p.1) p.2) :
    PolyT fun p : (A ⊕ B) × γ => F p.1 p.2 := by
  have h := sumElim (s := fun p : (A ⊕ B) × γ => p.1) (f := fun p a => F (.inl a) p.2)
    (g := fun p b => F (.inr b) p.2) (by fun_prop)
    (ha.comp (g := fun q : ((A ⊕ B) × γ) × A => (q.2, q.1.2)) (by fun_prop))
    (hb.comp (g := fun q : ((A ⊕ B) × γ) × B => (q.2, q.1.2)) (by fun_prop))
  exact h.congr fun p => by rcases p with ⟨a | b, c⟩ <;> rfl

set_option synthInstance.maxSize 4000 in
private theorem SPChildPolyT_node_cases {γ β : Type} [Enc γ] [Enc β] (F : SNode → γ → β)
    (h1 : PolyT fun p : ℤ × γ => F (.cst p.1) p.2)
    (h2 : PolyT fun p : UO × γ => F (.ev p.1) p.2)
    (h3 : PolyT fun p : SData × γ => F (.bfAll p.1) p.2)
    (h4 : PolyT fun p : (SData × ℕ) × γ => F (.bfAsg p.1.1 p.1.2) p.2)
    (h5 : PolyT fun p : (KsSRep × List Unit × SData) × γ =>
      F (.root (SPChildPolyT_ofKs p.1.1) p.1.2.1 p.1.2.2) p.2)
    (h6 : PolyT fun p : (KsSRep × List Unit × SCtx) × γ =>
      F (.znf (SPChildPolyT_ofKs p.1.1) p.1.2.1 p.1.2.2) p.2)
    (h7 : PolyT fun p : (KsSRep × List Unit × STab × SCtx) × γ =>
      F (.ampSum (SPChildPolyT_ofKs p.1.1) p.1.2.1 p.1.2.2.1 p.1.2.2.2) p.2)
    (h8 : PolyT fun p : (KsSRep × List Unit × STab × ℕ × SCtx) × γ =>
      F (.sigma (SPChildPolyT_ofKs p.1.1) p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2) p.2)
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
  refine SPChildPolyT_node_ctx F ?_
  refine SPChildPolyT_sum_ctx (fun r c => F (SPChildPolyT_ofNice r) c) h1 ?_
  refine SPChildPolyT_sum_ctx (fun r c => F (SPChildPolyT_ofNice (.inr r)) c) h2 ?_
  refine SPChildPolyT_sum_ctx (fun r c => F (SPChildPolyT_ofNice (.inr (.inr r))) c) h3 ?_
  refine SPChildPolyT_sum_ctx (fun r c => F (SPChildPolyT_ofNice (.inr (.inr (.inr r)))) c) h4 ?_
  refine SPChildPolyT_sum_ctx
    (fun r c => F (SPChildPolyT_ofNice (.inr (.inr (.inr (.inr r))))) c) h5 ?_
  refine SPChildPolyT_sum_ctx
    (fun r c => F (SPChildPolyT_ofNice (.inr (.inr (.inr (.inr (.inr r)))))) c) h6 ?_
  refine SPChildPolyT_sum_ctx
    (fun r c => F (SPChildPolyT_ofNice (.inr (.inr (.inr (.inr (.inr (.inr r))))))) c) h7 ?_
  refine SPChildPolyT_sum_ctx (fun r c =>
    F (SPChildPolyT_ofNice (.inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))) c) h8 ?_
  refine SPChildPolyT_sum_ctx (fun r c =>
    F (SPChildPolyT_ofNice (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))))) c) h9 ?_
  refine SPChildPolyT_sum_ctx (fun r c => F (SPChildPolyT_ofNice
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))))) c) h10 ?_
  refine SPChildPolyT_sum_ctx (fun r c => F (SPChildPolyT_ofNice
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))))))) c) h11 ?_
  refine SPChildPolyT_sum_ctx (fun r c => F (SPChildPolyT_ofNice
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))))))) c) h12 ?_
  exact SPChildPolyT_sum_ctx (fun r c => F (SPChildPolyT_ofNice
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))))))))) c)
    h13 h14

/-! #### Constructors -/

section ctors

variable {α : Type} [Enc α]

set_option synthInstance.maxSize 4000

private theorem SPChildPolyT_mk_cst {v : α → ℤ} (hv : PolyT v) : PolyT fun x => SNode.cst (v x) :=
  (SPChildPolyT_mkNode (s := fun x => .inl (v x)) (by fun_prop)).congr fun _ => rfl

private theorem SPChildPolyT_mk_ev {q : α → UO} (hq : PolyT q) : PolyT fun x => SNode.ev (q x) :=
  (SPChildPolyT_mkNode (s := fun x => .inr (.inl (q x))) (by fun_prop)).congr fun _ => rfl

private theorem SPChildPolyT_mk_bfAsg {sd : α → SData} {k : α → ℕ} (hs : PolyT sd)
    (hk : PolyT k) : PolyT fun x => SNode.bfAsg (sd x) (k x) :=
  (SPChildPolyT_mkNode (s := fun x => .inr (.inr (.inr (.inl (sd x, k x))))) (by fun_prop)).congr
    fun _ => rfl

private theorem SPChildPolyT_mk_znf {u : α → KsSRep} {pd : α → List Unit} {c : α → SCtx}
    (hu : PolyT u) (hp : PolyT pd) (hc : PolyT c) :
    PolyT fun x => SNode.znf (SPChildPolyT_ofKs (u x)) (pd x) (c x) :=
  (SPChildPolyT_mkNode (s := fun x => .inr (.inr (.inr (.inr (.inr (.inl (u x, pd x, c x)))))))
    (by fun_prop)).congr fun _ => rfl

private theorem SPChildPolyT_mk_ampSum {u : α → KsSRep} {pd : α → List Unit} {t : α → STab}
    {c : α → SCtx} (hu : PolyT u) (hp : PolyT pd) (ht : PolyT t) (hc : PolyT c) :
    PolyT fun x => SNode.ampSum (SPChildPolyT_ofKs (u x)) (pd x) (t x) (c x) :=
  (SPChildPolyT_mkNode (s := fun x =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inl (u x, pd x, t x, c x))))))))
    (by fun_prop)).congr fun _ => rfl

private theorem SPChildPolyT_mk_sigma {u : α → KsSRep} {pd : α → List Unit} {t : α → STab}
    {k : α → ℕ} {c : α → SCtx}
    (hu : PolyT u) (hp : PolyT pd) (ht : PolyT t) (hk : PolyT k) (hc : PolyT c) :
    PolyT fun x => SNode.sigma (SPChildPolyT_ofKs (u x)) (pd x) (t x) (k x) (c x) :=
  (SPChildPolyT_mkNode (s := fun x =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (u x, pd x, t x, k x, c x)))))))))
    (by fun_prop)).congr fun _ => rfl

private theorem SPChildPolyT_mk_bfProd {k : α → ℕ} {c : α → SCtx} (hk : PolyT k) (hc : PolyT c) :
    PolyT fun x => SNode.bfProd (k x) (c x) :=
  (SPChildPolyT_mkNode (s := fun x =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k x, c x))))))))))
    (by fun_prop)).congr fun _ => rfl

private theorem SPChildPolyT_mk_classSum {f : α → SFrame} {c : α → SCtx} {A : α → ℕ}
    {z : α → List ℕ} (hf : PolyT f) (hc : PolyT c) (hA : PolyT A) (hz : PolyT z) :
    PolyT fun x => SNode.classSum (f x) (c x) (A x) (z x) :=
  (SPChildPolyT_mkNode (s := fun x =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (f x, c x, A x, z x)))))))))))
    (by fun_prop)).congr fun _ => rfl

private theorem SPChildPolyT_mk_classProd {f : α → SFrame} {c : α → SCtx} {A : α → ℕ}
    {z : α → List ℕ} {y : α → ℕ} (hf : PolyT f) (hc : PolyT c) (hA : PolyT A) (hz : PolyT z)
    (hy : PolyT y) :
    PolyT fun x => SNode.classProd (f x) (c x) (A x) (z x) (y x) :=
  (SPChildPolyT_mkNode (s := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl (f x, c x, A x, z x, y x))))))))))))
    (by fun_prop)).congr fun _ => rfl

private theorem SPChildPolyT_mk_lineSum {f : α → SFrame} {c : α → SCtx} {A : α → ℕ}
    {z : α → List ℕ} (hf : PolyT f) (hc : PolyT c) (hA : PolyT A) (hz : PolyT z) :
    PolyT fun x => SNode.lineSum (f x) (c x) (A x) (z x) :=
  (SPChildPolyT_mkNode (s := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inl (f x, c x, A x, z x)))))))))))))
    (by fun_prop)).congr fun _ => rfl

private theorem SPChildPolyT_mk_lineProd {f : α → SFrame} {c : α → SCtx} {A : α → ℕ}
    {z : α → List ℕ} {y : α → ℕ} (hf : PolyT f) (hc : PolyT c) (hA : PolyT A) (hz : PolyT z)
    (hy : PolyT y) :
    PolyT fun x => SNode.lineProd (f x) (c x) (A x) (z x) (y x) :=
  (SPChildPolyT_mkNode (s := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inl (f x, c x, A x, z x, y x))))))))))))))
    (by fun_prop)).congr fun _ => rfl

end ctors

/-! #### Frame helpers -/

private abbrev SPChildPolyT_Alt : Type :=
  (SData × List Unit × List ℕ) ⊕ (List (List ℕ) × ℕ × STab × List Unit × List ℕ)

private def SPChildPolyT_toAlt : SFrame → SPChildPolyT_Alt
  | .gen sd K pi => .inl (sd, unaryU K, pi)
  | .amp T s tab K pi => .inr (T, s, tab, unaryU K, pi)

private def SPChildPolyT_ofAlt : SPChildPolyT_Alt → SFrame
  | .inl (sd, u, pi) => .gen sd u.length pi
  | .inr (T, s, tab, u, pi) => .amp T s tab u.length pi

private theorem SPChildPolyT_ofAlt_toAlt (fr : SFrame) :
    SPChildPolyT_ofAlt (SPChildPolyT_toAlt fr) = fr := by
  cases fr <;> simp [SPChildPolyT_toAlt, SPChildPolyT_ofAlt, unaryU]

private theorem SPChildPolyT_frame_fun {β : Type} [Enc β] (F : SFrame → β)
    (hg : PolyT fun p : SData × List Unit × List ℕ => F (.gen p.1 p.2.1.length p.2.2))
    (ha : PolyT fun p : List (List ℕ) × ℕ × STab × List Unit × List ℕ =>
      F (.amp p.1 p.2.1 p.2.2.1 p.2.2.2.1.length p.2.2.2.2)) :
    PolyT F := by
  have h : PolyT fun p : SPChildPolyT_Alt => F (SPChildPolyT_ofAlt p) := by
    have h1 := sumElim (s := fun p : SPChildPolyT_Alt => p)
      (f := fun _ a => F (.gen a.1 a.2.1.length a.2.2))
      (g := fun _ b => F (.amp b.1 b.2.1 b.2.2.1 b.2.2.2.1.length b.2.2.2.2)) (by fun_prop)
      (hg.comp (g := fun q : SPChildPolyT_Alt × (SData × List Unit × List ℕ) => q.2)
        (by fun_prop))
      (ha.comp (g := fun q : SPChildPolyT_Alt ×
        (List (List ℕ) × ℕ × STab × List Unit × List ℕ) => q.2) (by fun_prop))
    exact h1.congr fun p => by rcases p with (⟨sd, u, pi⟩ | ⟨T, s, tab, u, pi⟩) <;> rfl
  exact PolyT.of_wd h SPChildPolyT_toAlt
    (fun p => by rcases p with (_ | _) <;> rfl)
    (fun p => by simp [SPChildPolyT_ofAlt_toAlt])

private theorem SPChildPolyT_sdRep : PolyT SData.rep :=
  PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)

section generic

variable {α : Type} [Enc α]

private theorem SPChildPolyT_rects {g : α → ℕ} (hg : Unary g) : PolyT fun x => rects (g x) := by
  unfold rects
  have hp : PolyT fun q : α × (ℕ × ℕ) => pairs (g q.1) := pairs_polyT (hg.comp (by fun_prop))
  exact flatMap (f := fun x p => (pairs (g x)).map fun p' => (p, p'))
    (map (f := fun (q : α × (ℕ × ℕ)) p' => (q.2, p')) (by fun_prop) hp) (pairs_polyT hg)

private theorem SPChildPolyT_unary_nRect {g : α → ℕ} (hg : Unary g) :
    Unary fun x => nRect (g x) :=
  Unary.of_length (SPChildPolyT_rects hg)

private theorem SPChildPolyT_edgesOver {N : α → ℕ} {μ : α → ℕ → ℕ} {A B : α → ℕ} (hN : Unary N)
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

private theorem SPChildPolyT_members {N : α → ℕ} {μ : α → ℕ → ℕ} {A : α → ℕ} (hN : Unary N)
    (hμ : PolyT fun p : α × ℕ => μ p.1 p.2) (hA : PolyT A) :
    PolyT fun x => members (N x) (μ x) (A x) :=
  filter (f := fun x a => decide (μ x a = A x)) (decide_eq hμ (hA.comp (by fun_prop))) (range hN)

private theorem SPChildPolyT_listOf {N : α → ℕ} {w : α → ℕ → ℕ} (hN : Unary N)
    (hw : PolyT fun p : α × ℕ => w p.1 p.2) : PolyT fun x => listOf (N x) (w x) :=
  map hw (range hN)

private theorem SPChildPolyT_edgeDigit {N : α → ℕ} {d : α → ℕ → ℕ → ℕ} {μ : α → ℕ → ℕ}
    {A B c a b : α → ℕ}
    (hN : Unary N) (hd : PolyT fun p : α × ℕ × ℕ => d p.1 p.2.1 p.2.2)
    (hμ : PolyT fun p : α × ℕ => μ p.1 p.2) (hA : PolyT A) (hB : PolyT B) (hc : PolyT c)
    (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => (shapeCG (N x) (d x)).edgeDigit (edgesOver (N x) (μ x) (A x) (B x)) (c x)
      (min (a x) (b x), max (a x) (b x)) := by
  have hE := SPChildPolyT_edgesOver hN hμ hA hB
  have hl := map (f := fun x (e : ℕ × ℕ) => d x e.1 e.2) hd hE
  have hi : PolyT fun x =>
      (edgesOver (N x) (μ x) (A x) (B x)).idxOf (min (a x) (b x), max (a x) (b x)) :=
    idxOf (by fun_prop) hE
  exact (mrDigit_polyT.comp (g := fun x => (_, c x, _)) (prodMk hl (prodMk hc hi))).congr
    fun _ => rfl

private theorem SPChildPolyT_mview {N : α → ℕ} {d : α → ℕ → ℕ → ℕ} {μ : α → ℕ → ℕ}
    {z : α → ℕ → ℕ} {A y a : α → ℕ}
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
  have e1 := SPChildPolyT_edgeDigit (N := fun p : α × ℕ => N p.1) (d := fun p => d p.1)
    (μ := fun p => μ p.1)
    (A := fun p => A p.1) (B := fun p => A p.1) (c := fun p => y p.1) (a := fun p => a p.1)
    (b := fun p => p.2) hN' hd' hμ' hA' hA' hy' ha' hb'
  have e2 := SPChildPolyT_edgeDigit (N := fun p : α × ℕ => N p.1) (d := fun p => d p.1)
    (μ := fun p => μ p.1)
    (A := fun p => A p.1) (B := fun p => μ p.1 p.2) (c := fun p => z p.1 (μ p.1 p.2))
    (a := fun p => a p.1) (b := fun p => p.2) hN' hd' hμ' hA' hμb hzb ha' hb'
  have h := ite' (c := fun p : α × ℕ => p.2 < N p.1 ∧ p.2 ≠ a p.1)
    (decide_and (decide_lt hb' (Unary.poly hN')) (decide_ne hb' ha'))
    (ite' (c := fun p : α × ℕ => μ p.1 p.2 = A p.1) (decide_eq hμb hA') e1 e2) (const 0)
  exact h

end generic

private theorem SPChildPolyT_unary_bN : Unary SFrame.bN := by
  refine SPChildPolyT_frame_fun (fun fr => List.replicate fr.bN ()) ?_ ?_
  · exact (Unary.of_length (w := fun p : SData × List Unit × List ℕ => p.1.rep.2.2.2)
      (snd (snd (snd (SPChildPolyT_sdRep.comp
        (g := fun p : SData × List Unit × List ℕ => p.1) (by fun_prop)))))).congr fun p => by
          simp [SFrame.bN, SData.rep]
  · have hg : Unary fun p : List (List ℕ) × ℕ × STab × List Unit × List ℕ => p.2.2.2.2.length :=
      Unary.of_length (by fun_prop)
    exact ((hg.mul hg).add ((Unary.const 2).mul (SPChildPolyT_unary_nRect hg))).congr fun p => rfl

private theorem SPChildPolyT_classView :
    PolyT fun p : SFrame × ℕ × ℕ =>
      listOf p.1.K (p.1.shape.mview (fun _ => 0) 0 (fun _ => 0) p.2.1 p.2.2) := by
  have hK : Unary fun p : SFrame × ℕ × ℕ => p.1.K := unary_frameS_K.comp (by fun_prop)
  exact SPChildPolyT_listOf (N := fun p : SFrame × ℕ × ℕ => p.1.K)
    (w := fun p => (shapeCG p.1.K p.1.d).mview (fun _ => 0) 0 (fun _ => 0) p.2.1 p.2.2) hK
    (SPChildPolyT_mview (N := fun p : SFrame × ℕ × ℕ => p.1.K) (d := fun p => p.1.d)
      (μ := fun _ _ => 0)
      (z := fun _ _ => 0) (A := fun _ => 0) (y := fun p => p.2.1) (a := fun p => p.2.2) hK
      (polyT_frameS_d.comp (g := fun q : (SFrame × ℕ × ℕ) × ℕ × ℕ => (q.1.1, q.2)) (by fun_prop))
      (const 0) (const 0) (const 0) (by fun_prop) (by fun_prop))

private theorem SPChildPolyT_lineView :
    PolyT fun p : SFrame × ℕ × List ℕ × ℕ × ℕ =>
      listOf p.1.g (p.1.lineShape.mview p.1.piF p.2.1 (getL p.2.2.1) p.2.2.2.1 p.2.2.2.2) := by
  have hN : Unary fun p : SFrame × ℕ × List ℕ × ℕ × ℕ => p.1.g :=
    unary_frameS_g.comp (by fun_prop)
  unfold getL
  exact SPChildPolyT_listOf (N := fun p : SFrame × ℕ × List ℕ × ℕ × ℕ => p.1.g)
    (w := fun p => (shapeCG p.1.g p.1.lineD).mview p.1.piF p.2.1 (fun b => p.2.2.1.getD b 0)
      p.2.2.2.1 p.2.2.2.2) hN
    (SPChildPolyT_mview (N := fun p : SFrame × ℕ × List ℕ × ℕ × ℕ => p.1.g)
      (d := fun p => p.1.lineD)
      (μ := fun p => p.1.piF) (z := fun p b => p.2.2.1.getD b 0) (A := fun p => p.2.1)
      (y := fun p => p.2.2.2.1) (a := fun p => p.2.2.2.2) hN
      (polyT_frameS_lineD.comp
        (g := fun q : (SFrame × ℕ × List ℕ × ℕ × ℕ) × ℕ × ℕ => (q.1.1, q.2)) (by fun_prop))
      (polyT_frameS_piF.comp (g := fun q : (SFrame × ℕ × List ℕ × ℕ × ℕ) × ℕ => (q.1.1, q.2))
        (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

private theorem SPChildPolyT_baseView :
    PolyT fun p : SFrame × ℕ × List ℕ × ℕ × ℕ =>
      listOf p.1.bN (p.1.baseShape.mview p.1.mu p.2.1 (getL p.2.2.1) p.2.2.2.1 p.2.2.2.2) := by
  have hN : Unary fun p : SFrame × ℕ × List ℕ × ℕ × ℕ => p.1.bN :=
    SPChildPolyT_unary_bN.comp (by fun_prop)
  unfold getL
  exact SPChildPolyT_listOf (N := fun p : SFrame × ℕ × List ℕ × ℕ × ℕ => p.1.bN)
    (w := fun p => (shapeCG p.1.bN p.1.bD).mview p.1.mu p.2.1 (fun b => p.2.2.1.getD b 0)
      p.2.2.2.1 p.2.2.2.2) hN
    (SPChildPolyT_mview (N := fun p : SFrame × ℕ × List ℕ × ℕ × ℕ => p.1.bN)
      (d := fun p => p.1.bD)
      (μ := fun p => p.1.mu) (z := fun p b => p.2.2.1.getD b 0) (A := fun p => p.2.1)
      (y := fun p => p.2.2.2.1) (a := fun p => p.2.2.2.2) hN
      (polyT_frameS_bD.comp
        (g := fun q : (SFrame × ℕ × List ℕ × ℕ × ℕ) × ℕ × ℕ => (q.1.1, q.2)) (by fun_prop))
      (polyT_frameS_mu.comp (g := fun q : (SFrame × ℕ × List ℕ × ℕ × ℕ) × ℕ => (q.1.1, q.2))
        (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

private theorem SPChildPolyT_members_line :
    PolyT fun p : SFrame × ℕ => members p.1.bN p.1.mu p.2 :=
  SPChildPolyT_members (N := fun p : SFrame × ℕ => p.1.bN) (μ := fun p => p.1.mu)
    (A := fun p => p.2)
    (SPChildPolyT_unary_bN.comp (by fun_prop))
    (polyT_frameS_mu.comp (g := fun q : (SFrame × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop))
    (by fun_prop)

private theorem SPChildPolyT_members_class :
    PolyT fun p : SFrame × ℕ => members p.1.g p.1.piF p.2 :=
  SPChildPolyT_members (N := fun p : SFrame × ℕ => p.1.g) (μ := fun p => p.1.piF)
    (A := fun p => p.2)
    (unary_frameS_g.comp (by fun_prop))
    (polyT_frameS_piF.comp (g := fun q : (SFrame × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop))
    (by fun_prop)

end SPChildPolyT

open SPChildPolyT Groundwork.PolyT RingCSP.Alg.PolyTProto in
/-- **P06.** -/
theorem polyT_childS (c1 cp : ℕ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    PolyT fun p : SNode × ℕ => (uTreeS c1 cp).child p.1 p.2 := by
  refine (SPChildPolyT_node_cases (γ := ℕ) (fun n k => (uTreeS c1 cp).child n k)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).congr fun _ => rfl
  · -- cst
    exact (SPChildPolyT_mk_cst (const 0)).congr fun p => rfl
  · -- ev
    exact (SPChildPolyT_mk_cst (const 0)).congr fun p => rfl
  · -- bfAll
    exact (SPChildPolyT_mk_bfAsg (sd := fun p : SData × ℕ => p.1) (k := fun p => p.2)
      (by fun_prop) (by fun_prop)).congr fun p => rfl
  · -- bfAsg
    exact (SPChildPolyT_mk_ev (polyT_bfQueryS.comp (g := fun p : (SData × ℕ) × ℕ =>
      (p.1.1, p.1.2, p.2)) (by fun_prop))).congr fun p => rfl
  · -- root
    refine (SPChildPolyT_mk_znf (u := fun p : (KsSRep × List Unit × SData) × ℕ => p.1.1.tail)
      (pd := fun p => p.1.2.1)
      (c := fun p => [genFrameS p.1.2.2 (p.1.1.headD ([], [], [])).1.length p.2]) (by fun_prop)
      (by fun_prop)
      (cons' (polyT_genFrameS.comp
        (g := fun p : (KsSRep × List Unit × SData) × ℕ =>
          (p.1.2.2, (p.1.1.headD ([], [], [])).1, p.2))
        (by fun_prop)) (const []))).congr fun p => ?_
    rcases p with ⟨⟨_ | ⟨v, l⟩, pad, sd⟩, k⟩ <;> rfl
  · -- znf
    have hlam : PolyT fun q : ((KsSRep × List Unit × SCtx) × ℕ) × SFrame × SCtx =>
        List.replicate (lamFrS q.2.1) () := unary_lamFrS.comp (by fun_prop)
    have hst : PolyT fun q : ((KsSRep × List Unit × SCtx) × ℕ) × SFrame × SCtx =>
        stabOf c1 cp q.1.1.2.1 (lamFrS q.2.1) (q.1.1.1.headD ([], [], [])).2.2.length :=
      ((polyT_stabOf c1 cp htab).comp
        (g := fun q : ((KsSRep × List Unit × SCtx) × ℕ) × SFrame × SCtx =>
          (q.1.1.2.1, List.replicate (lamFrS q.2.1) (), (q.1.1.1.headD ([], [], [])).2.2))
        (prodMk (by fun_prop) (prodMk hlam (by fun_prop)))).congr fun q => by simp
    have hf : PolyT fun q : ((KsSRep × List Unit × SCtx) × ℕ) × SFrame × SCtx =>
        if ampOKS (SPChildPolyT_ofKs q.1.1.1) q.2.1 = true then
          SNode.ampSum (SPChildPolyT_ofKs q.1.1.1) q.1.1.2.1
            (stabOf c1 cp q.1.1.2.1 (lamFrS q.2.1) (q.1.1.1.headD ([], [], [])).2.2.length)
            (q.2.1 :: q.2.2)
        else SNode.bfProd q.1.2 (q.2.1 :: q.2.2) := by
      refine ite' (decide_eq_true ((polyT_ampOKS.comp
          (g := fun q : ((KsSRep × List Unit × SCtx) × ℕ) × SFrame × SCtx => (q.1.1.1, q.2.1))
          (by fun_prop)).congr fun _ => rfl)) ?_ ?_
      · exact SPChildPolyT_mk_ampSum
          (u := fun q : ((KsSRep × List Unit × SCtx) × ℕ) × SFrame × SCtx => q.1.1.1)
          (pd := fun q => q.1.1.2.1) (c := fun q => q.2.1 :: q.2.2) (by fun_prop)
          (by fun_prop) hst (by fun_prop)
      · exact SPChildPolyT_mk_bfProd
          (k := fun q : ((KsSRep × List Unit × SCtx) × ℕ) × SFrame × SCtx => q.1.2)
          (c := fun q => q.2.1 :: q.2.2) (by fun_prop) (by fun_prop)
    refine (listCases (l := fun p : (KsSRep × List Unit × SCtx) × ℕ => p.1.2.2)
      (d := fun _ => SNode.cst 0)
      (f := fun p fr c => if ampOKS (SPChildPolyT_ofKs p.1.1) fr = true then
          SNode.ampSum (SPChildPolyT_ofKs p.1.1) p.1.2.1
            (stabOf c1 cp p.1.2.1 (lamFrS fr) (p.1.1.headD ([], [], [])).2.2.length) (fr :: c)
        else SNode.bfProd p.2 (fr :: c)) (by fun_prop) (const _) hf).congr fun p => ?_
    rcases p with ⟨⟨u, pad, _ | ⟨fr, c⟩⟩, k⟩
    · rfl
    · show (if ampOKS (SPChildPolyT_ofKs u) fr = true then _ else _) = _
      have hl : hL0 (SPChildPolyT_ofKs u) = (u.headD ([], [], [])).2.2.length := by
        rcases u with _ | ⟨v, l⟩ <;> rfl
      simp only [uTreeS, SNode.child, hl]
  · -- ampSum
    exact (SPChildPolyT_mk_sigma (u := fun p : (KsSRep × List Unit × STab × SCtx) × ℕ => p.1.1)
      (pd := fun p => p.1.2.1) (t := fun p => p.1.2.2.1) (k := fun p => p.2)
      (c := fun p => p.1.2.2.2) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).congr fun p => rfl
  · -- sigma
    have hf : PolyT fun q : ((KsSRep × List Unit × STab × ℕ × SCtx) × ℕ) × SFrame × SCtx =>
        SNode.znf (SPChildPolyT_ofKs q.1.1.1.tail) q.1.1.2.1
          (ampFrameS (SPChildPolyT_ofKs q.1.1.1) q.1.1.2.2.1 q.1.1.2.2.2.1 q.2.1 q.1.2 ::
            q.2.1 :: q.2.2) :=
      SPChildPolyT_mk_znf
        (u := fun q : ((KsSRep × List Unit × STab × ℕ × SCtx) × ℕ) × SFrame × SCtx =>
          q.1.1.1.tail) (pd := fun q => q.1.1.2.1) (by fun_prop) (by fun_prop)
        (cons' ((polyT_ampFrameS.comp
          (g := fun q : ((KsSRep × List Unit × STab × ℕ × SCtx) × ℕ) × SFrame × SCtx =>
            (q.1.1.1, q.1.1.2.2.1, q.1.1.2.2.2.1, q.2.1, q.1.2)) (by fun_prop)).congr
              fun _ => rfl) (by fun_prop))
    refine (listCases (l := fun p : (KsSRep × List Unit × STab × ℕ × SCtx) × ℕ => p.1.2.2.2.2)
      (d := fun _ => SNode.cst 0)
      (f := fun p fr c => SNode.znf (SPChildPolyT_ofKs p.1.1.tail) p.1.2.1
        (ampFrameS (SPChildPolyT_ofKs p.1.1) p.1.2.2.1 p.1.2.2.2.1 fr p.2 :: fr :: c))
      (by fun_prop) (const _) hf).congr fun p => ?_
    rcases p with ⟨⟨u, pad, t, s, _ | ⟨fr, c⟩⟩, k⟩
    · rfl
    · simp only [uTreeS, SNode.child, SPChildPolyT_ofKs, List.map_tail]
  · -- bfProd
    have hf : PolyT fun q : ((ℕ × SCtx) × ℕ) × SFrame × SCtx =>
        SNode.classSum q.2.1 q.2.2 q.1.2
          (listOf q.2.1.K (q.2.1.shape.mview (fun _ => 0) 0 (fun _ => 0) q.1.1.1 q.1.2)) :=
      SPChildPolyT_mk_classSum (f := fun q : ((ℕ × SCtx) × ℕ) × SFrame × SCtx => q.2.1)
        (c := fun q => q.2.2) (A := fun q => q.1.2) (by fun_prop) (by fun_prop) (by fun_prop)
        (SPChildPolyT_classView.comp (g := fun q : ((ℕ × SCtx) × ℕ) × SFrame × SCtx =>
          (q.2.1, q.1.1.1, q.1.2)) (by fun_prop))
    refine (listCases (l := fun p : (ℕ × SCtx) × ℕ => p.1.2)
      (d := fun _ => SNode.cst 0)
      (f := fun p fr c => SNode.classSum fr c p.2
        (listOf fr.K (fr.shape.mview (fun _ => 0) 0 (fun _ => 0) p.1.1 p.2)))
      (by fun_prop) (const _) hf).congr fun p => ?_
    rcases p with ⟨⟨y, _ | ⟨fr, c⟩⟩, k⟩ <;> rfl
  · -- classSum
    exact (SPChildPolyT_mk_classProd (f := fun p : (SFrame × SCtx × ℕ × List ℕ) × ℕ => p.1.1)
      (c := fun p => p.1.2.1) (A := fun p => p.1.2.2.1) (z := fun p => p.1.2.2.2)
      (y := fun p => p.2) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)).congr fun p => rfl
  · -- classProd
    have hm : PolyT fun p : (SFrame × SCtx × ℕ × List ℕ × ℕ) × ℕ =>
        (members p.1.1.g p.1.1.piF p.1.2.2.1).getD p.2 0 :=
      getD (SPChildPolyT_members_class.comp
        (g := fun p : (SFrame × SCtx × ℕ × List ℕ × ℕ) × ℕ => (p.1.1, p.1.2.2.1))
        (by fun_prop)) (by fun_prop) (const 0)
    exact (SPChildPolyT_mk_lineSum (f := fun p : (SFrame × SCtx × ℕ × List ℕ × ℕ) × ℕ => p.1.1)
      (c := fun p => p.1.2.1) (A := fun p => (members p.1.1.g p.1.1.piF p.1.2.2.1).getD p.2 0)
      (by fun_prop) (by fun_prop) hm
      (SPChildPolyT_lineView.comp (g := fun p : (SFrame × SCtx × ℕ × List ℕ × ℕ) × ℕ =>
        (p.1.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2,
          (members p.1.1.g p.1.1.piF p.1.2.2.1).getD p.2 0))
        (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk (by fun_prop)
          (prodMk (by fun_prop) hm)))))).congr fun p => rfl
  · -- lineSum
    exact (SPChildPolyT_mk_lineProd (f := fun p : (SFrame × SCtx × ℕ × List ℕ) × ℕ => p.1.1)
      (c := fun p => p.1.2.1) (A := fun p => p.1.2.2.1) (z := fun p => p.1.2.2.2)
      (y := fun p => p.2) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)).congr fun p => rfl
  · -- lineProd
    have hm : PolyT fun p : (SFrame × SCtx × ℕ × List ℕ × ℕ) × ℕ =>
        (members p.1.1.bN p.1.1.mu p.1.2.2.1).getD p.2 0 :=
      getD (SPChildPolyT_members_line.comp
        (g := fun p : (SFrame × SCtx × ℕ × List ℕ × ℕ) × ℕ => (p.1.1, p.1.2.2.1))
        (by fun_prop)) (by fun_prop) (const 0)
    exact (polyT_vertexNodeS.comp (g := fun p : (SFrame × SCtx × ℕ × List ℕ × ℕ) × ℕ =>
      (p.1.1, p.1.2.1, (members p.1.1.bN p.1.1.mu p.1.2.2.1).getD p.2 0,
        listOf p.1.1.bN (p.1.1.baseShape.mview p.1.1.mu p.1.2.2.1 (getL p.1.2.2.2.1) p.1.2.2.2.2
          ((members p.1.1.bN p.1.1.mu p.1.2.2.1).getD p.2 0))))
      (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk hm
        (SPChildPolyT_baseView.comp (g := fun p : (SFrame × SCtx × ℕ × List ℕ × ℕ) × ℕ =>
          (p.1.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2,
            (members p.1.1.bN p.1.1.mu p.1.2.2.1).getD p.2 0))
          (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk (by fun_prop)
            (prodMk (by fun_prop) hm))))))))).congr fun p => rfl
  · -- rtSumS
    have h := ite' (c := fun p : (SData × ℕ × List ℕ) × ℕ =>
        agreeS p.1.1 p.1.2.1 (getL p.1.2.2) p.2 = true)
      (decide_eq_true (polyT_agreeS.comp (g := fun p : (SData × ℕ × List ℕ) × ℕ =>
        (p.1.1, p.1.2.1, p.1.2.2, p.2)) (by fun_prop)))
      (SPChildPolyT_mk_ev (prodMk (f := fun p : (SData × ℕ × List ℕ) × ℕ => p.1.2.1)
        (by fun_prop)
        (polyT_digitsS.comp
        (g := fun p : (SData × ℕ × List ℕ) × ℕ => (p.1.1, p.1.2.1, p.2))
        (by fun_prop))))
      (SPChildPolyT_mk_cst (const 0))
    exact h.congr fun p => rfl

end RingCSP.UnifSeg
