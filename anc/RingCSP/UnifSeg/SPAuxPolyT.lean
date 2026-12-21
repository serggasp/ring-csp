module

public import RingCSP.UnifSeg.SPFramePolyT
public import RingCSP.Unif.UPAuxPolyT
public import RingCSP.Unif.UPTabPolyT

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif RingCSPSpecUniform Groundwork Groundwork.PolyT

namespace SPAuxPolyT

open Groundwork.PolyT RingCSP.Alg.PolyTProto

private theorem SPAuxPolyT_rep : PolyT fun sd : SData => sd.rep :=
  PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)

private theorem SPAuxPolyT_tabRep : PolyT fun t : PTab => t.rep :=
  PolyT.of_wd (f := fun r : PTabRep => r) (by fun_prop) PTab.rep (fun _ => rfl) (fun _ => rfl)

private theorem SPAuxPolyT_srep : PolyT fun t : STab => t.rep :=
  PolyT.of_wd (f := fun r : STabRep => r) (by fun_prop) STab.rep (fun _ => rfl) (fun _ => rfl)

variable {α : Type} [Enc α]

private theorem SPAuxPolyT_dom {sd : α → SData} (h : PolyT sd) : PolyT fun x => (sd x).dom :=
  (fst (snd (snd (SPAuxPolyT_rep.comp h)))).congr fun _ => rfl

private theorem SPAuxPolyT_sc {sd : α → SData} (h : PolyT sd) : PolyT fun x => (sd x).sc :=
  (snd (snd (snd (SPAuxPolyT_rep.comp h)))).congr fun _ => rfl

private theorem SPAuxPolyT_scope {sd : α → SData} {c : α → ℕ} (h : PolyT sd) (hc : PolyT c) :
    PolyT fun a => (sd a).scope (c a) := by
  unfold SData.scope; exact getD (SPAuxPolyT_sc h) hc (const [])

/-- `listOf N (groupMap N K k)` for unary `N`, `K`. -/
private theorem SPAuxPolyT_groupList {N K k : α → ℕ} (hN : Unary N) (hK : Unary K) (hk : PolyT k) :
    PolyT fun x => listOf (N x) (groupMap (N x) (K x) (k x)) := by
  have hrep : PolyT fun x => List.replicate (N x) (K x) :=
    (map (f := fun x (_ : Unit) => K x) (hK.poly.comp (by fun_prop)) hN).congr fun x => by simp
  unfold listOf groupMap
  exact map (f := fun x a => mrDigit (List.replicate (N x) (K x)) (k x) a)
    (mrDigit_polyT.comp (g := fun p : α × ℕ => (List.replicate (N p.1) (K p.1), k p.1, p.2))
      (prodMk (hrep.comp (by fun_prop)) (prodMk (hk.comp (by fun_prop)) (by fun_prop))))
    (range hN)

private theorem SPAuxPolyT_pow6 {K : α → ℕ} (hK : Unary K) : Unary fun x => K x ^ 6 :=
  (((((hK.mul hK).mul hK).mul hK).mul hK).mul hK).congr fun x => by
    dsimp only; congr 1; ring

/-! #### Grid helpers (copies of Part B's private helpers) -/

private theorem SPAuxPolyT_rects {g : α → ℕ} (hg : Unary g) : PolyT fun x => rects (g x) := by
  unfold rects
  have hp : PolyT fun q : α × (ℕ × ℕ) => pairs (g q.1) := pairs_polyT (hg.comp (by fun_prop))
  exact flatMap (f := fun x p => (pairs (g x)).map fun p' => (p, p'))
    (map (f := fun (q : α × (ℕ × ℕ)) p' => (q.2, p')) (by fun_prop) hp) (pairs_polyT hg)

private theorem SPAuxPolyT_nRect {g : α → ℕ} (hg : Unary g) : Unary fun x => nRect (g x) :=
  Unary.of_length (SPAuxPolyT_rects hg)

private theorem SPAuxPolyT_tbl {T : α → List (List ℕ)} {a b : α → ℕ} (hT : PolyT T)
    (ha : PolyT a) (hb : PolyT b) : PolyT fun x => RingCSP.Alg.tbl (T x) (a x) (b x) := by
  unfold RingCSP.Alg.tbl; fun_prop

private theorem SPAuxPolyT_dcN {T : α → List (List ℕ)} {a b : α → ℕ} (hT : PolyT T)
    (ha : PolyT a) (hb : PolyT b) : PolyT fun x => dcN (RingCSP.Alg.tbl (T x)) (a x) (b x) :=
  SPAuxPolyT_tbl hT (min' ha hb) (max' ha hb)

private theorem SPAuxPolyT_rectAt {g q : α → ℕ} (hg : Unary g) (hq : PolyT q) :
    PolyT fun x => rectAt (g x) (q x) :=
  getD (SPAuxPolyT_rects hg) hq (const _)

private theorem SPAuxPolyT_cornerN_eq (g q k : ℕ) : cornerN g q k =
    if k = 0 then cellN g (rectAt g q).1.1 (rectAt g q).2.1
    else if k = 1 then cellN g (rectAt g q).1.1 (rectAt g q).2.2
    else if k = 2 then cellN g (rectAt g q).1.2 (rectAt g q).2.1
    else cellN g (rectAt g q).1.2 (rectAt g q).2.2 := by
  rcases k with _ | _ | _ | k <;> rfl

private theorem SPAuxPolyT_cornerN {g q k : α → ℕ} (hg : Unary g) (hq : PolyT q) (hk : PolyT k) :
    PolyT fun x => cornerN (g x) (q x) (k x) := by
  have hr := SPAuxPolyT_rectAt hg hq
  have hg' := hg.poly
  have c11 : PolyT fun x => cellN (g x) (rectAt (g x) (q x)).1.1 (rectAt (g x) (q x)).2.1 :=
    add (fst (snd hr)) (mul hg' (fst (fst hr)))
  have c12 : PolyT fun x => cellN (g x) (rectAt (g x) (q x)).1.1 (rectAt (g x) (q x)).2.2 :=
    add (snd (snd hr)) (mul hg' (fst (fst hr)))
  have c21 : PolyT fun x => cellN (g x) (rectAt (g x) (q x)).1.2 (rectAt (g x) (q x)).2.1 :=
    add (fst (snd hr)) (mul hg' (snd (fst hr)))
  have c22 : PolyT fun x => cellN (g x) (rectAt (g x) (q x)).1.2 (rectAt (g x) (q x)).2.2 :=
    add (snd (snd hr)) (mul hg' (snd (fst hr)))
  have h : PolyT fun x => if k x = 0 then cellN (g x) (rectAt (g x) (q x)).1.1 (rectAt (g x) (q x)).2.1
      else if k x = 1 then cellN (g x) (rectAt (g x) (q x)).1.1 (rectAt (g x) (q x)).2.2
      else if k x = 2 then cellN (g x) (rectAt (g x) (q x)).1.2 (rectAt (g x) (q x)).2.1
      else cellN (g x) (rectAt (g x) (q x)).1.2 (rectAt (g x) (q x)).2.2 :=
    ite' (decide_eq hk (const 0)) c11 (ite' (decide_eq hk (const 1)) c12
      (ite' (decide_eq hk (const 2)) c21 c22))
  exact h.congr fun x => (SPAuxPolyT_cornerN_eq _ _ _).symm

private theorem SPAuxPolyT_lkN {o : α → Bool} (ho : PolyT o) : PolyT fun x => lkN (o x) := by
  unfold lkN; exact ite' (decide_eq_true ho) (const 1) (const 2)

private theorem SPAuxPolyT_rkN {o : α → Bool} (ho : PolyT o) : PolyT fun x => rkN (o x) := by
  unfold rkN; exact ite' (decide_eq_true ho) (const 2) (const 1)

private theorem SPAuxPolyT_aligned {g a b : α → ℕ} (hg : PolyT g) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => decide (alignedN (g x) (a x) (b x)) :=
  (decide_and (decide_ne ha hb) (decide_or (decide_eq (div ha hg) (div hb hg))
    (decide_eq (mod ha hg) (mod hb hg)))).congr fun x => by
      rw [Bool.eq_iff_iff]; simp [alignedN]

private theorem SPAuxPolyT_rectOfN {g a b : α → ℕ} (hg : Unary g) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => rectOfN (g x) (a x) (b x) := by
  unfold rectOfN
  have hg' := hg.poly
  exact idxOf (prodMk (prodMk (min' (div ha hg') (div hb hg')) (max' (div ha hg') (div hb hg')))
    (prodMk (min' (mod ha hg') (mod hb hg')) (max' (mod ha hg') (mod hb hg'))))
    (SPAuxPolyT_rects hg)

private theorem SPAuxPolyT_cornerIdxN {g q a : α → ℕ} (hg : Unary g) (hq : PolyT q) (ha : PolyT a) :
    PolyT fun x => cornerIdxN (g x) (q x) (a x) := by
  unfold cornerIdxN
  have hg' := hg.poly
  have hr := SPAuxPolyT_rectAt hg hq
  exact ite' (decide_eq (div ha hg') (fst (fst hr)))
    (ite' (decide_eq (mod ha hg') (fst (snd hr))) (const 0) (const 1))
    (ite' (decide_eq (mod ha hg') (fst (snd hr))) (const 2) (const 3))

private theorem SPAuxPolyT_cellViewN {g a b : α → ℕ} {T : α → List (List ℕ)} {o : α → Bool}
    {w : α → List ℕ} (hg : Unary g) (hT : PolyT T) (ho : PolyT o) (ha : PolyT a) (hw : PolyT w)
    (hb : PolyT b) :
    PolyT fun x => cellViewN (g x) (RingCSP.Alg.tbl (T x)) (o x) (a x) (getL (w x)) (b x) := by
  unfold cellViewN getL
  have hg' := hg.poly
  have gg : PolyT fun x => g x * g x := mul hg' hg'
  have hq := SPAuxPolyT_rectOfN hg ha hb
  have hc := SPAuxPolyT_cornerIdxN hg hq ha
  have hn := (SPAuxPolyT_nRect hg).poly
  exact ite' (decide_and (decide_lt hb gg) (decide_ne hb ha))
    (mod (ite' (SPAuxPolyT_aligned hg' ha hb) (getD hw hb (const 0))
      (ite' (decide_or (decide_eq hc (const 0)) (decide_eq hc (SPAuxPolyT_lkN ho)))
        (getD hw (add gg hq) (const 0)) (getD hw (add (add gg hn) hq) (const 0))))
      (SPAuxPolyT_dcN hT ha hb)) (const 0)

/-! #### Node constructors -/

private theorem SPAuxPolyT_frRep : PolyT fun fr : SFrame => fr.rep :=
  PolyT.of_wd (f := fun r : SFrameRep => r) (by fun_prop) SFrame.rep (fun _ => rfl) (fun _ => rfl)

set_option synthInstance.maxSize 4000 in
private theorem SPAuxPolyT_mk_cst {v : α → ℤ} (hv : PolyT v) : PolyT fun x => SNode.cst (v x) :=
  PolyT.of_wd (f := fun x => (Sum.inl (v x) : SNodeRep)) (inl' hv) id (fun _ => rfl) (fun _ => rfl)

set_option synthInstance.maxSize 4000 in
private theorem SPAuxPolyT_mk_rtSumS {sd : α → SData} {c : α → ℕ} {w : α → List ℕ}
    (hsd : PolyT sd) (hc : PolyT c) (hw : PolyT w) :
    PolyT fun x => SNode.rtSumS (sd x) (c x) (w x) :=
  PolyT.of_wd (f := fun x => (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ((sd x).rep, c x, w x))))))))))))) :
      SNodeRep))
    (inr' (inr' (inr' (inr' (inr' (inr' (inr' (inr' (inr' (inr' (inr' (inr' (inr'
      (prodMk (SPAuxPolyT_rep.comp hsd) (prodMk hc hw)))))))))))))))
    id (fun _ => rfl) (fun _ => rfl)

set_option synthInstance.maxSize 4000 in
private theorem SPAuxPolyT_mk_classSum {f : α → SFrame} {c : α → SCtx} {A : α → ℕ}
    {z : α → List ℕ} (hf : PolyT f) (hc : PolyT c) (hA : PolyT A) (hz : PolyT z) :
    PolyT fun x => SNode.classSum (f x) (c x) (A x) (z x) :=
  PolyT.of_wd (f := fun x => (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inl ((f x).rep, (c x).map SFrame.rep, A x, z x)))))))))) :
      SNodeRep))
    (inr' (inr' (inr' (inr' (inr' (inr' (inr' (inr' (inr' (inl'
      (prodMk (SPAuxPolyT_frRep.comp hf)
        (prodMk (map (f := fun _ fr => fr.rep) (SPAuxPolyT_frRep.comp (by fun_prop)) hc)
          (prodMk hA hz)))))))))))))
    id (fun _ => rfl) (fun _ => rfl)

end SPAuxPolyT

/-! #### Frame case split -/

namespace SPAuxPolyT

open Groundwork.PolyT RingCSP.Alg.PolyTProto

private abbrev SPAuxPolyT_NiceF : Type :=
  (SData × List Unit × List ℕ) ⊕ (List (List ℕ) × ℕ × STab × List Unit × List ℕ)

private def SPAuxPolyT_toNiceF : SFrame → SPAuxPolyT_NiceF
  | .gen sd K pi => .inl (sd, unaryU K, pi)
  | .amp T s tab K pi => .inr (T, s, tab, unaryU K, pi)

private def SPAuxPolyT_ofNiceF : SPAuxPolyT_NiceF → SFrame
  | .inl (sd, u, pi) => .gen sd u.length pi
  | .inr (T, s, tab, u, pi) => .amp T s tab u.length pi

private theorem SPAuxPolyT_of_to (fr : SFrame) : SPAuxPolyT_ofNiceF (SPAuxPolyT_toNiceF fr) = fr := by
  cases fr <;> simp [SPAuxPolyT_toNiceF, SPAuxPolyT_ofNiceF, unaryU]

private theorem SPAuxPolyT_toV_fr (fr : SFrame) : Enc.toV fr = Enc.toV (SPAuxPolyT_toNiceF fr) := by
  cases fr <;> rfl

private theorem SPAuxPolyT_frame_ctx {γ β : Type} [Enc γ] [Enc β] (F : SFrame → γ → β)
    (hg : PolyT fun p : (SData × List Unit × List ℕ) × γ => F (.gen p.1.1 p.1.2.1.length p.1.2.2) p.2)
    (ha : PolyT fun p : (List (List ℕ) × ℕ × STab × List Unit × List ℕ) × γ =>
      F (.amp p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1.length p.1.2.2.2.2) p.2) :
    PolyT fun p : SFrame × γ => F p.1 p.2 := by
  have h : PolyT fun p : SPAuxPolyT_NiceF × γ => F (SPAuxPolyT_ofNiceF p.1) p.2 := by
    have h1 := sumElim (s := fun p : SPAuxPolyT_NiceF × γ => p.1)
      (f := fun p a => F (.gen a.1 a.2.1.length a.2.2) p.2)
      (g := fun p b => F (.amp b.1 b.2.1 b.2.2.1 b.2.2.2.1.length b.2.2.2.2) p.2) (by fun_prop)
      (hg.comp (g := fun q : (SPAuxPolyT_NiceF × γ) × (SData × List Unit × List ℕ) => (q.2, q.1.2))
        (by fun_prop))
      (ha.comp (g := fun q : (SPAuxPolyT_NiceF × γ) ×
        (List (List ℕ) × ℕ × STab × List Unit × List ℕ) => (q.2, q.1.2)) (by fun_prop))
    exact h1.congr fun p => by rcases p with ⟨(⟨sd, u, pi⟩ | ⟨T, s, tab, u, pi⟩), c⟩ <;> rfl
  exact PolyT.of_wd h (fun p => (SPAuxPolyT_toNiceF p.1, p.2))
    (fun p => by
      show TM.code (TM.V.cons _ _) = TM.code (TM.V.cons _ _)
      rw [SPAuxPolyT_toV_fr])
    (fun p => by simp only [SPAuxPolyT_of_to])

private abbrev SPAuxPolyT_AmpX : Type :=
  (List (List ℕ) × ℕ × STab × List Unit × List ℕ) × SCtx × ℕ × List ℕ

end SPAuxPolyT

open SPAuxPolyT Groundwork.PolyT RingCSP.Alg.PolyTProto

/-- **P04.** -/
theorem polyT_genFrameS : PolyT fun p : SData × List Unit × ℕ => genFrameS p.1 p.2.1.length p.2.2 := by
  have hK : Unary fun p : SData × List Unit × ℕ => p.2.1.length := Unary.of_length (by fun_prop)
  have h : PolyT fun p : SData × List Unit × ℕ => (genFrameS p.1 p.2.1.length p.2.2).rep :=
    inl' (prodMk (SPAuxPolyT_rep.comp (by fun_prop)) (prodMk hK
      (SPAuxPolyT_groupList (SPAuxPolyT_pow6 hK) hK (by fun_prop))))
  exact PolyT.of_wd h id (fun _ => rfl) (fun _ => rfl)

theorem polyT_ampFrameS : PolyT fun p : List (List Unit × List Unit × List Unit) × STab × ℕ × SFrame × ℕ =>
    ampFrameS (p.1.map fun q => (q.1.length, q.2.1.length, q.2.2.length)) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have hK : Unary fun p : List (List Unit × List Unit × List Unit) × STab × ℕ × SFrame × ℕ =>
      hK (p.1.map fun q => (q.1.length, q.2.1.length, q.2.2.length)) :=
    (Unary.of_length (w := fun p : List (List Unit × List Unit × List Unit) × STab × ℕ × SFrame × ℕ =>
      (p.1.headD ([], [], [])).1) (by fun_prop)).congr fun p => by
        rcases p with ⟨_ | ⟨u, l⟩, _⟩ <;> rfl
  have hg : Unary fun p : List (List Unit × List Unit × List Unit) × STab × ℕ × SFrame × ℕ =>
      hG (p.1.map fun q => (q.1.length, q.2.1.length, q.2.2.length)) :=
    (Unary.of_length (w := fun p : List (List Unit × List Unit × List Unit) × STab × ℕ × SFrame × ℕ =>
      (p.1.headD ([], [], [])).2.1) (by fun_prop)).congr fun p => by
        rcases p with ⟨_ | ⟨u, l⟩, _⟩ <;> rfl
  have hfK : Unary fun p : SFrame × ℕ => p.1.K := unary_frameS_K.comp (by fun_prop)
  have hd : PolyT fun q : (SFrame × ℕ) × ℕ => q.1.1.d q.1.2 q.2 :=
    polyT_frameS_d.comp (g := fun q : (SFrame × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) (by fun_prop)
  have htab : PolyT fun fr : SFrame => tableOf fr.K fr.d := by
    unfold tableOf
    exact map (f := fun fr a => (List.range fr.K).map (fr.d a))
      (map (f := fun (p : SFrame × ℕ) b => p.1.d p.2 b) hd (range hfK)) (range unary_frameS_K)
  have h : PolyT fun p : List (List Unit × List Unit × List Unit) × STab × ℕ × SFrame × ℕ =>
      (ampFrameS (p.1.map fun q => (q.1.length, q.2.1.length, q.2.2.length)) p.2.1 p.2.2.1
        p.2.2.2.1 p.2.2.2.2).rep :=
    inr' (prodMk (htab.comp (by fun_prop)) (prodMk (by fun_prop)
      (prodMk (SPAuxPolyT_srep.comp (by fun_prop)) (prodMk hK
        (SPAuxPolyT_groupList hg hK (by fun_prop))))))
  exact PolyT.of_wd h id (fun _ => rfl) (fun _ => rfl)

theorem polyT_ampOKS : PolyT fun p : List (List Unit × List Unit × List Unit) × SFrame => ampOKS (p.1.map fun q => (q.1.length, q.2.1.length, q.2.2.length)) p.2 := by
  have hK : Unary fun q : (List (List Unit × List Unit × List Unit) × SFrame) ×
      (List Unit × List Unit × List Unit) × List (List Unit × List Unit × List Unit) => q.1.2.K :=
    unary_frameS_K.comp (by fun_prop)
  have hd : PolyT fun r : ((List (List Unit × List Unit × List Unit) × SFrame) ×
      (List Unit × List Unit × List Unit) × List (List Unit × List Unit × List Unit)) × ℕ × ℕ =>
      r.1.1.2.d r.2.1 r.2.2 :=
    polyT_frameS_d.comp (g := fun r : ((List (List Unit × List Unit × List Unit) × SFrame) ×
      (List Unit × List Unit × List Unit) × List (List Unit × List Unit × List Unit)) × ℕ × ℕ =>
      (r.1.1.2, r.2)) (by fun_prop)
  have hf : PolyT fun q : (List (List Unit × List Unit × List Unit) × SFrame) ×
      (List Unit × List Unit × List Unit) × List (List Unit × List Unit × List Unit) =>
      decide (1 ≤ q.2.1.1.length) && decide (1 ≤ q.2.1.2.1.length) &&
        decide (q.1.2.K = q.2.1.2.1.length * q.2.1.2.1.length) &&
        (pairs q.1.2.K).all fun e => decide (0 < q.1.2.d e.1 e.2) :=
    and' (and' (and' (decide_le (const 1) (by fun_prop)) (decide_le (const 1) (by fun_prop)))
      (decide_eq hK.poly (mul (by fun_prop) (by fun_prop))))
      (all (f := fun q (e : ℕ × ℕ) => decide (0 < q.1.2.d e.1 e.2)) (decide_lt (const 0) hd)
        (pairs_polyT hK))
  have h := listCases (l := fun p : List (List Unit × List Unit × List Unit) × SFrame => p.1)
    (d := fun _ => false)
    (f := fun p u _ => decide (1 ≤ u.1.length) && decide (1 ≤ u.2.1.length) &&
        decide (p.2.K = u.2.1.length * u.2.1.length) &&
        (pairs p.2.K).all fun e => decide (0 < p.2.d e.1 e.2)) (by fun_prop) (const false) hf
  exact h.congr fun p => by rcases p with ⟨_ | ⟨⟨u1, u2, u3⟩, ks⟩, fr⟩ <;> rfl

theorem polyT_vertexNodeS :
    PolyT fun p : SFrame × SCtx × ℕ × List ℕ => SNode.vertexNode p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have horacle : PolyT fun p : SCtx × ℕ × List ℕ => SNode.oracleNode p.1 p.2.1 p.2.2 :=
    (listCases (l := fun p : SCtx × ℕ × List ℕ => p.1) (d := fun _ => SNode.cst 0)
      (f := fun p fr c => SNode.classSum fr c p.2.1 p.2.2) (by fun_prop)
      (SPAuxPolyT_mk_cst (const 0))
      (SPAuxPolyT_mk_classSum (f := fun q : (SCtx × ℕ × List ℕ) × SFrame × SCtx => q.2.1)
        (c := fun q => q.2.2) (A := fun q => q.1.2.1) (z := fun q => q.1.2.2) (by fun_prop)
        (by fun_prop) (by fun_prop) (by fun_prop))).congr fun p => by
      rcases p with ⟨_ | ⟨fr, c⟩, A, z⟩ <;> rfl
  refine SPAuxPolyT_frame_ctx (fun fr (c : SCtx × ℕ × List ℕ) => SNode.vertexNode fr c.1 c.2.1 c.2.2)
    ?_ ?_
  · exact (SPAuxPolyT_mk_rtSumS
      (sd := fun p : (SData × List Unit × List ℕ) × SCtx × ℕ × List ℕ => p.1.1)
      (c := fun p => p.2.2.1) (w := fun p => p.2.2.2) (by fun_prop) (by fun_prop)
      (by fun_prop)).congr fun _ => rfl
  · have hg : Unary fun p : SPAuxPolyT_AmpX => p.1.2.2.2.2.length := Unary.of_length (by fun_prop)
    have hgg : PolyT fun p : SPAuxPolyT_AmpX => p.1.2.2.2.2.length * p.1.2.2.2.2.length := (hg.mul hg).poly
    have hnr : PolyT fun p : SPAuxPolyT_AmpX => nRect p.1.2.2.2.2.length := (SPAuxPolyT_nRect hg).poly
    have hoU : PolyT fun p : SPAuxPolyT_AmpX => oS' p.1.2.2.1 p.1.2.2.2.2.length p.1.2.1 :=
      (polyT_oS'.comp (g := fun p : SPAuxPolyT_AmpX =>
        (p.1.2.2.1, List.replicate p.1.2.2.2.2.length (), p.1.2.1))
        (prodMk (by fun_prop) (prodMk hg (by fun_prop)))).congr fun p => by
          simp only [List.length_replicate]
    have hcell : PolyT fun p : SPAuxPolyT_AmpX =>
        listOf (p.1.2.2.2.2.length * p.1.2.2.2.2.length)
          (cellViewN p.1.2.2.2.2.length (RingCSP.Alg.tbl p.1.1)
            (oS' p.1.2.2.1 p.1.2.2.2.2.length p.1.2.1) p.2.2.1 (getL p.2.2.2)) :=
      map (f := fun (p : SPAuxPolyT_AmpX) b => cellViewN p.1.2.2.2.2.length (RingCSP.Alg.tbl p.1.1)
            (oS' p.1.2.2.1 p.1.2.2.2.2.length p.1.2.1) p.2.2.1 (getL p.2.2.2) b)
        (SPAuxPolyT_cellViewN (g := fun q : SPAuxPolyT_AmpX × ℕ => q.1.1.2.2.2.2.length) (T := fun q => q.1.1.1)
          (o := fun q => oS' q.1.1.2.2.1 q.1.1.2.2.2.2.length q.1.1.2.1)
          (a := fun q => q.1.2.2.1) (w := fun q => q.1.2.2.2) (b := fun q => q.2)
          (hg.comp (by fun_prop)) (by fun_prop) (hoU.comp (by fun_prop)) (by fun_prop)
          (by fun_prop) (by fun_prop))
        (range (hg.mul hg))
    have hor : PolyT fun p : SPAuxPolyT_AmpX => SNode.oracleNode p.2.1 p.2.2.1
        (listOf (p.1.2.2.2.2.length * p.1.2.2.2.2.length)
          (cellViewN p.1.2.2.2.2.length (RingCSP.Alg.tbl p.1.1)
            (oS' p.1.2.2.1 p.1.2.2.2.2.length p.1.2.1) p.2.2.1 (getL p.2.2.2))) :=
      horacle.comp (prodMk (by fun_prop) (prodMk (by fun_prop) hcell))
    -- `w` read at a position
    have hw : ∀ {i : SPAuxPolyT_AmpX → ℕ}, PolyT i → PolyT fun p : SPAuxPolyT_AmpX => getL p.2.2.2 (i p) := fun hi => by
      unfold getL; exact getD (by fun_prop) hi (const 0)
    have hq1 : PolyT fun p : SPAuxPolyT_AmpX => p.2.2.1 - p.1.2.2.2.2.length * p.1.2.2.2.2.length :=
      sub (by fun_prop) hgg
    have hq2 : PolyT fun p : SPAuxPolyT_AmpX =>
        p.2.2.1 - p.1.2.2.2.2.length * p.1.2.2.2.2.length - nRect p.1.2.2.2.2.length :=
      sub hq1 hnr
    have hL : PolyT fun p : SPAuxPolyT_AmpX => SNode.cst (SNode.ampLS p.1.1 p.1.2.2.1 p.1.2.1
        p.1.2.2.2.2.length (p.2.2.1 - p.1.2.2.2.2.length * p.1.2.2.2.2.length) (getL p.2.2.2)) := by
      refine SPAuxPolyT_mk_cst ((polyT_LfS'.comp (g := fun p : SPAuxPolyT_AmpX =>
        ((p.1.1, p.1.2.2.1, List.replicate p.1.2.2.2.2.length (), p.1.2.1),
          p.2.2.1 - p.1.2.2.2.2.length * p.1.2.2.2.2.length,
          getL p.2.2.2 (cornerN p.1.2.2.2.2.length
            (p.2.2.1 - p.1.2.2.2.2.length * p.1.2.2.2.2.length) 0),
          getL p.2.2.2 (cornerN p.1.2.2.2.2.length
            (p.2.2.1 - p.1.2.2.2.2.length * p.1.2.2.2.2.length)
            (lkN (oS' p.1.2.2.1 p.1.2.2.2.2.length p.1.2.1))),
          getL p.2.2.2 (p.1.2.2.2.2.length * p.1.2.2.2.2.length + nRect p.1.2.2.2.2.length +
            (p.2.2.1 - p.1.2.2.2.2.length * p.1.2.2.2.2.length))))
        (prodMk (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk hg (by fun_prop))))
          (prodMk hq1 (prodMk (hw (SPAuxPolyT_cornerN hg hq1 (const 0)))
            (prodMk (hw (SPAuxPolyT_cornerN hg hq1 (SPAuxPolyT_lkN hoU)))
              (hw (add (add hgg hnr) hq1))))))).congr fun p => ?_)
      simp only [List.length_replicate, SNode.ampLS]
    have hR : PolyT fun p : SPAuxPolyT_AmpX => SNode.cst (SNode.ampRS p.1.1 p.1.2.2.1 p.1.2.1
        p.1.2.2.2.2.length
        (p.2.2.1 - p.1.2.2.2.2.length * p.1.2.2.2.2.length - nRect p.1.2.2.2.2.length)
        (getL p.2.2.2)) := by
      refine SPAuxPolyT_mk_cst ((polyT_RfS'.comp (g := fun p : SPAuxPolyT_AmpX =>
        ((p.1.1, p.1.2.2.1, List.replicate p.1.2.2.2.2.length (), p.1.2.1),
          p.2.2.1 - p.1.2.2.2.2.length * p.1.2.2.2.2.length - nRect p.1.2.2.2.2.length,
          getL p.2.2.2 (cornerN p.1.2.2.2.2.length
            (p.2.2.1 - p.1.2.2.2.2.length * p.1.2.2.2.2.length - nRect p.1.2.2.2.2.length)
            (rkN (oS' p.1.2.2.1 p.1.2.2.2.2.length p.1.2.1))),
          getL p.2.2.2 (cornerN p.1.2.2.2.2.length
            (p.2.2.1 - p.1.2.2.2.2.length * p.1.2.2.2.2.length - nRect p.1.2.2.2.2.length) 3),
          getL p.2.2.2 (p.1.2.2.2.2.length * p.1.2.2.2.2.length +
            (p.2.2.1 - p.1.2.2.2.2.length * p.1.2.2.2.2.length - nRect p.1.2.2.2.2.length))))
        (prodMk (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk hg (by fun_prop))))
          (prodMk hq2 (prodMk (hw (SPAuxPolyT_cornerN hg hq2 (SPAuxPolyT_rkN hoU)))
            (prodMk (hw (SPAuxPolyT_cornerN hg hq2 (const 3)))
              (hw (add hgg hq2))))))).congr fun p => ?_)
      simp only [List.length_replicate, SNode.ampRS]
    have h := ite' (decide_lt (f := fun p : SPAuxPolyT_AmpX => p.2.2.1) (by fun_prop) hgg) hor
      (ite' (decide_lt (f := fun p : SPAuxPolyT_AmpX => p.2.2.1) (by fun_prop) (add hgg hnr)) hL hR)
    exact h.congr fun _ => rfl

theorem polyT_bfQueryS : PolyT fun p : SData × ℕ × ℕ => SNode.bfQuery p.1 p.2.1 p.2.2 := by
  unfold SNode.bfQuery SNode.bfVal
  have hd : PolyT fun q : (SData × ℕ × ℕ) × ℕ => mrDigit q.1.1.dom q.1.2.1 q.2 :=
    mrDigit_polyT.comp (g := fun q : (SData × ℕ × ℕ) × ℕ => (q.1.1.dom, q.1.2.1, q.2))
      (prodMk (SPAuxPolyT_dom (by fun_prop)) (by fun_prop))
  exact prodMk (by fun_prop) (map (f := fun (p : SData × ℕ × ℕ) x => mrDigit p.1.dom p.2.1 x) hd
    (SPAuxPolyT_scope (by fun_prop) (by fun_prop)))

theorem polyT_stabOf (c1 cp : ℕ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    PolyT fun p : List Unit × List Unit × List Unit =>
      stabOf c1 cp p.1 p.2.1.length p.2.2.length := by
  have hpad : PolyT fun p : List Unit × List Unit × List Unit => p.1 := by fun_prop
  have hl : Unary fun p : List Unit × List Unit × List Unit => p.2.1.length :=
    Unary.of_length (by fun_prop)
  have hl0 : Unary fun p : List Unit × List Unit × List Unit => p.2.2.length :=
    Unary.of_length (by fun_prop)
  have hmu : Unary fun p : List Unit × List Unit × List Unit =>
      segLen p.2.1.length p.2.2.length := by
    refine Unary.of_le (hl.add (Unary.const 1)) ?_ ?_
    · unfold segLen; exact max' (const 1) (min' hl.poly hl0.poly)
    · intro p; unfold segLen; omega
  have hw : PolyT fun p : List Unit × List Unit × List Unit =>
      p.2.1.length - (nSeg p.2.1.length (segLen p.2.1.length p.2.2.length) - 1) *
        segLen p.2.1.length p.2.2.length := by
    unfold nSeg
    exact sub hl.poly (mul (sub (max' (const 1) (div (sub (add hl.poly hmu.poly) (const 1))
      hmu.poly)) (const 1)) hmu.poly)
  have htM : PolyT fun p : List Unit × List Unit × List Unit =>
      tabG c1 cp p.1 (segLen p.2.1.length p.2.2.length) :=
    (htab.comp (prodMk hpad hmu.poly)).congr fun _ => rfl
  have htL : PolyT fun p : List Unit × List Unit × List Unit =>
      tabG c1 cp p.1 (p.2.1.length - (nSeg p.2.1.length (segLen p.2.1.length p.2.2.length) - 1) *
        segLen p.2.1.length p.2.2.length) :=
    (htab.comp (prodMk hpad hw)).congr fun _ => rfl
  have h : PolyT fun p : List Unit × List Unit × List Unit =>
      (stabOf c1 cp p.1 p.2.1.length p.2.2.length).rep :=
    prodMk hl (prodMk hmu (prodMk (SPAuxPolyT_tabRep.comp htM) (SPAuxPolyT_tabRep.comp htL)))
  exact PolyT.of_wd h id (fun _ => rfl) (fun _ => rfl)

end RingCSP.UnifSeg
