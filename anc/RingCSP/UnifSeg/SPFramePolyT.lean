module

public import RingCSP.UnifSeg.SPAmpPolyT
public import RingCSP.Unif.UPFramePolyT

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif RingCSPSpecUniform Groundwork Groundwork.PolyT

namespace SPFramePolyT

open Groundwork.PolyT RingCSP.Alg.PolyTProto

/-- A frame with its table/shape data as values (same encoding as `SFrameRep`). -/
private abbrev SPFramePolyT_Alt : Type :=
  (SData × List Unit × List ℕ) ⊕ (List (List ℕ) × ℕ × STab × List Unit × List ℕ)

private def SPFramePolyT_toAlt : SFrame → SPFramePolyT_Alt
  | .gen sd K pi => .inl (sd, unaryU K, pi)
  | .amp T s tab K pi => .inr (T, s, tab, unaryU K, pi)

private def SPFramePolyT_ofAlt : SPFramePolyT_Alt → SFrame
  | .inl (sd, u, pi) => .gen sd u.length pi
  | .inr (T, s, tab, u, pi) => .amp T s tab u.length pi

private theorem SPFramePolyT_ofAlt_toAlt (fr : SFrame) :
    SPFramePolyT_ofAlt (SPFramePolyT_toAlt fr) = fr := by
  cases fr <;> simp [SPFramePolyT_toAlt, SPFramePolyT_ofAlt, unaryU]

private theorem SPFramePolyT_frame_ctx {γ β : Type} [Enc γ] [Enc β] (F : SFrame → γ → β)
    (hg : PolyT fun p : (SData × List Unit × List ℕ) × γ =>
      F (.gen p.1.1 p.1.2.1.length p.1.2.2) p.2)
    (ha : PolyT fun p : (List (List ℕ) × ℕ × STab × List Unit × List ℕ) × γ =>
      F (.amp p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1.length p.1.2.2.2.2) p.2) :
    PolyT fun p : SFrame × γ => F p.1 p.2 := by
  have h : PolyT fun p : SPFramePolyT_Alt × γ => F (SPFramePolyT_ofAlt p.1) p.2 := by
    have h1 := sumElim (s := fun p : SPFramePolyT_Alt × γ => p.1)
      (f := fun p a => F (.gen a.1 a.2.1.length a.2.2) p.2)
      (g := fun p b => F (.amp b.1 b.2.1 b.2.2.1 b.2.2.2.1.length b.2.2.2.2) p.2) (by fun_prop)
      (hg.comp (g := fun q : (SPFramePolyT_Alt × γ) × (SData × List Unit × List ℕ) =>
        (q.2, q.1.2)) (by fun_prop))
      (ha.comp (g := fun q : (SPFramePolyT_Alt × γ) ×
        (List (List ℕ) × ℕ × STab × List Unit × List ℕ) => (q.2, q.1.2)) (by fun_prop))
    exact h1.congr fun p => by rcases p with ⟨(⟨sd, u, pi⟩ | ⟨T, s, tab, u, pi⟩), c⟩ <;> rfl
  exact PolyT.of_wd h (fun p => (SPFramePolyT_toAlt p.1, p.2))
    (fun p => by rcases p with ⟨(_ | _), c⟩ <;> rfl)
    (fun p => by simp [SPFramePolyT_ofAlt_toAlt])

private theorem SPFramePolyT_frame_fun {β : Type} [Enc β] (F : SFrame → β)
    (hg : PolyT fun p : SData × List Unit × List ℕ => F (.gen p.1 p.2.1.length p.2.2))
    (ha : PolyT fun p : List (List ℕ) × ℕ × STab × List Unit × List ℕ =>
      F (.amp p.1 p.2.1 p.2.2.1 p.2.2.2.1.length p.2.2.2.2)) :
    PolyT F := by
  have h := SPFramePolyT_frame_ctx (γ := Unit) (fun fr _ => F fr)
    (hg.comp (g := fun p : (SData × List Unit × List ℕ) × Unit => p.1) (by fun_prop))
    (ha.comp (g := fun p : (List (List ℕ) × ℕ × STab × List Unit × List ℕ) × Unit => p.1)
      (by fun_prop))
  exact h.comp (g := fun fr : SFrame => (fr, ())) (by fun_prop)

section generic

variable {α : Type} [Enc α]

private theorem SPFramePolyT_uL {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).map fun _ => () :=
  map (f := fun _ (_ : ℕ) => ()) (by fun_prop) hl

private theorem SPFramePolyT_foldlMax {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).foldl max 0 := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  refine foldl_add (g := fun _ c e => max c e) hl (by fun_prop) (by fun_prop) ⟨b, hb, ?_⟩
  intro x c e he
  have := hfb x e he
  rcases max_cases c e with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h] <;> omega

private theorem SPFramePolyT_foldrMax {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).foldr max 0 := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  refine foldr_add (g := fun _ e c => max e c) hl (by fun_prop) (by fun_prop) ⟨b, hb, ?_⟩
  intro x c e he
  have := hfb x e he
  rcases max_cases e c with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h] <;> omega

private theorem SPFramePolyT_edgesOver {N : α → ℕ} {μ : α → ℕ → ℕ} {A B : α → ℕ} (hN : Unary N)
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

private theorem SPFramePolyT_cdProd {N : α → ℕ} {d : α → ℕ → ℕ → ℕ} {μ : α → ℕ → ℕ} {A B : α → ℕ}
    (hN : Unary N) (hd : PolyT fun p : α × ℕ × ℕ => d p.1 p.2.1 p.2.2)
    (hμ : PolyT fun p : α × ℕ => μ p.1 p.2) (hA : PolyT A) (hB : PolyT B) :
    PolyT fun x => (shapeCG (N x) (d x)).cdProd (μ x) (A x) (B x) :=
  (prodN (map (f := fun x (e : ℕ × ℕ) => d x e.1 e.2) hd
    (SPFramePolyT_edgesOver hN hμ hA hB))).congr fun _ => rfl

private theorem SPFramePolyT_classPairProd {N : α → ℕ} {d : α → ℕ → ℕ → ℕ} {π : α → ℕ → ℕ}
    {A A' : α → ℕ}
    (hN : Unary N) (hd : PolyT fun p : α × ℕ × ℕ => d p.1 p.2.1 p.2.2)
    (hπ : PolyT fun p : α × ℕ => π p.1 p.2) (hA : PolyT A) (hA' : PolyT A') :
    PolyT fun x => classPairProd (N x) (d x) (π x) (A x) (A' x) := by
  unfold classPairProd
  have hN' : Unary fun p : α × ℕ => N p.1 := hN.comp (by fun_prop)
  have hπa : PolyT fun q : (α × ℕ) × ℕ => π q.1.1 q.1.2 :=
    hπ.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2)) (by fun_prop)
  have hπb : PolyT fun q : (α × ℕ) × ℕ => π q.1.1 q.2 :=
    hπ.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop)
  have hAq : PolyT fun q : (α × ℕ) × ℕ => A q.1.1 := hA.comp (by fun_prop)
  have hA'q : PolyT fun q : (α × ℕ) × ℕ => A' q.1.1 := hA'.comp (by fun_prop)
  have hdq : PolyT fun q : (α × ℕ) × ℕ => d q.1.1 (min q.1.2 q.2) (max q.1.2 q.2) :=
    hd.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, min q.1.2 q.2, max q.1.2 q.2)) (by fun_prop)
  have hin : PolyT fun q : (α × ℕ) × ℕ =>
      if q.1.2 ≠ q.2 ∧ π q.1.1 q.1.2 = A q.1.1 ∧ π q.1.1 q.2 = A' q.1.1 then
        some (d q.1.1 (min q.1.2 q.2) (max q.1.2 q.2)) else none :=
    ite' (decide_and (decide_ne (by fun_prop) (by fun_prop))
      (decide_and (decide_eq hπa hAq) (decide_eq hπb hA'q))) (some' hdq) (const none)
  have hfm : PolyT fun p : α × ℕ => (List.range (N p.1)).filterMap fun b =>
      if p.2 ≠ b ∧ π p.1 p.2 = A p.1 ∧ π p.1 b = A' p.1 then
        some (d p.1 (min p.2 b) (max p.2 b)) else none :=
    filterMap (f := fun p b => if p.2 ≠ b ∧ π p.1 p.2 = A p.1 ∧ π p.1 b = A' p.1 then
        some (d p.1 (min p.2 b) (max p.2 b)) else none) hin (range hN')
  exact prodN (flatMap hfm (range hN))

private theorem SPFramePolyT_groupScore {N K : α → ℕ} {d : α → ℕ → ℕ → ℕ} {π : α → ℕ → ℕ}
    (hN : Unary N) (hK : Unary K) (hd : PolyT fun p : α × ℕ × ℕ => d p.1 p.2.1 p.2.2)
    (hπ : PolyT fun p : α × ℕ => π p.1 p.2) :
    PolyT fun x => groupScore (N x) (d x) (K x) (π x) := by
  unfold groupScore
  have hK' : Unary fun p : α × ℕ => K p.1 := hK.comp (by fun_prop)
  have hc : PolyT fun q : (α × ℕ) × ℕ =>
      classPairProd (N q.1.1) (d q.1.1) (π q.1.1) q.1.2 q.2 :=
    SPFramePolyT_classPairProd (hN.comp (by fun_prop))
      (hd.comp (g := fun r : ((α × ℕ) × ℕ) × ℕ × ℕ => (r.1.1.1, r.2)) (by fun_prop))
      (hπ.comp (g := fun r : ((α × ℕ) × ℕ) × ℕ => (r.1.1.1, r.2)) (by fun_prop))
      (by fun_prop) (by fun_prop)
  exact SPFramePolyT_foldlMax (flatMap (map hc (range hK')) (range hK))

private theorem SPFramePolyT_rects {g : α → ℕ} (hg : Unary g) : PolyT fun x => rects (g x) := by
  unfold rects
  have hp : PolyT fun q : α × (ℕ × ℕ) => pairs (g q.1) := pairs_polyT (hg.comp (by fun_prop))
  exact flatMap (f := fun x p => (pairs (g x)).map fun p' => (p, p'))
    (map (f := fun (q : α × (ℕ × ℕ)) p' => (q.2, p')) (by fun_prop) hp) (pairs_polyT hg)

private theorem SPFramePolyT_unary_nRect {g : α → ℕ} (hg : Unary g) : Unary fun x => nRect (g x) :=
  Unary.of_length (SPFramePolyT_rects hg)

private theorem SPFramePolyT_tbl {T : α → List (List ℕ)} {a b : α → ℕ} (hT : PolyT T) (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => RingCSP.Alg.tbl (T x) (a x) (b x) := by
  unfold RingCSP.Alg.tbl; fun_prop

private theorem SPFramePolyT_dcN {T : α → List (List ℕ)} {a b : α → ℕ} (hT : PolyT T) (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => dcN (RingCSP.Alg.tbl (T x)) (a x) (b x) :=
  SPFramePolyT_tbl hT (min' ha hb) (max' ha hb)

private theorem SPFramePolyT_rectAt {g q : α → ℕ} (hg : Unary g) (hq : PolyT q) :
    PolyT fun x => rectAt (g x) (q x) :=
  getD (SPFramePolyT_rects hg) hq (const _)

private theorem SPFramePolyT_cornerN_eq (g q k : ℕ) : cornerN g q k =
    if k = 0 then cellN g (rectAt g q).1.1 (rectAt g q).2.1
    else if k = 1 then cellN g (rectAt g q).1.1 (rectAt g q).2.2
    else if k = 2 then cellN g (rectAt g q).1.2 (rectAt g q).2.1
    else cellN g (rectAt g q).1.2 (rectAt g q).2.2 := by
  rcases k with _ | _ | _ | k <;> rfl

private theorem SPFramePolyT_cornerN {g q k : α → ℕ} (hg : Unary g) (hq : PolyT q) (hk : PolyT k) :
    PolyT fun x => cornerN (g x) (q x) (k x) := by
  have hr := SPFramePolyT_rectAt hg hq
  have hg' := hg.poly
  have c11 : PolyT fun x => cellN (g x) (rectAt (g x) (q x)).1.1 (rectAt (g x) (q x)).2.1 :=
    add (fst (snd hr)) (mul hg' (fst (fst hr)))
  have c12 : PolyT fun x => cellN (g x) (rectAt (g x) (q x)).1.1 (rectAt (g x) (q x)).2.2 :=
    add (snd (snd hr)) (mul hg' (fst (fst hr)))
  have c21 : PolyT fun x => cellN (g x) (rectAt (g x) (q x)).1.2 (rectAt (g x) (q x)).2.1 :=
    add (fst (snd hr)) (mul hg' (snd (fst hr)))
  have c22 : PolyT fun x => cellN (g x) (rectAt (g x) (q x)).1.2 (rectAt (g x) (q x)).2.2 :=
    add (snd (snd hr)) (mul hg' (snd (fst hr)))
  have h : PolyT fun x =>
      if k x = 0 then cellN (g x) (rectAt (g x) (q x)).1.1 (rectAt (g x) (q x)).2.1
      else if k x = 1 then cellN (g x) (rectAt (g x) (q x)).1.1 (rectAt (g x) (q x)).2.2
      else if k x = 2 then cellN (g x) (rectAt (g x) (q x)).1.2 (rectAt (g x) (q x)).2.1
      else cellN (g x) (rectAt (g x) (q x)).1.2 (rectAt (g x) (q x)).2.2 :=
    ite' (decide_eq hk (const 0)) c11 (ite' (decide_eq hk (const 1)) c12
      (ite' (decide_eq hk (const 2)) c21 c22))
  exact h.congr fun x => (SPFramePolyT_cornerN_eq _ _ _).symm

private theorem SPFramePolyT_lkN {o : α → Bool} (ho : PolyT o) : PolyT fun x => lkN (o x) := by
  unfold lkN; exact ite' (decide_eq_true ho) (const 1) (const 2)

private theorem SPFramePolyT_rkN {o : α → Bool} (ho : PolyT o) : PolyT fun x => rkN (o x) := by
  unfold rkN; exact ite' (decide_eq_true ho) (const 2) (const 1)

private theorem SPFramePolyT_d1N {g q : α → ℕ} {T : α → List (List ℕ)} (hg : Unary g) (hT : PolyT T)
    (hq : PolyT q) : PolyT fun x => d1N (g x) (RingCSP.Alg.tbl (T x)) (q x) :=
  SPFramePolyT_dcN hT (SPFramePolyT_cornerN hg hq (const 0)) (SPFramePolyT_cornerN hg hq (const 3))

private theorem SPFramePolyT_d2N {g q : α → ℕ} {T : α → List (List ℕ)} (hg : Unary g) (hT : PolyT T)
    (hq : PolyT q) : PolyT fun x => d2N (g x) (RingCSP.Alg.tbl (T x)) (q x) :=
  SPFramePolyT_dcN hT (SPFramePolyT_cornerN hg hq (const 1)) (SPFramePolyT_cornerN hg hq (const 2))

private theorem SPFramePolyT_cellLN {g q a : α → ℕ} {T : α → List (List ℕ)} {o : α → Bool}
    (hg : Unary g) (hT : PolyT T) (ho : PolyT o) (hq : PolyT q) (ha : PolyT a) :
    PolyT fun x => cellLN (g x) (RingCSP.Alg.tbl (T x)) (o x) (q x) (a x) := by
  unfold cellLN
  exact ite' (decide_eq ha (SPFramePolyT_cornerN hg hq (const 0))) (SPFramePolyT_d1N hg hT hq)
    (ite' (decide_eq ha (SPFramePolyT_cornerN hg hq (SPFramePolyT_lkN ho)))
      (SPFramePolyT_d2N hg hT hq) (const 1))

private theorem SPFramePolyT_cellRN {g q a : α → ℕ} {T : α → List (List ℕ)} {o : α → Bool}
    (hg : Unary g) (hT : PolyT T) (ho : PolyT o) (hq : PolyT q) (ha : PolyT a) :
    PolyT fun x => cellRN (g x) (RingCSP.Alg.tbl (T x)) (o x) (q x) (a x) := by
  unfold cellRN
  exact ite' (decide_eq ha (SPFramePolyT_cornerN hg hq (const 3))) (SPFramePolyT_d1N hg hT hq)
    (ite' (decide_eq ha (SPFramePolyT_cornerN hg hq (SPFramePolyT_rkN ho)))
      (SPFramePolyT_d2N hg hT hq) (const 1))

private theorem SPFramePolyT_aligned {g a b : α → ℕ} (hg : PolyT g) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => decide (alignedN (g x) (a x) (b x)) :=
  (decide_and (decide_ne ha hb) (decide_or (decide_eq (div ha hg) (div hb hg))
    (decide_eq (mod ha hg) (mod hb hg)))).congr fun x => by
      rw [Bool.eq_iff_iff]; simp [alignedN]

private theorem SPFramePolyT_xszN {g u v : α → ℕ} {T : α → List (List ℕ)} {o : α → Bool}
    {r : α → ℕ → ℕ}
    (hg : Unary g) (hT : PolyT T) (ho : PolyT o) (hr : PolyT fun p : α × ℕ => r p.1 p.2)
    (hu : PolyT u) (hv : PolyT v) :
    PolyT fun x => xszN (g x) (RingCSP.Alg.tbl (T x)) (o x) (r x) (u x) (v x) := by
  unfold xszN
  have hg' := hg.poly
  have hn := (SPFramePolyT_unary_nRect hg).poly
  have gg : PolyT fun x => g x * g x := mul hg' hg'
  have ggn : PolyT fun x => g x * g x + nRect (g x) := add gg hn
  have hru : PolyT fun x => r x (u x - g x * g x) :=
    hr.comp (g := fun x => (x, u x - g x * g x)) (prodMk id' (sub hu gg))
  have hrv : PolyT fun x => r x (v x - g x * g x) :=
    hr.comp (g := fun x => (x, v x - g x * g x)) (prodMk id' (sub hv gg))
  refine ite' (decide_lt hu gg) (ite' (decide_lt hv gg)
      (ite' (SPFramePolyT_aligned hg' hu hv) (SPFramePolyT_dcN hT hu hv) (const 1))
      (ite' (decide_lt hv ggn) (SPFramePolyT_cellLN hg hT ho (sub hv gg) hu)
        (SPFramePolyT_cellRN hg hT ho (sub (sub hv gg) hn) hu))) ?_
  refine ite' (decide_lt hu ggn) (ite' (decide_lt hv gg)
      (SPFramePolyT_cellLN hg hT ho (sub hu gg) hv)
      (ite' (decide_lt hv ggn) (const 1)
        (ite' (decide_eq (sub hu gg) (sub (sub hv gg) hn)) hru (const 1)))) ?_
  exact ite' (decide_lt hv gg) (SPFramePolyT_cellRN hg hT ho (sub (sub hu gg) hn) hv)
    (ite' (decide_lt hv ggn) (ite' (decide_eq (sub hv gg) (sub (sub hu gg) hn)) hrv (const 1))
      (const 1))

private theorem SPFramePolyT_rowMapN {g u : α → ℕ} {o : α → Bool} (hg : Unary g) (ho : PolyT o)
    (hu : PolyT u) : PolyT fun x => rowMapN (g x) (o x) (u x) := by
  unfold rowMapN
  have hg' := hg.poly
  have hn := (SPFramePolyT_unary_nRect hg).poly
  have gg : PolyT fun x => g x * g x := mul hg' hg'
  have r1 := SPFramePolyT_rectAt hg (sub hu gg)
  have r2 := SPFramePolyT_rectAt hg (sub (sub hu gg) hn)
  exact ite' (decide_lt hu gg) (ite' (decide_eq_true ho) (div hu hg') (mod hu hg'))
    (ite' (decide_lt hu (add gg hn)) (ite' (decide_eq_true ho) (fst (fst r1)) (fst (snd r1)))
      (ite' (decide_eq_true ho) (snd (fst r2)) (snd (snd r2))))

private theorem SPFramePolyT_oS {tab : α → STab} {pi : α → List ℕ} {s : α → ℕ} (ht : PolyT tab)
    (hpi : PolyT pi) (hs : PolyT s) : PolyT fun x => oS' (tab x) (pi x).length (s x) :=
  (polyT_oS'.comp (g := fun x => (tab x, (pi x).map (fun _ => ()), s x))
    (prodMk ht (prodMk (SPFramePolyT_uL hpi) hs))).congr fun x => by simp

private theorem SPFramePolyT_rS {T : α → List (List ℕ)} {tab : α → STab} {pi : α → List ℕ} {s : α → ℕ}
    (hT : PolyT T) (ht : PolyT tab) (hpi : PolyT pi) (hs : PolyT s) :
    PolyT fun p : α × ℕ => rS' (T p.1) (tab p.1) (pi p.1).length (s p.1) p.2 :=
  (polyT_rS'.comp (g := fun p : α × ℕ => (T p.1, tab p.1, (pi p.1).map (fun _ => ()), s p.1, p.2))
    (prodMk (hT.comp (by fun_prop)) (prodMk (ht.comp (by fun_prop))
      (prodMk (SPFramePolyT_uL (hpi.comp (by fun_prop)))
        (prodMk (hs.comp (by fun_prop)) (by fun_prop)))))).congr fun x => by simp

end generic

/-! ### Frame data -/

private theorem SPFramePolyT_sdRep : PolyT SData.rep :=
  PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)

private theorem SPFramePolyT_pi : PolyT SFrame.pi :=
  SPFramePolyT_frame_fun _
    ((by fun_prop : PolyT fun p : SData × List Unit × List ℕ => p.2.2).congr fun _ => rfl)
    ((by fun_prop : PolyT fun p : List (List ℕ) × ℕ × STab × List Unit × List ℕ =>
      p.2.2.2.2).congr fun _ => rfl)

private theorem SPFramePolyT_unary_K : Unary SFrame.K :=
  SPFramePolyT_frame_fun (fun fr => List.replicate fr.K ())
    (Unary.of_length (w := fun p : SData × List Unit × List ℕ => p.2.1) (by fun_prop))
    (Unary.of_length (w := fun p : List (List ℕ) × ℕ × STab × List Unit × List ℕ => p.2.2.2.1)
      (by fun_prop))

private theorem SPFramePolyT_unary_g : Unary SFrame.g := Unary.of_length SPFramePolyT_pi

private theorem SPFramePolyT_unary_bN : Unary SFrame.bN := by
  refine SPFramePolyT_frame_fun (fun fr => List.replicate fr.bN ()) ?_ ?_
  · exact (Unary.of_length (w := fun p : SData × List Unit × List ℕ => p.1.rep.2.2.2)
      (snd (snd (snd (SPFramePolyT_sdRep.comp
        (g := fun p : SData × List Unit × List ℕ => p.1) (by fun_prop)))))).congr fun p => by simp [SFrame.bN, SData.rep]
  · have hg : Unary fun p : List (List ℕ) × ℕ × STab × List Unit × List ℕ => p.2.2.2.2.length :=
      Unary.of_length (by fun_prop)
    exact ((hg.mul hg).add ((Unary.const 2).mul (SPFramePolyT_unary_nRect hg))).congr fun p => rfl

private theorem SPFramePolyT_maxTable {α : Type} [Enc α] {T : α → List (List ℕ)} (hT : PolyT T) :
    PolyT fun x => maxTable (T x) := by
  unfold maxTable
  exact SPFramePolyT_foldrMax (map (f := fun _ (r : List ℕ) => r.foldr max 0)
    (SPFramePolyT_foldrMax (by fun_prop)) hT)

end SPFramePolyT

open SPFramePolyT RingCSP.Alg.PolyTProto

/-- **P03.** -/
theorem unary_frameS_K : Unary SFrame.K := SPFramePolyT_unary_K

theorem unary_frameS_g : Unary SFrame.g := SPFramePolyT_unary_g

theorem polyT_frameS_bN : PolyT SFrame.bN := SPFramePolyT_unary_bN.poly

theorem polyT_frameS_bD : PolyT fun p : SFrame × ℕ × ℕ => p.1.bD p.2.1 p.2.2 := by
  refine SPFramePolyT_frame_ctx (fun fr (c : ℕ × ℕ) => fr.bD c.1 c.2) ?_ ?_
  · exact polyT_edgeS.comp (g := fun p : (SData × List Unit × List ℕ) × ℕ × ℕ =>
      (p.1.1, p.2.1, p.2.2)) (by fun_prop)
  · have hpi : PolyT fun p : (List (List ℕ) × ℕ × STab × List Unit × List ℕ) × ℕ × ℕ =>
        p.1.2.2.2.2 := by fun_prop
    have hT : PolyT fun p : (List (List ℕ) × ℕ × STab × List Unit × List ℕ) × ℕ × ℕ =>
        p.1.1 := by fun_prop
    have ht : PolyT fun p : (List (List ℕ) × ℕ × STab × List Unit × List ℕ) × ℕ × ℕ =>
        p.1.2.2.1 := by fun_prop
    have hs : PolyT fun p : (List (List ℕ) × ℕ × STab × List Unit × List ℕ) × ℕ × ℕ =>
        p.1.2.1 := by fun_prop
    have hr : PolyT fun p : ((List (List ℕ) × ℕ × STab × List Unit × List ℕ) × ℕ × ℕ) × ℕ =>
        rS' p.1.1.1 p.1.1.2.2.1 p.1.1.2.2.2.2.length p.1.1.2.1 p.2 := by
      have := polyT_rS'.comp (g := fun p : ((List (List ℕ) × ℕ × STab × List Unit × List ℕ) × ℕ × ℕ) × ℕ =>
        (p.1.1.1, p.1.1.2.2.1, p.1.1.2.2.2.2.map (fun _ => ()), p.1.1.2.1, p.2))
        (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk (SPFramePolyT_uL (by fun_prop))
          (by fun_prop))))
      refine PolyT.congr this (fun x => ?_)
      simp only [List.length_map]
    have h := SPFramePolyT_xszN
      (α := (List (List ℕ) × ℕ × STab × List Unit × List ℕ) × ℕ × ℕ)
      (g := fun p => p.1.2.2.2.2.length) (T := fun p => p.1.1)
      (o := fun p => oS' p.1.2.2.1 p.1.2.2.2.2.length p.1.2.1)
      (r := fun p => rS' p.1.1 p.1.2.2.1 p.1.2.2.2.2.length p.1.2.1)
      (u := fun p => p.2.1) (v := fun p => p.2.2)
      (Unary.of_length hpi) hT (SPFramePolyT_oS ht hpi hs)
      hr
      (by fun_prop) (by fun_prop)
    refine PolyT.congr h (fun p => ?_)
    simp only [SFrame.bD]

theorem polyT_frameS_mu : PolyT fun p : SFrame × ℕ => p.1.mu p.2 := by
  refine SPFramePolyT_frame_ctx (fun fr (c : ℕ) => fr.mu c) ?_ ?_
  · exact (polyT_blockS.comp (g := fun p : (SData × List Unit × List ℕ) × ℕ =>
      (p.1.2.2.map (fun _ => ()), p.1.1, p.2))
      (prodMk (SPFramePolyT_uL (by fun_prop)) (by fun_prop))).congr fun p => by
        simp [SFrame.mu]
  · have hpi : PolyT fun p : (List (List ℕ) × ℕ × STab × List Unit × List ℕ) × ℕ =>
        p.1.2.2.2.2 := by fun_prop
    exact SPFramePolyT_rowMapN (Unary.of_length hpi)
      (SPFramePolyT_oS (by fun_prop) hpi (by fun_prop)) (by fun_prop)

theorem polyT_frameS_piF : PolyT fun p : SFrame × ℕ => p.1.piF p.2 := by
  unfold SFrame.piF getL
  exact getD (SPFramePolyT_pi.comp (by fun_prop)) (by fun_prop) (const 0)

theorem polyT_frameS_lineD : PolyT fun p : SFrame × ℕ × ℕ => p.1.lineD p.2.1 p.2.2 :=
  SPFramePolyT_cdProd (N := fun p : SFrame × ℕ × ℕ => p.1.bN) (d := fun p => p.1.bD)
    (μ := fun p => p.1.mu)
    (A := fun p => p.2.1) (B := fun p => p.2.2) (SPFramePolyT_unary_bN.comp (by fun_prop))
    (polyT_frameS_bD.comp (g := fun q : (SFrame × ℕ × ℕ) × ℕ × ℕ => (q.1.1, q.2)) (by fun_prop))
    (polyT_frameS_mu.comp (g := fun q : (SFrame × ℕ × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop))
    (by fun_prop) (by fun_prop)

theorem polyT_frameS_d : PolyT fun p : SFrame × ℕ × ℕ => p.1.d p.2.1 p.2.2 :=
  SPFramePolyT_cdProd (N := fun p : SFrame × ℕ × ℕ => p.1.g) (d := fun p => p.1.lineD)
    (μ := fun p => p.1.piF)
    (A := fun p => p.2.1) (B := fun p => p.2.2) (SPFramePolyT_unary_g.comp (by fun_prop))
    (polyT_frameS_lineD.comp (g := fun q : (SFrame × ℕ × ℕ) × ℕ × ℕ => (q.1.1, q.2))
      (by fun_prop))
    (polyT_frameS_piF.comp (g := fun q : (SFrame × ℕ × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop))
    (by fun_prop) (by fun_prop)

theorem polyT_frameS_score : PolyT SFrame.score :=
  SPFramePolyT_groupScore (N := SFrame.g) (K := SFrame.K) (d := SFrame.lineD) (π := SFrame.piF)
    SPFramePolyT_unary_g SPFramePolyT_unary_K polyT_frameS_lineD polyT_frameS_piF

theorem unary_lamFrS : Unary lamFrS := by
  have hK : Unary fun p : SFrame × ℕ => p.1.K := SPFramePolyT_unary_K.comp (by fun_prop)
  have hd : PolyT fun q : (SFrame × ℕ) × ℕ => if q.1.2 = q.2 then 1 else q.1.1.d q.1.2 q.2 :=
    ite' (decide_eq (by fun_prop) (by fun_prop)) (const 1)
      (polyT_frameS_d.comp (g := fun q : (SFrame × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) (by fun_prop))
  have hT : PolyT fun fr : SFrame => offTable fr.K fr.d :=
    (map (f := fun fr a => (List.range fr.K).map fun b => if a = b then 1 else fr.d a b)
      (map (f := fun (p : SFrame × ℕ) b => if p.2 = b then 1 else p.1.d p.2 b) hd (range hK))
      (range SPFramePolyT_unary_K)).congr fun _ => rfl
  have hM := SPFramePolyT_maxTable hT
  have hB : PolyT fun fr : SFrame => Nat.bits (maxTable (offTable fr.K fr.d)) := bits hM
  have hL : Unary fun fr : SFrame => (Nat.bits (maxTable (offTable fr.K fr.d))).length :=
    Unary.of_length hB
  have hS : Unary fun fr : SFrame => 1 + (Nat.bits (maxTable (offTable fr.K fr.d))).length :=
    Unary.add (f := fun _ => 1) (Unary.const 1) hL
  have hlam : PolyT lamFrS := (RingCSP.Alg.polyT_lamOf.comp hT).congr fun _ => rfl
  refine Unary.of_le hS hlam fun fr => ?_
  unfold lamFrS lamOf
  have : Nat.clog 2 (maxTable (offTable fr.K fr.d)) ≤ Nat.size (maxTable (offTable fr.K fr.d)) := by
    exact Nat.clog_le_of_le_pow (Nat.lt_size_self _).le
  rw [Nat.size_eq_bits_len]
  omega

end RingCSP.UnifSeg
