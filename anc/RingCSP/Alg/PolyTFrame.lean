module

public import RingCSP.Alg.NodeDefs
public import RingCSP.Alg.PolyTProto
public import ToTuring.PolyT
public import ToTuring.EncLemmas
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Int
public import ToTuring.Lib.List3

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front Groundwork

/-! ### Encodings -/

set_option synthInstance.maxSize 2000 in
instance instCarriedFrame : Carried Frame := ⟨fun fr => by exact Carried.le fr.rep⟩

set_option synthInstance.maxSize 2000 in
instance instCarriedNode : Carried Node := ⟨fun n => by exact Carried.le n.rep⟩

/-! ### Helpers (private to this file) -/

namespace PolyTFrame

open Groundwork.PolyT

/-- Decode a frame from its representation (`K` = the length of the unary list). -/
private def ofRep : FrameRep → Frame
  | .inl (G, u, pi) => .gen G u.length pi
  | .inr (T, s, u, pi) => .amp T s u.length pi

private theorem ofRep_rep (fr : Frame) : ofRep fr.rep = fr := by
  cases fr <;> simp [Frame.rep, ofRep, unary]

/-- Case split of a frame function with a context. -/
private theorem frame_ctx {γ β : Type} [Enc γ] [Enc β] (F : Frame → γ → β)
    (hg : PolyT fun p : (RCNF × List Unit × List ℕ) × γ => F (.gen p.1.1 p.1.2.1.length p.1.2.2) p.2)
    (ha : PolyT fun p : (List (List ℕ) × ℕ × List Unit × List ℕ) × γ =>
      F (.amp p.1.1 p.1.2.1 p.1.2.2.1.length p.1.2.2.2) p.2) :
    PolyT fun p : Frame × γ => F p.1 p.2 := by
  have h : PolyT fun p : FrameRep × γ => F (ofRep p.1) p.2 := by
    have h1 := sumElim (s := fun p : FrameRep × γ => p.1)
      (f := fun p a => F (.gen a.1 a.2.1.length a.2.2) p.2)
      (g := fun p b => F (.amp b.1 b.2.1 b.2.2.1.length b.2.2.2) p.2) (by fun_prop)
      (hg.comp (g := fun q : (FrameRep × γ) × (RCNF × List Unit × List ℕ) => (q.2, q.1.2))
        (by fun_prop))
      (ha.comp (g := fun q : (FrameRep × γ) × (List (List ℕ) × ℕ × List Unit × List ℕ) =>
        (q.2, q.1.2)) (by fun_prop))
    exact h1.congr fun p => by rcases p with ⟨(⟨G, u, pi⟩ | ⟨T, s, u, pi⟩), c⟩ <;> rfl
  exact PolyT.of_wd h (fun p => (p.1.rep, p.2)) (fun p => rfl) (fun p => by simp [ofRep_rep])

/-- Case split of a frame function. -/
private theorem frame_fun {β : Type} [Enc β] (F : Frame → β)
    (hg : PolyT fun p : RCNF × List Unit × List ℕ => F (.gen p.1 p.2.1.length p.2.2))
    (ha : PolyT fun p : List (List ℕ) × ℕ × List Unit × List ℕ =>
      F (.amp p.1 p.2.1 p.2.2.1.length p.2.2.2)) :
    PolyT F := by
  have h := frame_ctx (γ := Unit) (fun fr _ => F fr)
    (hg.comp (g := fun p : (RCNF × List Unit × List ℕ) × Unit => p.1) (by fun_prop))
    (ha.comp (g := fun p : (List (List ℕ) × ℕ × List Unit × List ℕ) × Unit => p.1) (by fun_prop))
  exact h.comp (g := fun fr : Frame => (fr, ())) (by fun_prop)

/-! #### Generic list helpers (context `α`) -/

section generic

open RingCSP.Alg.PolyTProto

variable {α : Type} [Enc α]

private theorem foldlMax {l : α → List ℕ} (hl : PolyT l) : PolyT fun x => (l x).foldl max 0 := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  refine foldl_add (g := fun _ c e => max c e) hl (by fun_prop) (by fun_prop) ⟨b, hb, ?_⟩
  intro x c e he
  have := hfb x e he
  rcases max_cases c e with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h] <;> omega

private theorem foldrMax {l : α → List ℕ} (hl : PolyT l) : PolyT fun x => (l x).foldr max 0 := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  refine foldr_add (g := fun _ e c => max e c) hl (by fun_prop) (by fun_prop) ⟨b, hb, ?_⟩
  intro x c e he
  have := hfb x e he
  rcases max_cases e c with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h] <;> omega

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

private theorem cdProd' {N : α → ℕ} {d : α → ℕ → ℕ → ℕ} {μ : α → ℕ → ℕ} {A B : α → ℕ} (hN : Unary N)
    (hd : PolyT fun p : α × ℕ × ℕ => d p.1 p.2.1 p.2.2)
    (hμ : PolyT fun p : α × ℕ => μ p.1 p.2) (hA : PolyT A) (hB : PolyT B) :
    PolyT fun x => (shapeCG (N x) (d x)).cdProd (μ x) (A x) (B x) :=
  (prodN (map (f := fun x (e : ℕ × ℕ) => d x e.1 e.2) hd (edgesOver' hN hμ hA hB))).congr
    fun _ => rfl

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
  have hi : PolyT fun x => (edgesOver (N x) (μ x) (A x) (B x)).idxOf (min (a x) (b x), max (a x) (b x)) :=
    idxOf (by fun_prop) hE
  exact (mrDigit_polyT.comp (g := fun x => (_, c x, _)) (prodMk hl (prodMk hc hi))).congr fun _ => rfl

private theorem mview' {N : α → ℕ} {d : α → ℕ → ℕ → ℕ} {μ : α → ℕ → ℕ} {z : α → ℕ → ℕ} {A y a : α → ℕ}
    (hN : Unary N) (hd : PolyT fun p : α × ℕ × ℕ => d p.1 p.2.1 p.2.2)
    (hμ : PolyT fun p : α × ℕ => μ p.1 p.2) (hz : PolyT fun p : α × ℕ => z p.1 p.2)
    (hA : PolyT A) (hy : PolyT y) (ha : PolyT a) :
    PolyT fun p : α × ℕ => (shapeCG (N p.1) (d p.1)).mview (μ p.1) (A p.1) (z p.1) (y p.1) (a p.1) p.2 := by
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

private theorem classPairProd' {N : α → ℕ} {d : α → ℕ → ℕ → ℕ} {π : α → ℕ → ℕ} {A A' : α → ℕ}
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

private theorem groupScore' {N K : α → ℕ} {d : α → ℕ → ℕ → ℕ} {π : α → ℕ → ℕ}
    (hN : Unary N) (hK : Unary K) (hd : PolyT fun p : α × ℕ × ℕ => d p.1 p.2.1 p.2.2)
    (hπ : PolyT fun p : α × ℕ => π p.1 p.2) :
    PolyT fun x => groupScore (N x) (d x) (K x) (π x) := by
  unfold groupScore
  have hK' : Unary fun p : α × ℕ => K p.1 := hK.comp (by fun_prop)
  have hc : PolyT fun q : (α × ℕ) × ℕ => classPairProd (N q.1.1) (d q.1.1) (π q.1.1) q.1.2 q.2 :=
    classPairProd' (hN.comp (by fun_prop))
      (hd.comp (g := fun r : ((α × ℕ) × ℕ) × ℕ × ℕ => (r.1.1.1, r.2)) (by fun_prop))
      (hπ.comp (g := fun r : ((α × ℕ) × ℕ) × ℕ => (r.1.1.1, r.2)) (by fun_prop))
      (by fun_prop) (by fun_prop)
  exact foldlMax (flatMap (map hc (range hK')) (range hK))

private theorem rects' {g : α → ℕ} (hg : Unary g) : PolyT fun x => rects (g x) := by
  unfold rects
  have hp : PolyT fun q : α × (ℕ × ℕ) => pairs (g q.1) := pairs_polyT (hg.comp (by fun_prop))
  exact flatMap (f := fun x p => (pairs (g x)).map fun p' => (p, p'))
    (map (f := fun (q : α × (ℕ × ℕ)) p' => (q.2, p')) (by fun_prop) hp) (pairs_polyT hg)

private theorem unary_nRect {g : α → ℕ} (hg : Unary g) : Unary fun x => nRect (g x) :=
  Unary.of_length (rects' hg)

/-! #### Amplification-frame helpers (`dN = tbl T`) -/

private theorem tbl' {T : α → List (List ℕ)} {a b : α → ℕ} (hT : PolyT T) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => tbl (T x) (a x) (b x) := by
  unfold tbl; fun_prop

private theorem dcN' {T : α → List (List ℕ)} {a b : α → ℕ} (hT : PolyT T) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => dcN (tbl (T x)) (a x) (b x) :=
  tbl' hT (min' ha hb) (max' ha hb)

private theorem rectAt' {g q : α → ℕ} (hg : Unary g) (hq : PolyT q) : PolyT fun x => rectAt (g x) (q x) :=
  getD (rects' hg) hq (const _)

private theorem cornerN_eq (g q k : ℕ) : cornerN g q k =
    if k = 0 then cellN g (rectAt g q).1.1 (rectAt g q).2.1
    else if k = 1 then cellN g (rectAt g q).1.1 (rectAt g q).2.2
    else if k = 2 then cellN g (rectAt g q).1.2 (rectAt g q).2.1
    else cellN g (rectAt g q).1.2 (rectAt g q).2.2 := by
  rcases k with _ | _ | _ | k <;> rfl

private theorem cornerN' {g q k : α → ℕ} (hg : Unary g) (hq : PolyT q) (hk : PolyT k) :
    PolyT fun x => cornerN (g x) (q x) (k x) := by
  have hr := rectAt' hg hq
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
  exact h.congr fun x => (cornerN_eq _ _ _).symm

private theorem lkN' {o : α → Bool} (ho : PolyT o) : PolyT fun x => lkN (o x) := by
  unfold lkN; exact ite' (decide_eq_true ho) (const 1) (const 2)

private theorem rkN' {o : α → Bool} (ho : PolyT o) : PolyT fun x => rkN (o x) := by
  unfold rkN; exact ite' (decide_eq_true ho) (const 2) (const 1)

private theorem d1N' {g q : α → ℕ} {T : α → List (List ℕ)} (hg : Unary g) (hT : PolyT T) (hq : PolyT q) :
    PolyT fun x => d1N (g x) (tbl (T x)) (q x) :=
  dcN' hT (cornerN' hg hq (const 0)) (cornerN' hg hq (const 3))

private theorem d2N' {g q : α → ℕ} {T : α → List (List ℕ)} (hg : Unary g) (hT : PolyT T) (hq : PolyT q) :
    PolyT fun x => d2N (g x) (tbl (T x)) (q x) :=
  dcN' hT (cornerN' hg hq (const 1)) (cornerN' hg hq (const 2))

private theorem cellLN' {g q a : α → ℕ} {T : α → List (List ℕ)} {o : α → Bool} (hg : Unary g)
    (hT : PolyT T) (ho : PolyT o) (hq : PolyT q) (ha : PolyT a) :
    PolyT fun x => cellLN (g x) (tbl (T x)) (o x) (q x) (a x) := by
  unfold cellLN
  exact ite' (decide_eq ha (cornerN' hg hq (const 0))) (d1N' hg hT hq)
    (ite' (decide_eq ha (cornerN' hg hq (lkN' ho))) (d2N' hg hT hq) (const 1))

private theorem cellRN' {g q a : α → ℕ} {T : α → List (List ℕ)} {o : α → Bool} (hg : Unary g)
    (hT : PolyT T) (ho : PolyT o) (hq : PolyT q) (ha : PolyT a) :
    PolyT fun x => cellRN (g x) (tbl (T x)) (o x) (q x) (a x) := by
  unfold cellRN
  exact ite' (decide_eq ha (cornerN' hg hq (const 3))) (d1N' hg hT hq)
    (ite' (decide_eq ha (cornerN' hg hq (rkN' ho))) (d2N' hg hT hq) (const 1))

private theorem aligned' {g a b : α → ℕ} (hg : PolyT g) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => decide (alignedN (g x) (a x) (b x)) :=
  (decide_and (decide_ne ha hb) (decide_or (decide_eq (div ha hg) (div hb hg))
    (decide_eq (mod ha hg) (mod hb hg)))).congr fun x => by
      rw [Bool.eq_iff_iff]; simp [alignedN]

private theorem orientN' {g s : α → ℕ} (hg : Unary g) (hs : PolyT s) :
    PolyT fun x => orientN (g x) (s x).testBit := by
  unfold orientN
  have hn := unary_nRect hg
  have hf : PolyT fun x => (List.range (nRect (g x))).filter (s x).testBit :=
    filter (f := fun x i => (s x).testBit i) (testBit (hs.comp (by fun_prop)) (by fun_prop))
      (range hn)
  exact decide_le hn.poly (mul (const 2) (length hf))

private theorem maxTable' {T : α → List (List ℕ)} (hT : PolyT T) : PolyT fun x => maxTable (T x) := by
  unfold maxTable
  exact foldrMax (map (f := fun _ r => r.foldr max 0)
    (foldrMax (l := fun p : α × List ℕ => p.2) (by fun_prop)) hT)

private theorem clog_two_eq (n : ℕ) : Nat.clog 2 n = Nat.size (n - 1) := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have := Nat.lt_size_self (n - 1)
    omega
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (by norm_num : 1 < 2) n
    have := Nat.one_le_two_pow (n := Nat.clog 2 n)
    omega

private theorem lamOf' {T : α → List (List ℕ)} (hT : PolyT T) : PolyT fun x => lamOf (T x) := by
  unfold lamOf
  exact (max' (const 1) (size' (sub (maxTable' hT) (const 1)))).congr fun x => by
    rw [clog_two_eq]

private theorem unary_lamOf {T : α → List (List ℕ)} (hT : PolyT T) : Unary fun x => lamOf (T x) := by
  have hb : Unary fun x => 1 + (Nat.bits (maxTable (T x) - 1)).length :=
    (Unary.const 1).add (Unary.of_length (bits (sub (maxTable' hT) (const 1))))
  refine Unary.of_le hb (lamOf' hT) fun x => ?_
  unfold lamOf
  rw [clog_two_eq, Nat.size_eq_bits_len]
  omega

/-! #### `cntW` by a row DP -/

/-- One row step of `cntW` (row `[cntW i 0, …, cntW i H]` to row `i + 1`). -/
private def cntStep (H : ℕ) (row : List ℕ) : List ℕ :=
  (List.range (H + 1)).map fun h => if h = 0 then 1 else row.getD h 0 + 3 * row.getD (h - 1) 0

/-- The rows of `cntW` after the steps `L` (only the number of steps matters). -/
private def cntRows (H : ℕ) (L : List ℕ) : List ℕ := L.foldl (fun row _ => cntStep H row) (List.replicate (H + 1) 1)

private theorem cntRows_range (H : ℕ) : ∀ i, ∀ h ≤ H, (cntRows H (List.range i)).getD h 0 = cntW i h
  | 0, h, hh => by
    show (List.replicate (H + 1) 1).getD h 0 = 1
    have hh' : h < H + 1 := by omega
    simp [List.getD_eq_getElem?_getD, hh']
  | i + 1, h, hh => by
    have ih := cntRows_range H i
    rw [cntRows, List.range_succ, List.foldl_append, ← cntRows]
    simp only [List.foldl_cons, List.foldl_nil, cntStep]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    rcases h with _ | h
    · simp [cntW]
    · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [ih _ hh, ih _ (by omega)]
      rfl

private theorem cntRows_bound (H : ℕ) : ∀ L : List ℕ, (cntRows H L).length = H + 1 ∧
    ∀ e ∈ cntRows H L, e ≤ 4 ^ L.length := by
  intro L
  induction L using List.reverseRecOn with
  | nil => simp [cntRows]
  | append_singleton L a ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [cntRows, List.foldl_append, ← cntRows]
    simp only [List.foldl_cons, List.foldl_nil, cntStep, List.length_map, List.length_range,
      List.mem_map, List.length_append, List.length_singleton, true_and]
    refine fun e ⟨h, _, he⟩ => he ▸ ?_
    have b : ∀ j, (cntRows H L).getD j 0 ≤ 4 ^ L.length := fun j => by
      rw [List.getD_eq_getElem?_getD]
      cases hj : (cntRows H L)[j]? with
      | none => simp
      | some z => exact h2 z (List.mem_of_getElem? hj)
    have := b h
    have := b (h - 1)
    have : 1 ≤ 4 ^ L.length := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    split_ifs <;> omega

private theorem len_natList_le (l : List ℕ) (s : ℕ) (h : ∀ e ∈ l, Nat.size e ≤ s) :
    len l ≤ l.length * (3 * s + 4) + 2 := by
  induction l with
  | nil => simp [len_nil]
  | cons z l ih =>
    rw [len_cons, len_nat, List.length_cons]
    have h1 := h z List.mem_cons_self
    have h2 := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem len_cntRows_le (H : ℕ) (L : List ℕ) :
    len (cntRows H L) ≤ (H + 1) * (3 * (2 * L.length + 1) + 4) + 2 := by
  obtain ⟨h1, h2⟩ := cntRows_bound H L
  rw [← h1]
  refine len_natList_le _ _ fun e he => ?_
  rw [Nat.size_le]
  have := h2 e he
  have : 4 ^ L.length = 2 ^ (2 * L.length) := by rw [pow_mul]; norm_num
  have : 1 ≤ 2 ^ (2 * L.length) := Nat.one_le_two_pow
  rw [pow_succ]
  omega

private theorem cntW' {i h : α → ℕ} (hi : Unary i) (hh : Unary h) : PolyT fun x => cntW (i x) (h x) := by
  have hh1 : Unary fun p : α × List ℕ × ℕ => h p.1 + 1 := (hh.comp (by fun_prop)).add (Unary.const 1)
  have hstep : PolyT fun p : α × List ℕ × ℕ => cntStep (h p.1) p.2.1 := by
    unfold cntStep
    refine map (f := fun p (j : ℕ) => if j = 0 then 1 else p.2.1.getD j 0 + 3 * p.2.1.getD (j - 1) 0)
      ?_ (range hh1)
    exact ite' (decide_eq (by fun_prop) (const 0)) (const 1) (by fun_prop)
  obtain ⟨-, ti, hti, hmi, -, hli⟩ := PolyT.elim hi
  obtain ⟨-, th, hth, hmh, -, hlh⟩ := PolyT.elim hh
  have hrows : PolyT fun x => cntRows (h x) (List.range (i x)) := by
    unfold cntRows
    refine foldl (g := fun x row _ => cntStep (h x) row) (range hi) (by
      have := Unary.add hh (Unary.const 1)
      exact (map (f := fun _ (_ : Unit) => (1 : ℕ)) (const 1) this).congr fun x => by simp) hstep ⟨fun n => (th n + 1) * (3 * (2 * ti n + 1) + 4) + 2, ?_, ?_⟩
    · exact ((hth.add (PB.const 1)).mul (((PB.const 3).mul (((PB.const 2).mul hti).add
        (PB.const 1))).add (PB.const 4))).add (PB.const 2)
    · intro x k
      show _ ≤ (th (len x) + 1) * (3 * (2 * ti (len x) + 1) + 4) + 2
      have e := len_cntRows_le (h x) ((List.range (i x)).take k)
      rw [cntRows] at e
      refine e.trans ?_
      have a1 := hli x
      have a2 := hlh x
      rw [len_units, List.length_replicate] at a1 a2
      have a3 : ((List.range (i x)).take k).length ≤ i x := by simp
      have : (h x + 1) * (3 * (2 * ((List.range (i x)).take k).length + 1) + 4) ≤
          (th (len x) + 1) * (3 * (2 * ti (len x) + 1) + 4) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
  exact (getD hrows hh.poly (const 0)).congr fun x => cntRows_range _ _ _ le_rfl

private theorem cntRow' {lam : α → ℕ} (hl : Unary lam) : PolyT fun x => cntRow (lam x) :=
  cntW' hl (Unary.of_le hl (div hl.poly (const 2)) fun _ => Nat.div_le_self _ _)

private theorem cntCol' {lam : α → ℕ} (hl : Unary lam) : PolyT fun x => cntCol (lam x) := by
  unfold cntCol
  exact ite' (decide_eq hl.poly (const 0)) (const 0)
    (cntW' hl (Unary.of_le hl (div (sub hl.poly (const 1)) (const 2)) fun _ =>
      (Nat.div_le_self _ _).trans (Nat.sub_le _ _)))

private theorem rnkN' {g lam s q : α → ℕ} {T : α → List (List ℕ)} {o : α → Bool} (hg : Unary g)
    (hT : PolyT T) (hl : Unary lam) (hs : PolyT s) (ho : PolyT o) (hq : PolyT q) :
    PolyT fun x => rnkN (g x) (tbl (T x)) (lam x) (s x).testBit (o x) (q x) := by
  unfold rnkN
  exact ite' (decide_eq (testBit hs hq) ho)
    (ite' (decide_eq_true ho) (cntRow' hl) (cntCol' hl)) (mul (d1N' hg hT hq) (d2N' hg hT hq))

private theorem xszN' {g u v : α → ℕ} {T : α → List (List ℕ)} {o : α → Bool} {r : α → ℕ → ℕ}
    (hg : Unary g) (hT : PolyT T) (ho : PolyT o) (hr : PolyT fun p : α × ℕ => r p.1 p.2)
    (hu : PolyT u) (hv : PolyT v) :
    PolyT fun x => xszN (g x) (tbl (T x)) (o x) (r x) (u x) (v x) := by
  unfold xszN
  have hg' := hg.poly
  have hn := (unary_nRect hg).poly
  have gg : PolyT fun x => g x * g x := mul hg' hg'
  have ggn : PolyT fun x => g x * g x + nRect (g x) := add gg hn
  have hru : PolyT fun x => r x (u x - g x * g x) :=
    hr.comp (g := fun x => (x, u x - g x * g x)) (prodMk id' (sub hu gg))
  have hrv : PolyT fun x => r x (v x - g x * g x) :=
    hr.comp (g := fun x => (x, v x - g x * g x)) (prodMk id' (sub hv gg))
  refine ite' (decide_lt hu gg) (ite' (decide_lt hv gg)
      (ite' (aligned' hg' hu hv) (dcN' hT hu hv) (const 1))
      (ite' (decide_lt hv ggn) (cellLN' hg hT ho (sub hv gg) hu)
        (cellRN' hg hT ho (sub (sub hv gg) hn) hu))) ?_
  refine ite' (decide_lt hu ggn) (ite' (decide_lt hv gg) (cellLN' hg hT ho (sub hu gg) hv)
      (ite' (decide_lt hv ggn) (const 1)
        (ite' (decide_eq (sub hu gg) (sub (sub hv gg) hn)) hru (const 1)))) ?_
  exact ite' (decide_lt hv gg) (cellRN' hg hT ho (sub (sub hu gg) hn) hv)
    (ite' (decide_lt hv ggn) (ite' (decide_eq (sub hv gg) (sub (sub hu gg) hn)) hrv (const 1))
      (const 1))

private theorem rowMapN' {g u : α → ℕ} {o : α → Bool} (hg : Unary g) (ho : PolyT o) (hu : PolyT u) :
    PolyT fun x => rowMapN (g x) (o x) (u x) := by
  unfold rowMapN
  have hg' := hg.poly
  have hn := (unary_nRect hg).poly
  have gg : PolyT fun x => g x * g x := mul hg' hg'
  have r1 := rectAt' hg (sub hu gg)
  have r2 := rectAt' hg (sub (sub hu gg) hn)
  exact ite' (decide_lt hu gg) (ite' (decide_eq_true ho) (div hu hg') (mod hu hg'))
    (ite' (decide_lt hu (add gg hn)) (ite' (decide_eq_true ho) (fst (fst r1)) (fst (snd r1)))
      (ite' (decide_eq_true ho) (snd (fst r2)) (snd (snd r2))))

/-! #### Gen-frame helpers -/

private theorem scopes' {G : α → RCNF} (hG : PolyT G) : PolyT fun x => (G x).scopes := by
  unfold RCNF.scopes
  exact map (f := fun _ cl => (cl.map Prod.fst).dedup) (dedup (by fun_prop)) hG

private theorem scopeL' {sc : α → List (List ℕ)} {c : α → ℕ} (hsc : PolyT sc) (hc : PolyT c) :
    PolyT fun x => scopeL (sc x) (c x) := by
  unfold scopeL; fun_prop

/-- `linked` with the inner quantifier cut at the number of scopes. -/
private theorem linked_eq (sc : List (List ℕ)) (c c' : ℕ) : linked sc c c' =
    (scopeL sc c).filter fun x => decide (x ∈ scopeL sc c') &&
      (List.range (min c' sc.length)).all fun c'' =>
        !decide (c < c'') || !decide (x ∈ scopeL sc c'') := by
  unfold linked
  refine List.filter_congr fun x _ => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, lt_min_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c'' ⟨hc1, _⟩ => ?_⟩
    by_cases h : c < c''
    · exact Or.inr (h2 c'' hc1 h)
    · exact Or.inl h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c'' hc1 hc2 => ?_⟩
    by_cases hl : c'' < sc.length
    · exact (h2 c'' ⟨hc1, hl⟩).resolve_left (by omega)
    · simp [scopeL, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : sc.length ≤ c'')]

private theorem linked' {sc : α → List (List ℕ)} {c c' : α → ℕ} (hsc : PolyT sc) (hc : PolyT c)
    (hc' : PolyT c') : PolyT fun x => linked (sc x) (c x) (c' x) := by
  have hm : Unary fun x => min (c' x) (sc x).length :=
    Unary.of_le (Unary.of_length hsc) (min' hc' (length hsc)) fun _ => min_le_right _ _
  have hin : PolyT fun q : (α × ℕ) × ℕ =>
      !decide (c q.1.1 < q.2) || !decide (q.1.2 ∈ scopeL (sc q.1.1) q.2) :=
    or' (not' (decide_lt (hc.comp (g := fun q : (α × ℕ) × ℕ => q.1.1) (by fun_prop))
      (by fun_prop)))
      (not' (decide_mem (b := fun q : (α × ℕ) × ℕ => q.1.2) (by fun_prop)
        (scopeL' (sc := fun q : (α × ℕ) × ℕ => sc q.1.1) (c := fun q => q.2)
          (hsc.comp (g := fun q : (α × ℕ) × ℕ => q.1.1) (by fun_prop)) (by fun_prop))))
  have hall : PolyT fun p : α × ℕ => (List.range (min (c' p.1) (sc p.1).length)).all fun c'' =>
      !decide (c p.1 < c'') || !decide (p.2 ∈ scopeL (sc p.1) c'') :=
    all (f := fun (p : α × ℕ) c'' => !decide (c p.1 < c'') || !decide (p.2 ∈ scopeL (sc p.1) c''))
      hin (range (hm.comp (by fun_prop)))
  have hf := filter (f := fun x y => decide (y ∈ scopeL (sc x) (c' x)) &&
      (List.range (min (c' x) (sc x).length)).all fun c'' =>
        !decide (c x < c'') || !decide (y ∈ scopeL (sc x) c''))
    (and' (decide_mem (b := fun p : α × ℕ => p.2) (by fun_prop)
      (scopeL' (sc := fun p : α × ℕ => sc p.1) (c := fun p => c' p.1)
        (hsc.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
        (hc'.comp (g := fun p : α × ℕ => p.1) (by fun_prop)))) hall) (scopeL' hsc hc)
  exact hf.congr fun x => (linked_eq _ _ _).symm

private theorem blockNat' {g c : α → ℕ} {sc : α → List (List ℕ)} (hg : PolyT g) (hsc : PolyT sc)
    (hc : PolyT c) : PolyT fun x => blockNat (g x) (sc x) (c x) := by
  unfold blockNat prefixLen totalLen
  exact min' (sub hg (const 1)) (div (mul hg (sum (map (f := fun _ l => l.length) (by fun_prop)
    (take hc hsc)))) (sum (map (f := fun _ l => l.length) (by fun_prop) hsc)))

/-! #### Representations of the two frame kinds -/

/-- The data of an amplification frame `(T, s, unary K, pi)`. -/
private abbrev AmpRep : Type := List (List ℕ) × ℕ × List Unit × List ℕ

private theorem ampG {a : α → AmpRep} (ha : PolyT a) : Unary fun x => (a x).2.2.2.length :=
  Unary.of_length (by fun_prop)

private theorem ampO {a : α → AmpRep} (ha : PolyT a) :
    PolyT fun x => orientN (a x).2.2.2.length (a x).2.1.testBit :=
  orientN' (ampG ha) (by fun_prop)

private theorem ampRnk {a : α → AmpRep} {q : α → ℕ} (ha : PolyT a) (hq : PolyT q) :
    PolyT fun x => rnkN (a x).2.2.2.length (tbl (a x).1) (lamOf (a x).1) (a x).2.1.testBit
      (orientN (a x).2.2.2.length (a x).2.1.testBit) (q x) :=
  rnkN' (ampG ha) (by fun_prop) (unary_lamOf (by fun_prop)) (by fun_prop) (ampO ha) hq

private theorem ampBD {a : α → AmpRep} {u v : α → ℕ} (ha : PolyT a) (hu : PolyT u) (hv : PolyT v) :
    PolyT fun x => xszN (a x).2.2.2.length (tbl (a x).1) (orientN (a x).2.2.2.length (a x).2.1.testBit)
      (rnkN (a x).2.2.2.length (tbl (a x).1) (lamOf (a x).1) (a x).2.1.testBit
        (orientN (a x).2.2.2.length (a x).2.1.testBit)) (u x) (v x) :=
  xszN' (r := fun x => rnkN (a x).2.2.2.length (tbl (a x).1) (lamOf (a x).1) (a x).2.1.testBit
      (orientN (a x).2.2.2.length (a x).2.1.testBit))
    (ampG ha) (by fun_prop) (ampO ha)
    (ampRnk (a := fun p : α × ℕ => a p.1) (q := fun p => p.2) (ha.comp (by fun_prop)) (by fun_prop))
    hu hv

/-! #### Cell views and groupings -/

private theorem rectOfN' {g a b : α → ℕ} (hg : Unary g) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => rectOfN (g x) (a x) (b x) := by
  unfold rectOfN
  have hg' := hg.poly
  exact idxOf (prodMk (prodMk (min' (div ha hg') (div hb hg')) (max' (div ha hg') (div hb hg')))
    (prodMk (min' (mod ha hg') (mod hb hg')) (max' (mod ha hg') (mod hb hg')))) (rects' hg)

private theorem cornerIdxN' {g q a : α → ℕ} (hg : Unary g) (hq : PolyT q) (ha : PolyT a) :
    PolyT fun x => cornerIdxN (g x) (q x) (a x) := by
  unfold cornerIdxN
  have hg' := hg.poly
  have hr := rectAt' hg hq
  exact ite' (decide_eq (div ha hg') (fst (fst hr)))
    (ite' (decide_eq (mod ha hg') (fst (snd hr))) (const 0) (const 1))
    (ite' (decide_eq (mod ha hg') (fst (snd hr))) (const 2) (const 3))

private theorem cellViewN' {g a b : α → ℕ} {T : α → List (List ℕ)} {o : α → Bool} {w : α → List ℕ}
    (hg : Unary g) (hT : PolyT T) (ho : PolyT o) (ha : PolyT a) (hw : PolyT w) (hb : PolyT b) :
    PolyT fun x => cellViewN (g x) (tbl (T x)) (o x) (a x) (getL (w x)) (b x) := by
  unfold cellViewN getL
  have hg' := hg.poly
  have gg : PolyT fun x => g x * g x := mul hg' hg'
  have hq := rectOfN' hg ha hb
  have hc := cornerIdxN' hg hq ha
  have hn := (unary_nRect hg).poly
  exact ite' (decide_and (decide_lt hb gg) (decide_ne hb ha))
    (mod (ite' (aligned' hg' ha hb) (getD hw hb (const 0))
      (ite' (decide_or (decide_eq hc (const 0)) (decide_eq hc (lkN' ho)))
        (getD hw (add gg hq) (const 0)) (getD hw (add (add gg hn) hq) (const 0))))
      (dcN' hT ha hb)) (const 0)

private theorem groupList' {K k : α → ℕ} (hK : Unary K) (hk : PolyT k) :
    PolyT fun x => listOf (K x ^ 6) (groupMap (K x ^ 6) (K x) (k x)) := by
  have h6 : Unary fun x => K x ^ 6 :=
    (((((hK.mul hK).mul hK).mul hK).mul hK).mul hK).congr fun x => by ring_nf
  have hrep : PolyT fun x => List.replicate (K x ^ 6) (K x) :=
    (map (f := fun x (_ : Unit) => K x) (hK.poly.comp (by fun_prop)) h6).congr fun x => by simp
  unfold listOf groupMap
  exact map (f := fun x a => mrDigit (List.replicate (K x ^ 6) (K x)) (k x) a)
    (mrDigit_polyT.comp (g := fun p : α × ℕ => (List.replicate (K p.1 ^ 6) (K p.1), k p.1, p.2))
      (prodMk (hrep.comp (by fun_prop)) (prodMk (hk.comp (by fun_prop)) (by fun_prop))))
    (range h6)

end generic

end PolyTFrame

open PolyTFrame Groundwork.PolyT RingCSP.Alg.PolyTProto

namespace PolyTFrame

open RingCSP.Alg.PolyTProto

private theorem polyT_pi : PolyT Frame.pi :=
  frame_fun _ ((by fun_prop : PolyT fun p : RCNF × List Unit × List ℕ => p.2.2).congr fun _ => rfl)
    ((by fun_prop : PolyT fun p : List (List ℕ) × ℕ × List Unit × List ℕ => p.2.2.2).congr
      fun _ => rfl)

private theorem unary_K : Unary Frame.K :=
  frame_fun (fun fr => List.replicate fr.K ())
    (Unary.of_length (w := fun p : RCNF × List Unit × List ℕ => p.2.1) (by fun_prop))
    (Unary.of_length (w := fun p : List (List ℕ) × ℕ × List Unit × List ℕ => p.2.2.1)
      (by fun_prop))

private theorem unary_g : Unary Frame.g := Unary.of_length polyT_pi

private theorem unary_bN : Unary Frame.bN := by
  refine frame_fun (fun fr => List.replicate fr.bN ()) ?_ ?_
  · exact (Unary.of_length (w := fun p : RCNF × List Unit × List ℕ => p.1) (by fun_prop)).congr
      fun p => by simp [Frame.bN, RCNF.scopes]
  · have hg : Unary fun p : List (List ℕ) × ℕ × List Unit × List ℕ => p.2.2.2.length :=
      Unary.of_length (by fun_prop)
    exact ((hg.mul hg).add ((Unary.const 2).mul (unary_nRect hg))).congr fun p => rfl

end PolyTFrame

/-! ### Frame data -/

theorem polyT_frame_K : PolyT Frame.K := unary_K.poly

theorem polyT_frame_g : PolyT Frame.g := unary_g.poly

theorem polyT_frame_bN : PolyT Frame.bN := unary_bN.poly

theorem polyT_frame_bD : PolyT fun p : Frame × ℕ × ℕ => p.1.bD p.2.1 p.2.2 := by
  refine frame_ctx (fun fr (c : ℕ × ℕ) => fr.bD c.1 c.2) ?_ ?_
  · have hl := linked' (sc := fun p : (RCNF × List Unit × List ℕ) × ℕ × ℕ => p.1.1.scopes)
      (c := fun p => min p.2.1 p.2.2) (c' := fun p => max p.2.1 p.2.2)
      (scopes' (by fun_prop)) (by fun_prop) (by fun_prop)
    exact two_pow (Unary.of_length hl)
  · exact ampBD (a := fun p : AmpRep × ℕ × ℕ => p.1) (u := fun p => p.2.1) (v := fun p => p.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop)

theorem polyT_frame_mu : PolyT fun p : Frame × ℕ => p.1.mu p.2 := by
  refine frame_ctx (fun fr (c : ℕ) => fr.mu c) ?_ ?_
  · exact blockNat' (g := fun p : (RCNF × List Unit × List ℕ) × ℕ => p.1.2.2.length)
      (sc := fun p => p.1.1.scopes) (c := fun p => p.2) (by fun_prop) (scopes' (by fun_prop))
      (by fun_prop)
  · exact rowMapN' (g := fun p : AmpRep × ℕ => p.1.2.2.2.length) (u := fun p => p.2)
      (ampG (a := fun p : AmpRep × ℕ => p.1) (by fun_prop)) (ampO (a := fun p : AmpRep × ℕ => p.1)
        (by fun_prop)) (by fun_prop)

theorem polyT_frame_piF : PolyT fun p : Frame × ℕ => p.1.piF p.2 := by
  unfold Frame.piF getL
  exact getD (polyT_pi.comp (by fun_prop)) (by fun_prop) (const 0)

theorem polyT_frame_lineD : PolyT fun p : Frame × ℕ × ℕ => p.1.lineD p.2.1 p.2.2 :=
  cdProd' (N := fun p : Frame × ℕ × ℕ => p.1.bN) (d := fun p => p.1.bD) (μ := fun p => p.1.mu)
    (A := fun p => p.2.1) (B := fun p => p.2.2) (unary_bN.comp (by fun_prop))
    (polyT_frame_bD.comp (g := fun q : (Frame × ℕ × ℕ) × ℕ × ℕ => (q.1.1, q.2)) (by fun_prop))
    (polyT_frame_mu.comp (g := fun q : (Frame × ℕ × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop))
    (by fun_prop) (by fun_prop)

theorem polyT_frame_d : PolyT fun p : Frame × ℕ × ℕ => p.1.d p.2.1 p.2.2 :=
  cdProd' (N := fun p : Frame × ℕ × ℕ => p.1.g) (d := fun p => p.1.lineD) (μ := fun p => p.1.piF)
    (A := fun p => p.2.1) (B := fun p => p.2.2) (unary_g.comp (by fun_prop))
    (polyT_frame_lineD.comp (g := fun q : (Frame × ℕ × ℕ) × ℕ × ℕ => (q.1.1, q.2)) (by fun_prop))
    (polyT_frame_piF.comp (g := fun q : (Frame × ℕ × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop))
    (by fun_prop) (by fun_prop)

theorem polyT_frame_score : PolyT Frame.score :=
  groupScore' (N := Frame.g) (K := Frame.K) (d := Frame.lineD) (π := Frame.piF) unary_g unary_K
    polyT_frame_lineD polyT_frame_piF

theorem polyT_lamOf : PolyT lamOf := lamOf' (T := fun T => T) id'

theorem polyT_tableOf_frame : PolyT fun fr : Frame => tableOf fr.K fr.d := by
  unfold tableOf
  have hK : Unary fun p : Frame × ℕ => p.1.K := unary_K.comp (by fun_prop)
  have hd : PolyT fun q : (Frame × ℕ) × ℕ => q.1.1.d q.1.2 q.2 :=
    polyT_frame_d.comp (g := fun q : (Frame × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) (by fun_prop)
  exact map (f := fun fr a => (List.range fr.K).map (fr.d a))
    (map (f := fun (p : Frame × ℕ) b => p.1.d p.2 b) hd (range hK)) (range unary_K)

/-- The brute-force arity `∏_{a<b<K} d a b`. -/
theorem polyT_bfArity : PolyT fun fr : Frame => fr.shape.cdProd (fun _ => 0) 0 0 :=
  cdProd' (N := Frame.K) (d := Frame.d) (μ := fun _ _ => 0) (A := fun _ => 0) (B := fun _ => 0)
    unary_K polyT_frame_d (const 0) (const 0) (const 0)

theorem polyT_ampOK : PolyT fun p : List ℕ × Frame => ampOK p.1 p.2 := by
  have hK : Unary fun q : (List ℕ × Frame) × ℕ × List ℕ => q.1.2.K := unary_K.comp (by fun_prop)
  have hd : PolyT fun r : ((List ℕ × Frame) × ℕ × List ℕ) × ℕ × ℕ => r.1.1.2.d r.2.1 r.2.2 :=
    polyT_frame_d.comp (g := fun r : ((List ℕ × Frame) × ℕ × List ℕ) × ℕ × ℕ => (r.1.1.2, r.2))
      (by fun_prop)
  have hf : PolyT fun q : (List ℕ × Frame) × ℕ × List ℕ =>
      decide (1 ≤ q.2.1) && decide (q.1.2.K = q.2.1 ^ 6 * q.2.1 ^ 6) &&
        (pairs q.1.2.K).all fun e => decide (0 < q.1.2.d e.1 e.2) :=
    and' (and' (decide_le (const 1) (by fun_prop))
      (decide_eq hK.poly (mul (pow_const (by fun_prop) 6) (pow_const (by fun_prop) 6))))
      (all (f := fun q (e : ℕ × ℕ) => decide (0 < q.1.2.d e.1 e.2)) (decide_lt (const 0) hd)
        (pairs_polyT hK))
  have h := listCases (l := fun p : List ℕ × Frame => p.1) (d := fun _ => false)
    (f := fun p K' _ => decide (1 ≤ K') && decide (p.2.K = K' ^ 6 * K' ^ 6) &&
        (pairs p.2.K).all fun e => decide (0 < p.2.d e.1 e.2)) (by fun_prop) (const false) hf
  exact h.congr fun p => by rcases p with ⟨_ | ⟨K', ks⟩, fr⟩ <;> rfl

theorem polyT_members_line : PolyT fun p : Frame × ℕ => members p.1.bN p.1.mu p.2 :=
  members' (N := fun p : Frame × ℕ => p.1.bN) (μ := fun p => p.1.mu) (A := fun p => p.2)
    (unary_bN.comp (by fun_prop))
    (polyT_frame_mu.comp (g := fun q : (Frame × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop))
    (by fun_prop)

theorem polyT_members_class : PolyT fun p : Frame × ℕ => members p.1.g p.1.piF p.2 :=
  members' (N := fun p : Frame × ℕ => p.1.g) (μ := fun p => p.1.piF) (A := fun p => p.2)
    (unary_g.comp (by fun_prop))
    (polyT_frame_piF.comp (g := fun q : (Frame × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop))
    (by fun_prop)

/-! ### Views (mixed-radix decoding of child indices) -/

/-- The view of class `a` in the brute-force assignment `y`. -/
theorem polyT_classView :
    PolyT fun p : Frame × ℕ × ℕ =>
      listOf p.1.K (p.1.shape.mview (fun _ => 0) 0 (fun _ => 0) p.2.1 p.2.2) := by
  have hK : Unary fun p : Frame × ℕ × ℕ => p.1.K := unary_K.comp (by fun_prop)
  exact listOf' (N := fun p : Frame × ℕ × ℕ => p.1.K)
    (w := fun p => (shapeCG p.1.K p.1.d).mview (fun _ => 0) 0 (fun _ => 0) p.2.1 p.2.2) hK
    (mview' (N := fun p : Frame × ℕ × ℕ => p.1.K) (d := fun p => p.1.d) (μ := fun _ _ => 0)
      (z := fun _ _ => 0) (A := fun _ => 0) (y := fun p => p.2.1) (a := fun p => p.2.2) hK
      (polyT_frame_d.comp (g := fun q : (Frame × ℕ × ℕ) × ℕ × ℕ => (q.1.1, q.2)) (by fun_prop))
      (const 0) (const 0) (const 0) (by fun_prop) (by fun_prop))

/-- The view of line `a` of class `A` (outer view `z`, inner assignment `y`). -/
theorem polyT_lineView :
    PolyT fun p : Frame × ℕ × List ℕ × ℕ × ℕ =>
      listOf p.1.g (p.1.lineShape.mview p.1.piF p.2.1 (getL p.2.2.1) p.2.2.2.1 p.2.2.2.2) := by
  have hN : Unary fun p : Frame × ℕ × List ℕ × ℕ × ℕ => p.1.g := unary_g.comp (by fun_prop)
  unfold getL
  exact listOf' (N := fun p : Frame × ℕ × List ℕ × ℕ × ℕ => p.1.g)
    (w := fun p => (shapeCG p.1.g p.1.lineD).mview p.1.piF p.2.1 (fun b => p.2.2.1.getD b 0)
      p.2.2.2.1 p.2.2.2.2) hN
    (mview' (N := fun p : Frame × ℕ × List ℕ × ℕ × ℕ => p.1.g) (d := fun p => p.1.lineD)
      (μ := fun p => p.1.piF) (z := fun p b => p.2.2.1.getD b 0) (A := fun p => p.2.1)
      (y := fun p => p.2.2.2.1) (a := fun p => p.2.2.2.2) hN
      (polyT_frame_lineD.comp (g := fun q : (Frame × ℕ × List ℕ × ℕ × ℕ) × ℕ × ℕ => (q.1.1, q.2))
        (by fun_prop))
      (polyT_frame_piF.comp (g := fun q : (Frame × ℕ × List ℕ × ℕ × ℕ) × ℕ => (q.1.1, q.2))
        (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

/-- The view of base vertex `v` of line `a` (outer view `w`, inner assignment `y`). -/
theorem polyT_baseView :
    PolyT fun p : Frame × ℕ × List ℕ × ℕ × ℕ =>
      listOf p.1.bN (p.1.baseShape.mview p.1.mu p.2.1 (getL p.2.2.1) p.2.2.2.1 p.2.2.2.2) := by
  have hN : Unary fun p : Frame × ℕ × List ℕ × ℕ × ℕ => p.1.bN := unary_bN.comp (by fun_prop)
  unfold getL
  exact listOf' (N := fun p : Frame × ℕ × List ℕ × ℕ × ℕ => p.1.bN)
    (w := fun p => (shapeCG p.1.bN p.1.bD).mview p.1.mu p.2.1 (fun b => p.2.2.1.getD b 0)
      p.2.2.2.1 p.2.2.2.2) hN
    (mview' (N := fun p : Frame × ℕ × List ℕ × ℕ × ℕ => p.1.bN) (d := fun p => p.1.bD)
      (μ := fun p => p.1.mu) (z := fun p b => p.2.2.1.getD b 0) (A := fun p => p.2.1)
      (y := fun p => p.2.2.2.1) (a := fun p => p.2.2.2.2) hN
      (polyT_frame_bD.comp (g := fun q : (Frame × ℕ × List ℕ × ℕ × ℕ) × ℕ × ℕ => (q.1.1, q.2))
        (by fun_prop))
      (polyT_frame_mu.comp (g := fun q : (Frame × ℕ × List ℕ × ℕ × ℕ) × ℕ => (q.1.1, q.2))
        (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

/-- The view passed by cell `v` of an amplification frame to the outer class function. -/
theorem polyT_cellView :
    PolyT fun p : List (List ℕ) × ℕ × List ℕ × ℕ × List ℕ =>
      listOf (p.2.2.1.length * p.2.2.1.length)
        (cellViewN p.2.2.1.length (tbl p.1) (orientN p.2.2.1.length p.2.1.testBit) p.2.2.2.1
          (getL p.2.2.2.2)) := by
  have hg : Unary fun p : List (List ℕ) × ℕ × List ℕ × ℕ × List ℕ => p.2.2.1.length :=
    Unary.of_length (by fun_prop)
  exact listOf' (N := fun p : List (List ℕ) × ℕ × List ℕ × ℕ × List ℕ =>
      p.2.2.1.length * p.2.2.1.length)
    (w := fun p => cellViewN p.2.2.1.length (tbl p.1) (orientN p.2.2.1.length p.2.1.testBit)
      p.2.2.2.1 (getL p.2.2.2.2)) (hg.mul hg)
    (cellViewN' (g := fun q : (List (List ℕ) × ℕ × List ℕ × ℕ × List ℕ) × ℕ => q.1.2.2.1.length)
      (T := fun q => q.1.1) (o := fun q => orientN q.1.2.2.1.length q.1.2.1.testBit)
      (a := fun q => q.1.2.2.2.1) (w := fun q => q.1.2.2.2.2) (b := fun q => q.2)
      (hg.comp (by fun_prop)) (by fun_prop)
      (orientN' (g := fun q : (List (List ℕ) × ℕ × List ℕ × ℕ × List ℕ) × ℕ => q.1.2.2.1.length)
        (hg.comp (by fun_prop)) (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop))

/-! ### New frames (class counts in unary) -/

theorem polyT_genFrame : PolyT fun p : RCNF × List Unit × ℕ => genFrame p.1 p.2.1.length p.2.2 := by
  have hK : Unary fun p : RCNF × List Unit × ℕ => p.2.1.length := Unary.of_length (by fun_prop)
  have h : PolyT fun p : RCNF × List Unit × ℕ => (genFrame p.1 p.2.1.length p.2.2).rep :=
    inl' (prodMk (by fun_prop) (prodMk hK
      (groupList' (K := fun p : RCNF × List Unit × ℕ => p.2.1.length) (k := fun p => p.2.2) hK
        (by fun_prop))))
  exact PolyT.of_wd h id (fun _ => rfl) (fun _ => rfl)

theorem polyT_sigFrame :
    PolyT fun p : List (List Unit) × ℕ × Frame × ℕ =>
      sigFrame (p.1.map List.length) p.2.1 p.2.2.1 p.2.2.2 := by
  have hK : Unary fun p : List (List Unit) × ℕ × Frame × ℕ => (p.1.map List.length).headD 0 :=
    (Unary.of_length (w := fun p : List (List Unit) × ℕ × Frame × ℕ => p.1.headD [])
      (by fun_prop)).congr fun p => by rcases p with ⟨_ | ⟨u, l⟩, _⟩ <;> rfl
  have h : PolyT fun p : List (List Unit) × ℕ × Frame × ℕ =>
      (sigFrame (p.1.map List.length) p.2.1 p.2.2.1 p.2.2.2).rep :=
    inr' (prodMk (polyT_tableOf_frame.comp (by fun_prop)) (prodMk (by fun_prop) (prodMk hK
      (groupList' (K := fun p : List (List Unit) × ℕ × Frame × ℕ => (p.1.map List.length).headD 0)
        (k := fun p => p.2.2.2) hK (by fun_prop)))))
  exact PolyT.of_wd h id (fun _ => rfl) (fun _ => rfl)

end RingCSP.Alg
