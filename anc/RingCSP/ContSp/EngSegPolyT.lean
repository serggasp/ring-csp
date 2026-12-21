module

public import RingCSP.ContSp.EngSegDefs
public import RingCSP.UnifSeg.SPNodePolyT
public import RingCSP.UnifSeg.SPChildPolyT
public import RingCSP.UnifSeg.SPTopPolyT
public import RingCSP.Cont.EPolyT

@[expose] public section

namespace RingCSP.ContSp

open RingCSP.Alg RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont Groundwork

section E2Priv

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Value Groundwork.PolyT

variable {α : Type} [Enc α]

namespace E2

private theorem E2_prodN {l : α → List ℕ} (hl : PolyT l) : PolyT fun x => (l x).prod := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  have h : PolyT fun x => (l x).foldr (fun e c => e * c) 1 :=
    foldr_add (g := fun _ e c => e * c) hl (by fun_prop) (by fun_prop)
      ⟨b, hb, fun x c e he => (len_mul_le e c).trans (by have := hfb x e he; omega)⟩
  exact h.congr fun x => by rw [List.prod_eq_foldr]

private theorem E2_optSum_eq (l : List (Option ℕ)) :
    optSum l = if l.all (·.isSome) then some (l.map (·.getD 0)).sum else none := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    rcases o with _ | a
    · simp [optSum]
    · by_cases h : l.all (·.isSome) = true
      · simp only [ih, h, ite_true, optSum, List.all_cons, Option.isSome_some, Bool.true_and,
          List.map_cons, Option.getD_some, List.sum_cons]
      · simp only [ih, h, optSum, List.all_cons, Option.isSome_some, Bool.true_and]
        simp

private theorem E2_optSum {l : α → List (Option ℕ)} (hl : PolyT l) :
    PolyT fun x => optSum (l x) := by
  have h : PolyT fun x => if (l x).all (·.isSome) = true then some ((l x).map (·.getD 0)).sum
      else none := by
    refine ite' (decide_eq_true (all (f := fun _ (o : Option ℕ) => o.isSome) (by fun_prop) hl))
      (some' (sum (map (f := fun _ (o : Option ℕ) => o.getD 0) (by fun_prop) hl))) (const none)
  exact h.congr fun x => by rw [E2_optSum_eq]

private theorem E2_rep : PolyT fun sd : SData => sd.rep :=
  PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)

private theorem E2_ofRep {g : α → SData} (h : PolyT fun x => (g x).rep) : PolyT g :=
  PolyT.of_wd h id (fun _ => rfl) (fun _ => rfl)

private theorem E2_dom {g : α → SData} (h : PolyT g) : PolyT fun x => (g x).dom :=
  ((fst (snd (snd E2_rep))).congr fun _ => rfl).comp h

private theorem E2_KV {g : α → SData} (h : PolyT g) : PolyT fun x => KV (g x) := by
  unfold KV
  exact add (sum (map (f := fun _ (x : ℕ) => Nat.size x) (size' (by fun_prop)) (E2_dom h)))
    (const 1)

private theorem E2_KV_unary {g : α → SData} (h : PolyT g) : Unary fun x => KV (g x) := by
  have hl : Unary fun x => ((g x).dom.flatMap Nat.bits).length :=
    Unary.of_length (flatMap (f := fun _ (d : ℕ) => Nat.bits d) (bits (by fun_prop))
      (E2_dom h))
  refine Unary.of_le (Unary.add hl (Unary.const 1)) (E2_KV h) fun x => ?_
  unfold KV
  rw [List.length_flatMap]
  simp [Nat.size_eq_bits_len]

end E2

open E2

/-! ### The selector -/

private theorem E2_effSc {d s : α → List ℕ} (hd : PolyT d) (hs : PolyT s) :
    PolyT fun x => effSc (d x) (s x) := by
  unfold effSc
  exact filter (f := fun x (y : ℕ) => decide (2 ≤ (d x).getD y 1))
    (decide_le (const 2) (getD (hd.comp (by fun_prop)) (by fun_prop) (const 1))) hs

private theorem E2_keptC : PolyT fun b : BCsp => keptC b := by
  unfold keptC BCsp.m BCsp.scope BCsp.dom BCsp.sc
  refine filter (f := fun (b : BCsp) (k : ℕ) => !(effSc b.2.1 (b.2.2.1.getD k [])).isEmpty)
    (not' (isEmpty (E2_effSc (by fun_prop) (by fun_prop))))
    (range (Unary.of_length (by fun_prop)))

private theorem E2_constC : PolyT fun b : BCsp => constC b := by
  unfold constC BCsp.m BCsp.scope BCsp.dom BCsp.sc
  refine filter (f := fun (b : BCsp) (k : ℕ) => (effSc b.2.1 (b.2.2.1.getD k [])).isEmpty)
    (isEmpty (E2_effSc (by fun_prop) (by fun_prop)))
    (range (Unary.of_length (by fun_prop)))

private theorem E2_a0 (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    PolyT fun b : BCsp => a0 ev b := by
  unfold a0
  refine E2_optSum (map (f := fun (b : BCsp) (k : ℕ) => ev b.dat k ((b.scope k).map fun _ => 0))
    ?_ E2_constC)
  unfold BCsp.dat BCsp.scope BCsp.sc
  exact hev.comp (prodMk (by fun_prop) (prodMk (by fun_prop)
    (map (f := fun _ (_ : ℕ) => (0 : ℕ)) (const 0) (by fun_prop))))

private theorem E2_keptV : PolyT fun b : BCsp => keptV b := by
  unfold keptV BCsp.n BCsp.domAt BCsp.dom BCsp.sc
  refine filter (f := fun (b : BCsp) (x : ℕ) =>
      decide (2 ≤ b.2.1.getD x 1) && b.2.2.1.any fun s => s.contains x)
    (and' (decide_le (const 2) (by fun_prop))
      (any (f := fun (p : BCsp × ℕ) (s : List ℕ) => s.contains p.2)
        (contains (by fun_prop) (by fun_prop)) (by fun_prop)))
    (range (Unary.of_length (by fun_prop)))

private theorem E2_freeF : PolyT fun b : BCsp => freeF b := by
  unfold freeF
  refine E2_prodN (map (f := fun (b : BCsp) (x : ℕ) => b.domAt x) ?_ ?_)
  · unfold BCsp.domAt BCsp.dom; fun_prop
  · refine filter (f := fun (b : BCsp) (x : ℕ) => !(keptV b).contains x)
      (not' (contains (by fun_prop) (E2_keptV.comp (by fun_prop)))) ?_
    unfold BCsp.n BCsp.dom
    exact range (Unary.of_length (by fun_prop))

private theorem E2_redSD : PolyT fun b : BCsp => redSD b := by
  have hX := E2_keptV
  have hC := E2_keptC
  have hsc : PolyT fun b : BCsp => (keptC b).map fun k =>
      (List.range (keptV b).length).filter fun i => (b.scope k).contains ((keptV b).getD i 0) := by
    refine map (f := fun (b : BCsp) (k : ℕ) =>
      (List.range (keptV b).length).filter fun i => (b.scope k).contains ((keptV b).getD i 0)) ?_ hC
    have hX' : PolyT fun p : BCsp × ℕ => keptV p.1 := hX.comp (fst id')
    refine filter (f := fun (p : BCsp × ℕ) (i : ℕ) => (p.1.scope p.2).contains ((keptV p.1).getD i 0))
      ?_ (range (Unary.of_length hX'))
    unfold BCsp.scope BCsp.sc
    exact contains (getD (hX'.comp (by fun_prop)) (by fun_prop) (const 0)) (by fun_prop)
  refine E2_ofRep ?_
  unfold redSD SData.rep
  refine prodMk (length hX) (prodMk (length hC) (prodMk ?_ hsc))
  refine map (f := fun (b : BCsp) (x : ℕ) => b.domAt x) ?_ hX
  unfold BCsp.domAt BCsp.dom; fun_prop

private theorem E2_eSel (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    PolyT (eSel ev) := by
  have hD : Unary fun b : BCsp => b.D + 1 := by
    unfold BCsp.D BCsp.deg; exact Unary.add (Unary.of_length (by fun_prop)) (Unary.const 1)
  have hz : PolyT fun b : BCsp => (List.range (b.D + 1)).map fun _ => (0 : ℕ) :=
    map (f := fun _ _ => (0 : ℕ)) (const 0) (range hD)
  have hsd := E2_redSD
  have hK := E2_KV hsd
  have hS : PolyT fun p : BCsp × ℕ =>
      if p.1.D < p.2 then (.inl ((List.range (p.1.D + 1)).map fun _ => (0 : ℕ)) : List ℕ ⊕ EPrep)
      else if (keptC p.1).isEmpty then
        .inl ((List.range (p.1.D + 1)).map fun e => if e = p.2 then freeF p.1 else 0)
      else .inr (redSD p.1, p.1.dat, p.1.dom, p.1.sc, keptC p.1, KV (redSD p.1),
        KV (redSD p.1) * (p.1.D - p.2 + 1), p.1.deg, p.2, freeF p.1) := by
    have hD' : PolyT fun p : BCsp × ℕ => p.1.D := by
      unfold BCsp.D BCsp.deg; fun_prop
    refine ite' (decide_lt hD' (snd id')) (inl' (hz.comp (fst id'))) ?_
    refine ite' (decide_eq_true (isEmpty (E2_keptC.comp (fst id')))) ?_ ?_
    · refine inl' (map (f := fun (p : BCsp × ℕ) (e : ℕ) => if e = p.2 then freeF p.1 else 0)
        (ite' (decide_eq (snd id') (by fun_prop)) (E2_freeF.comp (by fun_prop)) (const 0))
        (range (hD.comp (fst id'))))
    · unfold BCsp.dat BCsp.dom BCsp.sc BCsp.deg
      unfold BCsp.D BCsp.deg at hD'
      refine inr' (prodMk (hsd.comp (fst id')) (prodMk (by fun_prop) (prodMk (by fun_prop)
        (prodMk (by fun_prop) (prodMk (E2_keptC.comp (fst id')) (prodMk (hK.comp (fst id'))
        (prodMk (mul (hK.comp (fst id')) (add (sub hD' (snd id')) (const 1)))
        (prodMk (by fun_prop) (prodMk (snd id') (E2_freeF.comp (fst id')))))))))))
  have h : PolyT fun b : BCsp => (a0 ev b).elim
      (.inl ((List.range (b.D + 1)).map fun _ => (0 : ℕ)) : List ℕ ⊕ EPrep)
      (fun a => if b.D < a then (.inl ((List.range (b.D + 1)).map fun _ => (0 : ℕ)))
        else if (keptC b).isEmpty then
          .inl ((List.range (b.D + 1)).map fun e => if e = a then freeF b else 0)
        else .inr (redSD b, b.dat, b.dom, b.sc, keptC b, KV (redSD b),
          KV (redSD b) * (b.D - a + 1), b.deg, a, freeF b)) :=
    optionElim (E2_a0 ev hev) (inl' hz) hS
  refine h.congr fun b => ?_
  unfold eSel
  rcases a0 ev b with _ | a
  · simp [List.map_const']
  · simp only [Option.elim_some, List.map_const', List.length_range, List.isEmpty_iff]

/-! ### The emitter's word -/

private theorem E2_encNats : PolyT encNats := by
  have h1 : PolyT encNat := by
    unfold encNat
    exact append (flatMap (f := fun _ (b : Bool) => [true, b]) (by fun_prop) (bits id'))
      (by fun_prop)
  unfold encNats
  exact flatMap (f := fun _ (k : ℕ) => encNat k) (h1.comp (by fun_prop)) (by fun_prop)

private theorem E2_sdNats : PolyT sdNats := by
  have h : PolyT fun r : SDataRep =>
      [r.1, r.2.1] ++ r.2.2.1 ++ (r.2.2.2.map fun s => s.length :: s).flatten :=
    append (append (cons' (by fun_prop) (cons' (by fun_prop) (const []))) (by fun_prop))
      (flatten (map (f := fun _ (s : List ℕ) => s.length :: s) (cons' (length (by fun_prop))
        (by fun_prop)) (by fun_prop)))
  exact (h.comp E2_rep).congr fun _ => rfl

private theorem E2_eWord : PolyT eWord := by
  unfold eWord EPrep.sd
  exact E2_encNats.comp (E2_sdNats.comp (by fun_prop))
private theorem E2_Kunary : Unary fun p : EPrep => p.K := by
  have hKV : Unary fun p : EPrep => KV p.1 := E2_KV_unary (by fun_prop)
  refine Unary.of_le hKV ?_ fun p => min_le_right _ _
  unfold EPrep.K EPrep.sd
  exact min' (by fun_prop) hKV.poly

private theorem E2_Nunary : Unary fun p : EPrep => p.N := by
  have hKV : Unary fun p : EPrep => KV p.1 := E2_KV_unary (by fun_prop)
  have hD : Unary fun p : EPrep => p.D + 1 := by
    unfold EPrep.D EPrep.deg
    exact Unary.add (Unary.of_length (by fun_prop)) (Unary.const 1)
  have hM := Unary.mul hKV hD
  refine Unary.of_le hM ?_ fun p => min_le_right _ _
  unfold EPrep.N EPrep.sd
  exact min' (by fun_prop) hM.poly

private theorem E2_qVals : PolyT fun z : EPrep × UO => qVals z.1 z.2 := by
  unfold qVals EPrep.sc EPrep.kc EPrep.dom
  have hs : PolyT fun z : EPrep × UO => z.1.2.2.2.1.getD (z.1.2.2.2.2.1.getD z.2.1 0) [] := by
    fun_prop
  refine map (f := fun (z : EPrep × UO) (x : ℕ) => if 2 ≤ z.1.2.2.1.getD x 1 then
      z.2.2.getD ((effSc z.1.2.2.1 (z.1.2.2.2.1.getD (z.1.2.2.2.2.1.getD z.2.1 0) [])).countP
        (· < x)) 0 else 0) ?_ hs
  refine ite' (decide_le (const 2) (by fun_prop)) (getD (by fun_prop) ?_ (const 0)) (const 0)
  exact countP (f := fun (p : (EPrep × UO) × ℕ) (y : ℕ) => decide (y < p.2))
    (decide_lt (by fun_prop) (by fun_prop)) (E2_effSc (by fun_prop) (hs.comp (by fun_prop)))

private theorem E2_eOr (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    PolyT fun z : EPrep × UO => eOr ev z.1 z.2 := by
  have hr : PolyT fun z : EPrep × UO => redEv ev z.1 z.2 := by
    unfold redEv
    refine hev.comp (prodMk ?_ (prodMk ?_ E2_qVals))
    · fun_prop
    · exact getD (by unfold EPrep.kc; fun_prop) (by fun_prop) (const 0)
  have hK : PolyT fun p : (EPrep × UO) × ℕ => p.1.1.K * p.2 :=
    mul (E2_Kunary.poly.comp (by fun_prop)) (by fun_prop)
  have hN : Unary fun p : (EPrep × UO) × ℕ => p.1.1.N := E2_Nunary.comp (by fun_prop)
  have hE : PolyT fun p : (EPrep × UO) × ℕ =>
      2 ^ (if p.1.1.K * p.2 < p.1.1.N then p.1.1.K * p.2 else 0) := by
    refine two_pow (Unary.of_le hN (ite' (decide_lt hK hN.poly) hK (const 0)) fun p => ?_)
    split_ifs with h
    · exact h.le
    · exact Nat.zero_le _
  have h : PolyT fun z : EPrep × UO => (redEv ev z.1 z.2).elim 0 fun a =>
      if z.1.K * a < z.1.N then 2 ^ (if z.1.K * a < z.1.N then z.1.K * a else 0) else 0 :=
    optionElim hr (const 0) (ite' (decide_lt hK hN.poly) hE (const 0))
  refine h.congr fun z => ?_
  unfold eOr
  rcases redEv ev z.1 z.2 with _ | a
  · rfl
  · simp only [Option.elim_some]
    split_ifs <;> rfl

/-! ### Extraction -/

private theorem E2_ePost : PolyT ePost := by
  have hK : Unary fun q : EPrep × ℕ => q.1.K := E2_Kunary.comp (by fun_prop)
  have hD : PolyT fun q : EPrep × ℕ => q.1.D := by
    unfold EPrep.D EPrep.deg; fun_prop
  have hDu : Unary fun q : EPrep × ℕ => q.1.D + 1 := by
    unfold EPrep.D EPrep.deg; exact Unary.add (Unary.of_length (by fun_prop)) (Unary.const 1)
  have ha : PolyT fun q : EPrep × ℕ => q.1.a0 := by unfold EPrep.a0; fun_prop
  have hF : PolyT fun q : EPrep × ℕ => q.1.F := by unfold EPrep.F; fun_prop
  have hDa : Unary fun q : EPrep × ℕ => q.1.D - q.1.a0 + 1 :=
    Unary.of_le hDu (add (sub hD ha) (const 1)) fun q => by omega
  have hdig : PolyT fun q : EPrep × ℕ => digitsK q.1.K (q.1.D - q.1.a0) q.2 := by
    unfold digitsK
    refine map (f := fun (q : EPrep × ℕ) (e : ℕ) => q.2 / 2 ^ (q.1.K * e) % 2 ^ q.1.K) ?_ (range hDa)
    exact mod (div_pow (by fun_prop) (const 2) (mul (hK.poly.comp (by fun_prop)) (by fun_prop)))
      (two_pow (hK.comp (by fun_prop)))
  unfold ePost
  refine map (f := fun (q : EPrep × ℕ) (e : ℕ) => if q.1.a0 ≤ e then
      q.1.F * (digitsK q.1.K (q.1.D - q.1.a0) q.2).getD (e - q.1.a0) 0 else 0) ?_ (range hDu)
  exact ite' (decide_le (ha.comp (by fun_prop)) (by fun_prop))
    (mul (hF.comp (by fun_prop)) (getD (hdig.comp (by fun_prop))
      (sub (by fun_prop) (ha.comp (by fun_prop))) (const 0))) (const 0)

end E2Priv

open E2

/-- The tree data of `toTS (uTreeS c1 cp) lf` are polynomial-time (the hypotheses of
`evalM_isPolyT`). -/
theorem toTS_polyT {E : Type} [Enc E] [HasSize E] [Carried E] (c1 cp : ℕ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default)
    (lf : E → UO → ℤ) (hlf : PolyT fun p : E × UO => lf p.1 p.2) :
    PolyT (fun x : E × SNode => ((toTS (uTreeS c1 cp) lf).kind x).idx) ∧
      PolyT (toTS (uTreeS c1 cp) lf).arity ∧
      PolyT (fun p : (E × SNode) × ℕ => (toTS (uTreeS c1 cp) lf).child p.1 p.2) ∧
      PolyT (toTS (uTreeS c1 cp) lf).leaf ∧
      PolyT (fun p : (E × SNode) × ℕ => (toTS (uTreeS c1 cp) lf).score p.1 p.2) := by
  open Groundwork.PolyT in
  have hk : PolyT fun x : E × SNode => ((uTreeS c1 cp).kind x.2).idx :=
    (polyT_kindS c1 cp).comp (snd id')
  have hkt : ∀ u : UKind, (toKind u).idx = if u.idx ≤ 1 then u.idx else if u.idx ≤ 3 then 2 else 3 := by
    intro u; cases u <;> rfl
  have hev3 : ∀ u : UKind, (u = .eval) ↔ u.idx = 3 := by
    intro u; cases u <;> simp [UKind.idx]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (ite' (decide_le hk (const 1)) hk (ite' (decide_le hk (const 3)) (const 2)
      (const 3))).congr fun x => ?_
    simp only [toTS, hkt]
  · exact ((polyT_arityS c1 cp).comp (snd id')).congr fun _ => rfl
  · refine (prodMk (fst (fst id'))
      ((polyT_childS c1 cp htab).comp (g := fun p : (E × SNode) × ℕ => (p.1.2, p.2))
        (prodMk (snd (fst id')) (snd id')))).congr fun _ => rfl
  · refine (ite' (decide_eq hk (const 3))
      (hlf.comp (g := fun x : E × SNode => (x.1, (uTreeS c1 cp).ev x.2))
        (prodMk (fst id') ((polyT_evS c1 cp).comp (snd id'))))
      ((polyT_cvalS c1 cp).comp (snd id'))).congr fun x => ?_
    simp only [toTS, hev3]
  · exact ((polyT_scoreS c1 cp).comp (g := fun p : (E × SNode) × ℕ => (p.1.2, p.2))
      (prodMk (snd (fst id')) (snd id'))).congr fun _ => rfl

/-- The generic streaming core is `IsPolyT`. -/
theorem segEvalM_isPolyT {E : Type} [Enc E] [HasSize E] [Carried E] (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default)
    (w : E → List Bool) (hw : PolyT w) (md : E → ℕ) (hmd : PolyT md)
    (lf : E → UO → ℤ) (hlf : PolyT fun p : E × UO => lf p.1 p.2) :
    Nonempty (IsPolyT (segEvalM c1 cp x0 w md lf)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := toTS_polyT c1 cp htab lf hlf
  obtain ⟨hT⟩ := TreeSpec.evalM_isPolyT (toTS (uTreeS c1 cp) lf) h1 h2 h3 h4 h5
  have : IsPolyT (toTS (uTreeS c1 cp) lf).evalM := hT
  have hin : PolyT (segIn x0 cp w md) := by
    unfold segIn segRoot
    exact PolyT.prodMk hmd (PolyT.prodMk PolyT.id' ((polyT_topS x0 cp hx).comp hw))
  unfold segEvalM
  exact ⟨IsPolyT.mapIn hin⟩

/-- **E2.** The streaming engine is `IsPolyT` (same hypotheses as `engM_isPolyT`, and `1 ≤ x0`). -/
theorem engSegM_isPolyT (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default)
    (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    Nonempty (IsPolyT (engSegM c1 cp x0 ev)) := by
  obtain ⟨hC⟩ := segEvalM_isPolyT c1 cp x0 hx htab eWord E2_eWord eMod
    (by unfold eMod; exact PolyT.two_pow E2_Nunary) (eLf ev)
    (by unfold eLf; exact PolyT.natCast (E2_eOr ev hev))
  have : IsPolyT (engSegCore c1 cp x0 ev) := hC
  have : IsPolyT (Stepped.ofFun ePost) := IsPolyT.ofFun E2_ePost
  have : IsPolyT (Stepped.bind (engSegCore c1 cp x0 ev) (Stepped.ofFun ePost)) := IsPolyT.bind
  have : IsPolyT (Stepped.ofFun (id : List ℕ → List ℕ)) := IsPolyT.ofFun PolyT.id'
  unfold engSegM
  exact ⟨IsPolyT.branch (E2_eSel ev hev)⟩

end RingCSP.ContSp
