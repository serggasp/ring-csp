module

public import RingCSP.Unif.UPDefs
public import RingCSP.Alg.PolyTProto
public import RingCSP.Alg.PolyTFrame
public import ToTuring.Lib.Unary
public import ToTuring.Lib.List3

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Alg Groundwork

/-! ### Helpers -/

namespace UPRtPolyT

open Groundwork.PolyT RingCSP.Alg.PolyTProto

private theorem UPRtPolyT_rep : PolyT fun sd : SData => sd.rep :=
  PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)

variable {α : Type} [Enc α]

private theorem UPRtPolyT_sc {sd : α → SData} (h : PolyT sd) : PolyT fun x => (sd x).sc :=
  (snd (snd (snd (UPRtPolyT_rep.comp h)))).congr fun _ => rfl

private theorem UPRtPolyT_dom {sd : α → SData} (h : PolyT sd) : PolyT fun x => (sd x).dom :=
  (fst (snd (snd (UPRtPolyT_rep.comp h)))).congr fun _ => rfl

private theorem UPRtPolyT_m {sd : α → SData} (h : PolyT sd) : PolyT fun x => (sd x).m :=
  (fst (snd (UPRtPolyT_rep.comp h))).congr fun _ => rfl

private theorem UPRtPolyT_d {sd : α → SData} {x : α → ℕ} (h : PolyT sd) (hx : PolyT x) :
    PolyT fun a => (sd a).d (x a) := by
  unfold SData.d; exact getD (UPRtPolyT_dom h) hx (const 1)

private theorem UPRtPolyT_scope {sd : α → SData} {c : α → ℕ} (h : PolyT sd) (hc : PolyT c) :
    PolyT fun a => (sd a).scope (c a) := by
  unfold SData.scope; exact getD (UPRtPolyT_sc h) hc (const [])

/-- `map sd.d` of a list. -/
private theorem UPRtPolyT_mapd {sd : α → SData} {l : α → List ℕ} (h : PolyT sd) (hl : PolyT l) :
    PolyT fun a => (l a).map (sd a).d :=
  map (f := fun a x => (sd a).d x) (UPRtPolyT_d (h.comp (by fun_prop)) (by fun_prop)) hl

private theorem UPRtPolyT_scopeL' {sc : α → List (List ℕ)} {c : α → ℕ} (hsc : PolyT sc) (hc : PolyT c) :
    PolyT fun x => scopeL (sc x) (c x) := by
  unfold scopeL; fun_prop

/-- `linked` with the inner quantifier cut at the number of scopes. -/
private theorem UPRtPolyT_linked_eq (sc : List (List ℕ)) (c c' : ℕ) : linked sc c c' =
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

private theorem UPRtPolyT_linked' {sc : α → List (List ℕ)} {c c' : α → ℕ} (hsc : PolyT sc)
    (hc : PolyT c) (hc' : PolyT c') : PolyT fun x => linked (sc x) (c x) (c' x) := by
  have hm : Unary fun x => min (c' x) (sc x).length :=
    Unary.of_le (Unary.of_length hsc) (min' hc' (length hsc)) fun _ => min_le_right _ _
  have hin : PolyT fun q : (α × ℕ) × ℕ =>
      !decide (c q.1.1 < q.2) || !decide (q.1.2 ∈ scopeL (sc q.1.1) q.2) :=
    or' (not' (decide_lt (hc.comp (g := fun q : (α × ℕ) × ℕ => q.1.1) (by fun_prop))
      (by fun_prop)))
      (not' (decide_mem (b := fun q : (α × ℕ) × ℕ => q.1.2) (by fun_prop)
        (UPRtPolyT_scopeL' (sc := fun q : (α × ℕ) × ℕ => sc q.1.1) (c := fun q => q.2)
          (hsc.comp (g := fun q : (α × ℕ) × ℕ => q.1.1) (by fun_prop)) (by fun_prop))))
  have hall : PolyT fun p : α × ℕ => (List.range (min (c' p.1) (sc p.1).length)).all fun c'' =>
      !decide (c p.1 < c'') || !decide (p.2 ∈ scopeL (sc p.1) c'') :=
    all (f := fun (p : α × ℕ) c'' => !decide (c p.1 < c'') || !decide (p.2 ∈ scopeL (sc p.1) c''))
      hin (range (hm.comp (by fun_prop)))
  have hf := filter (f := fun x y => decide (y ∈ scopeL (sc x) (c' x)) &&
      (List.range (min (c' x) (sc x).length)).all fun c'' =>
        !decide (c x < c'') || !decide (y ∈ scopeL (sc x) c''))
    (and' (decide_mem (b := fun p : α × ℕ => p.2) (by fun_prop)
      (UPRtPolyT_scopeL' (sc := fun p : α × ℕ => sc p.1) (c := fun p => c' p.1)
        (hsc.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
        (hc'.comp (g := fun p : α × ℕ => p.1) (by fun_prop)))) hall) (UPRtPolyT_scopeL' hsc hc)
  exact hf.congr fun x => (UPRtPolyT_linked_eq _ _ _).symm

private theorem UPRtPolyT_linkedN {sc : α → List (List ℕ)} {a b : α → ℕ} (hsc : PolyT sc)
    (ha : PolyT a) (hb : PolyT b) : PolyT fun x => linkedN (sc x) (a x) (b x) :=
  UPRtPolyT_linked' hsc (min' ha hb) (max' ha hb)

private theorem UPRtPolyT_cProd {sd : α → SData} {c : α → ℕ} (h : PolyT sd) (hc : PolyT c) :
    PolyT fun x => cProd (sd x) (c x) := by
  unfold cProd
  exact prodN (UPRtPolyT_mapd h (UPRtPolyT_scope h hc))

private theorem UPRtPolyT_prod_range (sd : SData) : ∀ c : ℕ,
    ((List.range c).map (cProd sd)).prod =
      ((List.range (min c sd.sc.length)).map (cProd sd)).prod
  | 0 => by simp
  | c + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, UPRtPolyT_prod_range sd c]
    by_cases h : c < sd.sc.length
    · rw [min_eq_left (by omega : c + 1 ≤ sd.sc.length), min_eq_left (by omega : c ≤ sd.sc.length),
        List.range_succ, List.map_append, List.prod_append]
    · have h1 : cProd sd c = 1 := by
        simp [cProd, SData.scope, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : sd.sc.length ≤ c)]
      rw [min_eq_right (by omega : sd.sc.length ≤ c + 1), min_eq_right (by omega : sd.sc.length ≤ c)]
      simp [h1]

private theorem UPRtPolyT_rangeProd {sd : α → SData} {c : α → ℕ} (h : PolyT sd) (hc : PolyT c) :
    PolyT fun x => ((List.range (c x)).map (cProd (sd x))).prod := by
  have hm : Unary fun x => min (c x) (sd x).sc.length :=
    Unary.of_le (Unary.of_length (UPRtPolyT_sc h)) (min' hc (length (UPRtPolyT_sc h)))
      fun _ => min_le_right _ _
  have hp := prodN (map (f := fun x c' => cProd (sd x) c')
    (UPRtPolyT_cProd (h.comp (by fun_prop)) (by fun_prop)) (range hm))
  exact hp.congr fun x => (UPRtPolyT_prod_range _ _).symm

end UPRtPolyT

open UPRtPolyT Groundwork.PolyT RingCSP.Alg.PolyTProto

theorem polyT_edgeS : PolyT fun p : SData × ℕ × ℕ => edgeS p.1 p.2.1 p.2.2 := by
  unfold edgeS
  exact prodN (UPRtPolyT_mapd (by fun_prop)
    (UPRtPolyT_linkedN (UPRtPolyT_sc (by fun_prop)) (by fun_prop) (by fun_prop)))

theorem polyT_cProd : PolyT fun p : SData × ℕ => cProd p.1 p.2 :=
  UPRtPolyT_cProd (by fun_prop) (by fun_prop)

theorem polyT_digitsS : PolyT fun p : SData × ℕ × ℕ => digitsS p.1 p.2.1 p.2.2 := by
  unfold digitsS
  have hs : PolyT fun p : SData × ℕ × ℕ => p.1.scope p.2.1 :=
    UPRtPolyT_scope (by fun_prop) (by fun_prop)
  have hds : PolyT fun p : SData × ℕ × ℕ => (p.1.scope p.2.1).map p.1.d :=
    UPRtPolyT_mapd (by fun_prop) hs
  have hm : PolyT fun q : (SData × ℕ × ℕ) × ℕ =>
      mrDigit ((q.1.1.scope q.1.2.1).map q.1.1.d) q.1.2.2 q.2 :=
    mrDigit_polyT.comp (g := fun q : (SData × ℕ × ℕ) × ℕ =>
      ((q.1.1.scope q.1.2.1).map q.1.1.d, q.1.2.2, q.2))
      (prodMk (hds.comp (by fun_prop)) (by fun_prop))
  exact map (f := fun (p : SData × ℕ × ℕ) i => mrDigit ((p.1.scope p.2.1).map p.1.d) p.2.2 i)
    hm (range (Unary.of_length hs))

theorem polyT_agreeS :
    PolyT fun p : SData × ℕ × List ℕ × ℕ => agreeS p.1 p.2.1 (getL p.2.2.1) p.2.2.2 := by
  unfold agreeS getL
  -- context `(p, b)` for the outer loop, `((p, b), i)` for the inner one
  have hsd2 : PolyT fun q : (SData × ℕ × List ℕ × ℕ) × ℕ => q.1.1 := by fun_prop
  have hL : PolyT fun q : (SData × ℕ × List ℕ × ℕ) × ℕ => linkedN q.1.1.sc q.1.2.1 q.2 :=
    UPRtPolyT_linkedN (UPRtPolyT_sc hsd2) (by fun_prop) (by fun_prop)
  have hLd : PolyT fun q : (SData × ℕ × List ℕ × ℕ) × ℕ =>
      (linkedN q.1.1.sc q.1.2.1 q.2).map q.1.1.d := UPRtPolyT_mapd hsd2 hL
  have hS : PolyT fun q : (SData × ℕ × List ℕ × ℕ) × ℕ => q.1.1.scope q.1.2.1 :=
    UPRtPolyT_scope hsd2 (by fun_prop)
  have hSd : PolyT fun q : (SData × ℕ × List ℕ × ℕ) × ℕ => (q.1.1.scope q.1.2.1).map q.1.1.d :=
    UPRtPolyT_mapd hsd2 hS
  have hw : PolyT fun q : (SData × ℕ × List ℕ × ℕ) × ℕ => q.1.2.2.1.getD q.2 0 := by fun_prop
  have hin : PolyT fun r : ((SData × ℕ × List ℕ × ℕ) × ℕ) × ℕ =>
      mrDigit ((linkedN r.1.1.1.sc r.1.1.2.1 r.1.2).map r.1.1.1.d) (r.1.1.2.2.1.getD r.1.2 0) r.2 ==
        mrDigit ((r.1.1.1.scope r.1.1.2.1).map r.1.1.1.d) r.1.1.2.2.2
          ((r.1.1.1.scope r.1.1.2.1).idxOf ((linkedN r.1.1.1.sc r.1.1.2.1 r.1.2).getD r.2 0)) := by
    have h1 := mrDigit_polyT.comp (g := fun r : ((SData × ℕ × List ℕ × ℕ) × ℕ) × ℕ =>
      ((linkedN r.1.1.1.sc r.1.1.2.1 r.1.2).map r.1.1.1.d, r.1.1.2.2.1.getD r.1.2 0, r.2))
      (prodMk (hLd.comp (by fun_prop)) (prodMk (hw.comp (by fun_prop)) (by fun_prop)))
    have hidx : PolyT fun r : ((SData × ℕ × List ℕ × ℕ) × ℕ) × ℕ =>
        (r.1.1.1.scope r.1.1.2.1).idxOf ((linkedN r.1.1.1.sc r.1.1.2.1 r.1.2).getD r.2 0) :=
      idxOf (getD (hL.comp (by fun_prop)) (by fun_prop) (const 0)) (hS.comp (by fun_prop))
    have h2 := mrDigit_polyT.comp (g := fun r : ((SData × ℕ × List ℕ × ℕ) × ℕ) × ℕ =>
      ((r.1.1.1.scope r.1.1.2.1).map r.1.1.1.d, r.1.1.2.2.2,
        (r.1.1.1.scope r.1.1.2.1).idxOf ((linkedN r.1.1.1.sc r.1.1.2.1 r.1.2).getD r.2 0)))
      (prodMk (hSd.comp (by fun_prop)) (prodMk (by fun_prop) hidx))
    exact beq' h1 h2
  have hinner := all (f := fun (q : (SData × ℕ × List ℕ × ℕ) × ℕ) i =>
      mrDigit ((linkedN q.1.1.sc q.1.2.1 q.2).map q.1.1.d) (q.1.2.2.1.getD q.2 0) i ==
        mrDigit ((q.1.1.scope q.1.2.1).map q.1.1.d) q.1.2.2.2
          ((q.1.1.scope q.1.2.1).idxOf ((linkedN q.1.1.sc q.1.2.1 q.2).getD i 0)))
    hin (range (Unary.of_length hL))
  have hb := or' (beq' (f := fun q : (SData × ℕ × List ℕ × ℕ) × ℕ => q.2)
    (g := fun q => q.1.2.1) (by fun_prop) (by fun_prop)) hinner
  exact all hb (range (Unary.of_length (UPRtPolyT_sc (by fun_prop))))

theorem polyT_blockS : PolyT fun p : List Unit × SData × ℕ => blockS p.1.length p.2.1 p.2.2 := by
  have hg : Unary fun p : List Unit × SData × ℕ => p.1.length := Unary.of_length (by fun_prop)
  have hT : PolyT fun p : List Unit × SData × ℕ => Dtot p.2.1 := by
    unfold Dtot; exact UPRtPolyT_rangeProd (by fun_prop) (UPRtPolyT_m (by fun_prop))
  have hP : PolyT fun p : List Unit × SData × ℕ => Dpre p.2.1 p.2.2 := by
    unfold Dpre; exact UPRtPolyT_rangeProd (by fun_prop) (by fun_prop)
  have hPg : PolyT fun p : List Unit × SData × ℕ => Dpre p.2.1 p.2.2 ^ p.1.length :=
    pow_unary hP hg
  have hk : Unary fun q : (List Unit × SData × ℕ) × ℕ => min q.2 q.1.1.length :=
    Unary.of_le (hg.comp (by fun_prop)) (min' (by fun_prop) (hg.poly.comp (by fun_prop)))
      fun _ => min_le_right _ _
  have hTk : PolyT fun q : (List Unit × SData × ℕ) × ℕ => Dtot q.1.2.1 ^ min q.2 q.1.1.length :=
    pow_unary (hT.comp (by fun_prop)) hk
  have hf := filter (f := fun (p : List Unit × SData × ℕ) k =>
      decide (Dtot p.2.1 ^ min k p.1.length ≤ Dpre p.2.1 p.2.2 ^ p.1.length))
    (decide_le hTk (hPg.comp (by fun_prop))) (range (hg.add (Unary.const 1)))
  have h := ite' (c := fun p : List Unit × SData × ℕ => Dtot p.2.1 ≤ 1) (decide_le hT (const 1))
    (const 0) (min' (sub hg.poly (const 1)) (sub (length hf) (const 1)))
  refine h.congr fun p => ?_
  unfold blockS
  congr 4
  refine List.filter_congr fun k hk => ?_
  rw [List.mem_range] at hk
  rw [min_eq_left (by omega)]

end RingCSP.Unif
