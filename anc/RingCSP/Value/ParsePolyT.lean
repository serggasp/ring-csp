module

public import RingCSP.Value.VDefs
public import RingCSP.Front.PolyTDefs
public import ToTuring.Lib.List3
public import ToTuring.Lib.Table
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

private theorem ParsePolyT_domL_len (dom : List ℕ) (x : ℕ) : len (domL dom x) ≤ len dom + 5 := by
  unfold domL
  rw [List.getD_eq_getElem?_getD]
  cases h : dom[x]? with
  | none => simp [len_nat]
  | some a =>
    have := len_le_of_mem (List.mem_of_getElem? h)
    simp; omega

private theorem ParsePolyT_prodDom_polyT : PolyT fun p : List ℕ × List ℕ => prodDom p.1 p.2 := by
  unfold prodDom
  simp only [List.prod_eq_foldl]
  refine PolyT.foldl_add (l := fun p : List ℕ × List ℕ => p.2.map (domL p.1)) (a := fun _ => 1)
    (g := fun _ c e => c * e) (by unfold domL; fun_prop) (by fun_prop) (by fun_prop)
    ⟨fun n => n + 5, PB.id'.add (PB.const 5), fun x c e he => ?_⟩
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 he
  have h1 := PolyT.len_mul_le c (domL x.1 y)
  have h2 := ParsePolyT_domL_len x.1 y
  have h3 : len x = len x.1 + len x.2 + 2 := len_pair x.1 x.2
  show _ ≤ _ + (len x + 5)
  omega

private theorem ParsePolyT_parseVCon_polyT :
    PolyT fun p : List ℕ × List ℕ => parseVCon p.1 p.2 := by
  have hs : PolyT fun p : List ℕ × List ℕ => (p.2.drop 1).take (p.2.headD 0) := by fun_prop
  have hr2 : PolyT fun p : List ℕ × List ℕ => (p.2.drop 1).drop (p.2.headD 0) := by fun_prop
  have hP : PolyT fun p : List ℕ × List ℕ => prodDom p.1 ((p.2.drop 1).take (p.2.headD 0)) :=
    PolyT.comp (f := fun p : List ℕ × List ℕ => prodDom p.1 p.2)
      (g := fun p : List ℕ × List ℕ => (p.1, (p.2.drop 1).take (p.2.headD 0)))
      ParsePolyT_prodDom_polyT (PolyT.prodMk (by fun_prop) hs)
  have ht : PolyT fun p : List ℕ × List ℕ => min (prodDom p.1 ((p.2.drop 1).take (p.2.headD 0)))
      ((p.2.drop 1).drop (p.2.headD 0)).length := PolyT.min' hP (by fun_prop)
  have h1 : PolyT fun p : List ℕ × List ℕ => ((p.2.drop 1).drop (p.2.headD 0)).take
      (min (prodDom p.1 ((p.2.drop 1).take (p.2.headD 0)))
      ((p.2.drop 1).drop (p.2.headD 0)).length) := PolyT.take ht hr2
  have h2 : PolyT fun p : List ℕ × List ℕ => ((p.2.drop 1).drop (p.2.headD 0)).drop
      (min (prodDom p.1 ((p.2.drop 1).take (p.2.headD 0)))
      ((p.2.drop 1).drop (p.2.headD 0)).length) := PolyT.drop ht hr2
  exact PolyT.prodMk (PolyT.prodMk hs h1) h2

private theorem ParsePolyT_len_take_drop (l : List ℕ) (k : ℕ) :
    len (l.take k) + len (l.drop k) = len l + 2 := by
  have := len_append (l.take k) (l.drop k)
  rw [List.take_append_drop] at this
  omega

private theorem ParsePolyT_len_head (r : List ℕ) :
    len (r.headD 0) + len (r.drop 1) ≤ len r + 2 := by
  cases r with
  | nil => simp [len_nil]; rfl
  | cons a t => simp [len_cons]; omega

private theorem ParsePolyT_len_parseVCon (dom r : List ℕ) :
    len (parseVCon dom r).1 + len (parseVCon dom r).2 ≤ len r + 10 := by
  unfold parseVCon
  simp only [len_pair]
  have h1 := ParsePolyT_len_head r
  have h2 := ParsePolyT_len_take_drop (r.drop 1) (r.headD 0)
  have h4 := ParsePolyT_len_take_drop ((r.drop 1).drop (r.headD 0))
    (min (prodDom dom ((r.drop 1).take (r.headD 0))) ((r.drop 1).drop (r.headD 0)).length)
  omega

private theorem ParsePolyT_loopV_polyT :
    PolyT fun x : List ℕ × ℕ × List ℕ => loopV (parseVCon x.1) x.2.1 x.2.2 := by
  have hp := ParsePolyT_parseVCon_polyT
  have hstep : PolyT fun p : (List ℕ × ℕ × List ℕ) × (List VCon × List ℕ) × Unit =>
      (p.2.1.1 ++ [(parseVCon p.1.1 p.2.1.2).1], (parseVCon p.1.1 p.2.1.2).2) := by
    have h1 : PolyT fun p : (List ℕ × ℕ × List ℕ) × (List VCon × List ℕ) × Unit =>
        parseVCon p.1.1 p.2.1.2 :=
      PolyT.comp (f := fun p : List ℕ × List ℕ => parseVCon p.1 p.2)
        (g := fun p : (List ℕ × ℕ × List ℕ) × (List VCon × List ℕ) × Unit => (p.1.1, p.2.1.2))
        hp (by fun_prop)
    have h2 : PolyT fun p : (List ℕ × ℕ × List ℕ) × (List VCon × List ℕ) × Unit =>
        (parseVCon p.1.1 p.2.1.2).1 := PolyT.comp (f := Prod.fst) (by fun_prop) h1
    have h3 : PolyT fun p : (List ℕ × ℕ × List ℕ) × (List VCon × List ℕ) × Unit =>
        (parseVCon p.1.1 p.2.1.2).2 := PolyT.comp (f := Prod.snd) (by fun_prop) h1
    fun_prop
  unfold loopV
  refine PolyT.foldl_add
    (l := fun x : List ℕ × ℕ × List ℕ => List.replicate (min x.2.1 x.2.2.length) ())
    (a := fun x => (([] : List VCon), x.2.2))
    (g := fun x st _ => (st.1 ++ [(parseVCon x.1 st.2).1], (parseVCon x.1 st.2).2))
    (PolyT.unary_min_length (by fun_prop) (by fun_prop)) (by fun_prop) hstep
    ⟨fun _ => 14, PB.const 14, fun x c e _ => ?_⟩
  obtain ⟨c1, c2⟩ := c
  have h1 := ParsePolyT_len_parseVCon x.1 c2
  have h2 := len_append c1 [(parseVCon x.1 c2).1]
  simp only [len_pair, len_cons, len_nil] at *
  omega

/-- **V10.** -/
theorem parseV_polyT : PolyT parseV := by
  have hL := ParsePolyT_loopV_polyT
  have hL' : PolyT fun l : List ℕ =>
      loopV (parseVCon (((l.drop 1).drop 1).take ((l.drop 1).headD 0)))
        ((((l.drop 1).drop 1).drop ((l.drop 1).headD 0)).headD 0)
        ((((l.drop 1).drop 1).drop ((l.drop 1).headD 0)).drop 1) :=
    PolyT.comp (f := fun x : List ℕ × ℕ × List ℕ => loopV (parseVCon x.1) x.2.1 x.2.2)
      (g := fun l : List ℕ => (((l.drop 1).drop 1).take ((l.drop 1).headD 0),
        (((l.drop 1).drop 1).drop ((l.drop 1).headD 0)).headD 0,
        (((l.drop 1).drop 1).drop ((l.drop 1).headD 0)).drop 1)) hL (by fun_prop)
  have h1 : PolyT fun l : List ℕ =>
      (loopV (parseVCon (((l.drop 1).drop 1).take ((l.drop 1).headD 0)))
        ((((l.drop 1).drop 1).drop ((l.drop 1).headD 0)).headD 0)
        ((((l.drop 1).drop 1).drop ((l.drop 1).headD 0)).drop 1)).1 :=
    PolyT.comp (f := Prod.fst) (by fun_prop) hL'
  have h2 : PolyT fun l : List ℕ => ((l.drop 1).drop 1).take ((l.drop 1).headD 0) := by fun_prop
  have h3 : PolyT fun l : List ℕ => (l.drop 1).headD 0 := by fun_prop
  have h4 : PolyT fun l : List ℕ => l.headD 0 := by fun_prop
  exact PolyT.prodMk h4 (PolyT.prodMk h3 (PolyT.prodMk h2 h1))

end RingCSP.Value
