module

public import RingCSP.Chrom.ChDefs
public import RingCSP.Group3.Decode
public import RingCSP.Front.OutPolyT
public import RingCSP.Value.ParsePolyT

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private theorem SelPolyT_len_head (r : List ℕ) :
    len (r.headD 0) + len (r.drop 1) ≤ len r + 2 := by
  cases r with
  | nil => simp [len_nil]; rfl
  | cons a t => simp [len_cons]; omega

private theorem SelPolyT_len_parsePair (r : List ℕ) :
    len (parsePair r).1 + len (parsePair r).2 ≤ len r + 10 := by
  unfold parsePair
  simp only [len_pair]
  have h1 := SelPolyT_len_head r
  have h2 := SelPolyT_len_head (r.drop 1)
  rw [List.drop_drop] at h2
  simp only [Nat.reduceAdd] at h2
  omega

private theorem SelPolyT_loopV_polyT :
    PolyT fun x : ℕ × List ℕ => loopV parsePair x.1 x.2 := by
  have hp : PolyT parsePair := by unfold parsePair; fun_prop
  have hstep : PolyT fun p : (ℕ × List ℕ) × (List (ℕ × ℕ) × List ℕ) × Unit =>
      (p.2.1.1 ++ [(parsePair p.2.1.2).1], (parsePair p.2.1.2).2) := by
    have h1 : PolyT fun p : (ℕ × List ℕ) × (List (ℕ × ℕ) × List ℕ) × Unit =>
        parsePair p.2.1.2 := PolyT.comp (f := parsePair) hp (by fun_prop)
    have h2 : PolyT fun p : (ℕ × List ℕ) × (List (ℕ × ℕ) × List ℕ) × Unit =>
        (parsePair p.2.1.2).1 := PolyT.comp (f := Prod.fst) (by fun_prop) h1
    have h3 : PolyT fun p : (ℕ × List ℕ) × (List (ℕ × ℕ) × List ℕ) × Unit =>
        (parsePair p.2.1.2).2 := PolyT.comp (f := Prod.snd) (by fun_prop) h1
    fun_prop
  unfold loopV
  refine PolyT.foldl_add
    (l := fun x : ℕ × List ℕ => List.replicate (min x.1 x.2.length) ())
    (a := fun x => (([] : List (ℕ × ℕ)), x.2))
    (g := fun _ st _ => (st.1 ++ [(parsePair st.2).1], (parsePair st.2).2))
    (PolyT.unary_min_length (by fun_prop) (by fun_prop)) (by fun_prop) hstep
    ⟨fun _ => 14, PB.const 14, fun x c e _ => ?_⟩
  obtain ⟨c1, c2⟩ := c
  have h1 := SelPolyT_len_parsePair c2
  have h2 := len_append c1 [(parsePair c2).1]
  simp only [len_pair, len_cons, len_nil] at *
  omega

private theorem SelPolyT_parseG_polyT : PolyT parseG := by
  have hL : PolyT fun l : List ℕ => (loopV parsePair ((l.drop 1).headD 0) (l.drop 2)).1 :=
    PolyT.comp (f := Prod.fst) (by fun_prop)
      (PolyT.comp (f := fun x : ℕ × List ℕ => loopV parsePair x.1 x.2)
        (g := fun l : List ℕ => ((l.drop 1).headD 0, l.drop 2)) SelPolyT_loopV_polyT (by fun_prop))
  unfold parseG
  exact PolyT.prodMk (by fun_prop) hL

/-- **H18a.** -/
theorem compact_polyT : PolyT compact := by
  unfold compact renum idxIn endpts
  fun_prop

/-- **H18b.** -/
theorem chSel_polyT : PolyT chSel := by
  have hP : PolyT fun w : List Bool => parseG (RingCSP.Group3.decNats w) :=
    PolyT.comp SelPolyT_parseG_polyT RingCSP.Group3.decNats_polyT
  have hC : PolyT fun w : List Bool => compact (parseG (RingCSP.Group3.decNats w)).2 :=
    PolyT.comp compact_polyT (by fun_prop)
  have hN : PolyT fun w : List Bool => natWord (min (parseG (RingCSP.Group3.decNats w)).1 1) :=
    PolyT.comp RingCSP.Front.natWord_polyT (by fun_prop)
  unfold chSel
  simp only
  exact PolyT.ite' (by fun_prop) hN.inl' hC.inr'

end RingCSP.Chrom
