module

public import RingCSP.Group3.G3Defs
public import RingCSP.Front.PolyTDefs
public import ToTuring.Lib.List3
public import ToTuring.Lib.Table
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2

@[expose] public section

namespace RingCSP.Group3

open Groundwork

private theorem ParsePolyT_parseCon_polyT : PolyT parseCon := by
  unfold parseCon
  fun_prop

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

private theorem ParsePolyT_len_parseCon (r : List ℕ) :
    len (parseCon r).1 + len (parseCon r).2 ≤ len r + 10 := by
  unfold parseCon
  simp only [len_pair]
  have h1 := ParsePolyT_len_head r
  have h2 := ParsePolyT_len_take_drop (r.drop 1) (r.headD 0)
  have h3 := ParsePolyT_len_head ((r.drop 1).drop (r.headD 0))
  have h4 := ParsePolyT_len_take_drop (((r.drop 1).drop (r.headD 0)).drop 1)
    (((r.drop 1).drop (r.headD 0)).headD 0 * r.headD 0)
  have h5 := len_nat (r.headD 0)
  omega

/-- **Group3-03.** The parser is polynomial-time. -/
theorem parseCT_polyT : PolyT parseCT := by
  have hstep : PolyT fun st : List CCon × List ℕ =>
      (st.1 ++ [(parseCon st.2).1], (parseCon st.2).2) := by
    have := ParsePolyT_parseCon_polyT
    fun_prop
  have hcons : PolyT fun p : ℕ × List ℕ => parseCons p.1 p.2 := by
    unfold parseCons
    refine PolyT.comp (f := fun st : List CCon × List ℕ => st.1) (by fun_prop) ?_
    refine PolyT.foldl_add (l := fun p : ℕ × List ℕ => List.replicate (min p.1 p.2.length) ())
      (a := fun p => (([] : List CCon), p.2))
      (g := fun _ st _ => (st.1 ++ [(parseCon st.2).1], (parseCon st.2).2))
      (PolyT.unary_min_length (by fun_prop) (by fun_prop)) (by fun_prop)
      (PolyT.comp hstep (by fun_prop)) ⟨fun _ => 14, PB.const 14, fun x c e _ => ?_⟩
    obtain ⟨c1, c2⟩ := c
    have h1 := ParsePolyT_len_parseCon c2
    have h2 := len_append c1 [(parseCon c2).1]
    simp only [len_pair, len_cons, len_nil] at *
    omega
  unfold parseCT
  fun_prop

end RingCSP.Group3
