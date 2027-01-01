module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RBSetPolyT

@[expose] public section

namespace RingCSP.TspRand

open Finset Groundwork Groundwork.PolyT RingCSPSpecCont RingCSP.Cont RingCSP.ContSp RingCSP.Cont.TM

private theorem REvPolyT_loopArc : PolyT fun x : ℕ × List ℕ => loopIO parseArc x.1 x.2 := by
  have hp : PolyT parseArc := by unfold parseArc; fun_prop
  have hstep : PolyT fun q : (ℕ × List ℕ) × (List (ℕ × ℕ × ℕ) × List ℕ) × Unit =>
      (q.2.1.1 ++ [(parseArc q.2.1.2).1], (parseArc q.2.1.2).2) := by
    have h1 : PolyT fun q : (ℕ × List ℕ) × (List (ℕ × ℕ × ℕ) × List ℕ) × Unit =>
        parseArc q.2.1.2 := PolyT.comp (f := parseArc) hp (by fun_prop)
    have h2 := PolyT.comp (f := Prod.fst) (by fun_prop) h1
    have h3 := PolyT.comp (f := Prod.snd) (by fun_prop) h1
    fun_prop
  have hlen : ∀ r : List ℕ, len (r.headD 0) + len (r.drop 1) ≤ len r + 2 := by
    intro r
    cases r with
    | nil => simp [len_nil]; rfl
    | cons a t => simp [len_cons]; omega
  have hpa : ∀ r : List ℕ, len (parseArc r).1 + len (parseArc r).2 ≤ len r + 10 := by
    intro r
    unfold parseArc
    simp only [len_pair]
    have h1 := hlen r
    have h2 := hlen (r.drop 1)
    have h3 := hlen (r.drop 2)
    have e2 : r.drop 2 = (r.drop 1).drop 1 := by simp
    have e3 : r.drop 3 = (r.drop 2).drop 1 := by simp
    rw [e3]
    rw [e2] at h3 ⊢
    omega
  unfold loopIO
  refine PolyT.foldl_add
    (l := fun x : ℕ × List ℕ => List.replicate (min x.1 x.2.length) ())
    (a := fun x => (([] : List (ℕ × ℕ × ℕ)), x.2))
    (g := fun x st _ => (st.1 ++ [(parseArc st.2).1], (parseArc st.2).2))
    (PolyT.unary_min_length (by fun_prop) (by fun_prop)) (by fun_prop) hstep
    ⟨fun _ => 10 + 4, PB.const _, fun x c e _ => ?_⟩
  obtain ⟨c1, c2⟩ := c
  have h1 := hpa c2
  have h2 := len_append c1 [(parseArc c2).1]
  simp only [len_pair, len_cons, len_nil] at *
  omega

private theorem REvPolyT_parseDigRest : PolyT parseDigRest := by
  have hL : PolyT fun l : List ℕ => loopIO parseArc ((l.drop 2).headD 0) (l.drop 3) :=
    REvPolyT_loopArc.comp (g := fun l : List ℕ => ((l.drop 2).headD 0, l.drop 3)) (by fun_prop)
  have h1 := PolyT.comp (f := Prod.fst) (by fun_prop) hL
  have h2 := PolyT.comp (f := Prod.snd) (by fun_prop) hL
  unfold parseDigRest
  simp only
  fun_prop

section Cval

private theorem REvPolyT_toDig_n (t : DigT) : (toDig t).n = t.1 := rfl

variable {α : Type} [Enc α] {T : α → DigT} {R : α → List ℕ} {S V : α → List ℕ}

private theorem REvPolyT_arcAt_polyT (hT : PolyT T) {i : α → ℕ} (hi : PolyT i) :
    PolyT fun x => arcAt (toDig (T x)) (i x) := by
  unfold arcAt toDig
  fun_prop

private theorem REvPolyT_arcC_polyT (hT : PolyT T) {i : α → ℕ} (hi : PolyT i) :
    PolyT fun x => arcC (toDig (T x)) (i x) := by
  unfold arcC toDig
  fun_prop

private theorem REvPolyT_sel_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    (hS : PolyT S) (hV : PolyT V) {b : α → ℕ × ℕ} (hb : PolyT b) :
    PolyT fun x => (rBSet (toDig (T x)) (R x) (fun y => (V x).getD ((S x).idxOf y) 0) (b x)).getD [] :=
  optionGetD (rBSet_polyT hT hn hR hS hV hb) (const [])

private theorem REvPolyT_outs_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    (hS : PolyT S) (hV : PolyT V) {h : α → ℕ} (hh : PolyT h) :
    PolyT fun x => (List.range (tZ (T x).1)).flatMap fun q =>
      (rBSet (toDig (T x)) (R x) (fun y => (V x).getD ((S x).idxOf y) 0) (h x, q)).getD [] :=
  PolyT.flatMap (REvPolyT_sel_polyT (T := fun y : α × ℕ => T y.1) (R := fun y => R y.1)
    (S := fun y => S y.1) (V := fun y => V y.1) (by fun_prop) (hn.comp (by fun_prop))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) (PolyT.range (TMEv_tZ_unary hn))

private theorem REvPolyT_ins_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    (hS : PolyT S) (hV : PolyT V) {h : α → ℕ} (hh : PolyT h) :
    PolyT fun x => (List.range (tZ (T x).1)).flatMap fun p =>
      (rBSet (toDig (T x)) (R x) (fun y => (V x).getD ((S x).idxOf y) 0) (p, h x)).getD [] :=
  PolyT.flatMap (REvPolyT_sel_polyT (T := fun y : α × ℕ => T y.1) (R := fun y => R y.1)
    (S := fun y => S y.1) (V := fun y => V y.1) (by fun_prop) (hn.comp (by fun_prop))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) (PolyT.range (TMEv_tZ_unary hn))

private theorem REvPolyT_cval_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    (hS : PolyT S) (hV : PolyT V) {h : α → ℕ} (hh : PolyT h) :
    PolyT fun x => rCval (toDig (T x)) (R x) (fun y => (V x).getD ((S x).idxOf y) 0) (h x) := by
  unfold rCval
  simp only [REvPolyT_toDig_n]
  have hz : PolyT fun x => tZ (T x).1 := (TMEv_tZ_unary hn).poly
  have hT1 : PolyT fun y : α × ℕ => T y.1 := by fun_prop
  have hn1 : Unary fun y : α × ℕ => (T y.1).1 := hn.comp (h := fun y : α × ℕ => y.1) (by fun_prop)
  have hT2 : PolyT fun y : (α × ℕ) × (ℕ × Bool) => T y.1.1 := by fun_prop
  have hn2 : Unary fun y : (α × ℕ) × (ℕ × Bool) => (T y.1.1).1 :=
    hn.comp (h := fun y : (α × ℕ) × (ℕ × Bool) => y.1.1) (by fun_prop)
  have hT3 : PolyT fun y : ((α × ℕ) × (ℕ × Bool)) × (ℕ × Bool) => T y.1.1.1 := by fun_prop
  have hTb : PolyT fun y : α × (ℕ × Bool) => T y.1 := by fun_prop
  refine ite' ?_ ?_ (const none)
  · refine decide_and ?_ ?_
    · refine decide_eq_true (PolyT.all ?_ ?_)
      · exact optionIsSome (rBSet_polyT (T := fun y : α × (ℕ × ℕ) => T y.1)
          (R := fun y => R y.1) (S := fun y => S y.1) (V := fun y => V y.1) (by fun_prop)
          (hn.comp (h := fun y : α × (ℕ × ℕ) => y.1) (by fun_prop)) (by fun_prop) (by fun_prop)
          (by fun_prop) (by fun_prop))
      · unfold rScBlocks
        simp only [REvPolyT_toDig_n]
        exact PolyT.filter (decide_or (decide_eq (by fun_prop) (by fun_prop))
          (decide_eq (by fun_prop) (by fun_prop))) (rBList_polyT (TMEv_tZ_unary hn))
    · refine TMEv_dforall (PolyT.range hn) ?_
      refine TMEv_decide_imp (decide_eq (mod (by fun_prop) (hz.comp (g := fun y : α × ℕ => y.1)
        (by fun_prop))) (by fun_prop)) ?_
      have hO1 := REvPolyT_outs_polyT (T := fun y : α × ℕ => T y.1) (R := fun y => R y.1)
        (S := fun y => S y.1) (V := fun y => V y.1) (h := fun y => h y.1) hT1 hn1 (by fun_prop)
        (by fun_prop) (by fun_prop) (by fun_prop)
      have hI1 := REvPolyT_ins_polyT (T := fun y : α × ℕ => T y.1) (R := fun y => R y.1)
        (S := fun y => S y.1) (V := fun y => V y.1) (h := fun y => h y.1) hT1 hn1 (by fun_prop)
        (by fun_prop) (by fun_prop) (by fun_prop)
      refine decide_and ?_ (decide_and ?_ (decide_and ?_ ?_))
      · exact decide_eq (countP (decide_eq (PolyT.comp (f := Prod.fst) (by fun_prop)
          (REvPolyT_arcAt_polyT hT2 (by fun_prop))) (by fun_prop)) hO1) (const 1)
      · exact decide_eq (countP (decide_eq (PolyT.comp (f := Prod.snd) (by fun_prop)
          (REvPolyT_arcAt_polyT hT2 (by fun_prop))) (by fun_prop)) hI1) (const 1)
      · refine TMEv_dforall hO1 ?_
        refine TMEv_dforall (hI1.comp (g := fun y : (α × ℕ) × (ℕ × Bool) => y.1) (by fun_prop)) ?_
        refine TMEv_decide_imp (decide_eq (PolyT.comp (f := Prod.fst) (by fun_prop)
          (REvPolyT_arcAt_polyT hT3 (by fun_prop))) (by fun_prop)) ?_
        refine TMEv_decide_imp (decide_eq (PolyT.comp (f := Prod.snd) (by fun_prop)
          (REvPolyT_arcAt_polyT hT3 (by fun_prop))) (by fun_prop)) ?_
        exact decide_eq (by fun_prop) (by fun_prop)
      · refine TMEv_decide_imp (decide_eq (by fun_prop) (const 0)) ?_
        refine TMEv_dforall hO1 ?_
        refine TMEv_decide_imp (decide_eq (PolyT.comp (f := Prod.fst) (by fun_prop)
          (REvPolyT_arcAt_polyT hT2 (by fun_prop))) (by fun_prop)) ?_
        exact decide_eq (by fun_prop) (const false)
  · refine some' (sum (PolyT.map ?_ ?_))
    · exact REvPolyT_arcC_polyT hTb (by fun_prop)
    · exact REvPolyT_outs_polyT hT hn hR hS hV hh

end Cval

private theorem REvPolyT_rEv_polyT {α : Type} [Enc α] {T : α → DigT} {R : α → List ℕ}
    {h : α → ℕ} {V : α → List ℕ} (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    (hh : PolyT h) (hV : PolyT V) : PolyT fun x => rEv (toDig (T x)) (R x) (h x) (V x) := by
  unfold rEv
  exact REvPolyT_cval_polyT (S := fun x => rScope (toDig (T x)) (R x) (h x)) hT hn hR
    (rScope_polyT hT hn hR hh) hV hh

/-- **P03.** -/
theorem rEvG_polyT : PolyT fun q : List ℕ × ℕ × List ℕ => rEvG q.1 q.2.1 q.2.2 := by
  have hP : PolyT fun q : List ℕ × ℕ × List ℕ => parseDigRest q.1 :=
    REvPolyT_parseDigRest.comp (g := fun q : List ℕ × ℕ × List ℕ => q.1) (by fun_prop)
  have hT : PolyT fun q : List ℕ × ℕ × List ℕ => ((min (parseDigRest q.1).1.1
      (parseDigRest q.1).1.2.2.length, (parseDigRest q.1).1.2.1, (parseDigRest q.1).1.2.2) : DigT) := by
    fun_prop
  have hn : Unary fun q : List ℕ × ℕ × List ℕ =>
      min (parseDigRest q.1).1.1 (parseDigRest q.1).1.2.2.length :=
    unary_min_length (by fun_prop) (by fun_prop)
  have h := ite' (f := fun q : List ℕ × ℕ × List ℕ => rEv (toDig (min (parseDigRest q.1).1.1
      (parseDigRest q.1).1.2.2.length, (parseDigRest q.1).1.2.1, (parseDigRest q.1).1.2.2))
      (parseDigRest q.1).2 q.2.1 q.2.2) (g := fun _ => none)
    (c := fun q => (parseDigRest q.1).1.1 ≤ (parseDigRest q.1).1.2.2.length)
    (decide_le (by fun_prop) (by fun_prop))
    (REvPolyT_rEv_polyT hT hn (by fun_prop) (by fun_prop) (by fun_prop)) (const none)
  refine h.congr fun q => ?_
  unfold rEvG rEvE
  split_ifs with h1 h2 h2
  · rw [min_eq_left h1]
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

end RingCSP.TspRand
