module

public import RingCSP.Cont.IODefs
public import RingCSP.Group3.Decode
public import RingCSP.Front.OutPolyT
public import RingCSP.Front.PolyTDefs
public import ToTuring.Lib.List3
public import ToTuring.Lib.Table
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2

@[expose] public section

namespace RingCSP.Cont

open Groundwork Groundwork.PolyT RingCSPSpec RingCSPSpecUniform RingCSPSpecCont

private theorem IOPolyT_len_take_drop (l : List ℕ) (k : ℕ) :
    len (l.take k) + len (l.drop k) = len l + 2 := by
  have := len_append (l.take k) (l.drop k)
  rw [List.take_append_drop] at this
  omega

private theorem IOPolyT_len_head (r : List ℕ) :
    len (r.headD 0) + len (r.drop 1) ≤ len r + 2 := by
  cases r with
  | nil => simp [len_nil]; rfl
  | cons a t => simp [len_cons]; omega

private theorem IOPolyT_len_parseGroup (r : List ℕ) :
    len (parseGroup r).1 + len (parseGroup r).2 ≤ len r + 10 := by
  unfold parseGroup
  simp only
  have h1 := IOPolyT_len_head r
  have h2 := IOPolyT_len_take_drop (r.drop 1) (r.headD 0)
  omega

private theorem IOPolyT_parseGroup : PolyT parseGroup := by
  unfold parseGroup
  fun_prop

private theorem IOPolyT_parseArc : PolyT parseArc := by
  unfold parseArc
  fun_prop

private theorem IOPolyT_len_parseArc (r : List ℕ) :
    len (parseArc r).1 + len (parseArc r).2 ≤ len r + 10 := by
  unfold parseArc
  simp only [len_pair]
  have h1 := IOPolyT_len_head r
  have h2 := IOPolyT_len_head (r.drop 1)
  have h3 := IOPolyT_len_head (r.drop 2)
  have e2 : r.drop 2 = (r.drop 1).drop 1 := by simp
  have e3 : r.drop 3 = (r.drop 2).drop 1 := by simp
  rw [e3]
  rw [e2] at h3 ⊢
  omega

private theorem IOPolyT_loop {α : Type} [Groundwork.Enc α] (p : List ℕ → α × List ℕ) (hp : PolyT p)
    (K : ℕ) (hK : ∀ r, len (p r).1 + len (p r).2 ≤ len r + K) :
    PolyT fun x : ℕ × List ℕ => loopIO p x.1 x.2 := by
  have hstep : PolyT fun q : (ℕ × List ℕ) × (List α × List ℕ) × Unit =>
      (q.2.1.1 ++ [(p q.2.1.2).1], (p q.2.1.2).2) := by
    have h1 : PolyT fun q : (ℕ × List ℕ) × (List α × List ℕ) × Unit => p q.2.1.2 :=
      PolyT.comp (f := p) hp (by fun_prop)
    have h2 : PolyT fun q : (ℕ × List ℕ) × (List α × List ℕ) × Unit => (p q.2.1.2).1 :=
      PolyT.comp (f := Prod.fst) (by fun_prop) h1
    have h3 : PolyT fun q : (ℕ × List ℕ) × (List α × List ℕ) × Unit => (p q.2.1.2).2 :=
      PolyT.comp (f := Prod.snd) (by fun_prop) h1
    fun_prop
  unfold loopIO
  refine PolyT.foldl_add
    (l := fun x : ℕ × List ℕ => List.replicate (min x.1 x.2.length) ())
    (a := fun x => (([] : List α), x.2))
    (g := fun x st _ => (st.1 ++ [(p st.2).1], (p st.2).2))
    (PolyT.unary_min_length (by fun_prop) (by fun_prop)) (by fun_prop) hstep
    ⟨fun _ => K + 4, PB.const _, fun x c e _ => ?_⟩
  obtain ⟨c1, c2⟩ := c
  have h1 := hK c2
  have h2 := len_append c1 [(p c2).1]
  simp only [len_pair, len_cons, len_nil] at *
  omega

private theorem IOPolyT_loopGroup :
    PolyT fun x : ℕ × List ℕ => loopIO parseGroup x.1 x.2 :=
  IOPolyT_loop parseGroup IOPolyT_parseGroup 10 IOPolyT_len_parseGroup

private theorem IOPolyT_loopArc :
    PolyT fun x : ℕ × List ℕ => loopIO parseArc x.1 x.2 :=
  IOPolyT_loop parseArc IOPolyT_parseArc 10 IOPolyT_len_parseArc

theorem parseSC_polyT : PolyT parseSC := by
  have hL : PolyT fun l : List ℕ => loopIO parseGroup ((l.drop 2).headD 0) (l.drop 3) :=
    IOPolyT_loopGroup.comp (g := fun l : List ℕ => ((l.drop 2).headD 0, l.drop 3)) (by fun_prop)
  have h1 := PolyT.comp (f := Prod.fst) (by fun_prop) hL
  have h2 := PolyT.comp (f := Prod.snd) (by fun_prop) hL
  unfold parseSC
  simp only
  fun_prop

theorem parseCov_polyT : PolyT parseCov := by
  have hr : PolyT fun l : List ℕ => (l.drop 3).drop ((l.drop 2).headD 0) := by fun_prop
  have hL : PolyT fun l : List ℕ => loopIO parseGroup ((((l.drop 3).drop ((l.drop 2).headD 0))).headD 0)
      (((l.drop 3).drop ((l.drop 2).headD 0)).drop 1) :=
    IOPolyT_loopGroup.comp (g := fun l : List ℕ => ((((l.drop 3).drop ((l.drop 2).headD 0))).headD 0,
      ((l.drop 3).drop ((l.drop 2).headD 0)).drop 1)) (by fun_prop)
  have h1 := PolyT.comp (f := Prod.fst) (by fun_prop) hL
  unfold parseCov
  simp only
  fun_prop

private theorem IOPolyT_parseDigRest : PolyT parseDigRest := by
  have hL : PolyT fun l : List ℕ => loopIO parseArc ((l.drop 2).headD 0) (l.drop 3) :=
    IOPolyT_loopArc.comp (g := fun l : List ℕ => ((l.drop 2).headD 0, l.drop 3)) (by fun_prop)
  have h1 := PolyT.comp (f := Prod.fst) (by fun_prop) hL
  have h2 := PolyT.comp (f := Prod.snd) (by fun_prop) hL
  unfold parseDigRest
  simp only
  fun_prop

theorem parseDig_polyT : PolyT parseDig :=
  PolyT.comp (f := Prod.fst) (by fun_prop) IOPolyT_parseDigRest

private theorem IOPolyT_dropLast : PolyT fun l : List ℕ => l.dropLast := by
  have : (fun l : List ℕ => l.dropLast) = fun l => l.take (l.length - 1) := by
    funext l; exact List.dropLast_eq_take
  rw [this]; fun_prop

private theorem IOPolyT_getLastD : PolyT fun l : List ℕ => l.getLastD 0 := by
  have : (fun l : List ℕ => l.getLastD 0) = fun l => l.reverse.headD 0 := by
    funext l; simp [List.getLastD_eq_getLast?, List.headD_eq_head?_getD, List.head?_reverse]
  rw [this]; fun_prop

theorem parseVDig_polyT : PolyT parseVDig := by
  have hr : PolyT fun l : List ℕ => (parseDigRest l).2 :=
    PolyT.comp (f := Prod.snd) (by fun_prop) IOPolyT_parseDigRest
  have h1 : PolyT fun l : List ℕ => (parseDigRest l).2.dropLast :=
    IOPolyT_dropLast.comp hr
  have h2 : PolyT fun l : List ℕ => (parseDigRest l).2.getLastD 0 :=
    IOPolyT_getLastD.comp hr
  have h0 : PolyT fun l : List ℕ => (parseDigRest l).1 :=
    PolyT.comp (f := Prod.fst) (by fun_prop) IOPolyT_parseDigRest
  unfold parseVDig
  simp only
  fun_prop

theorem parseOri_polyT : PolyT parseOri := by
  have h : PolyT fun l : List ℕ => parseVDig (l.drop 1) :=
    parseVDig_polyT.comp (by fun_prop)
  unfold parseOri
  fun_prop

theorem decSC_polyT : PolyT decSC := parseSC_polyT.comp RingCSP.Group3.decNats_polyT

theorem decCov_polyT : PolyT decCov := parseCov_polyT.comp RingCSP.Group3.decNats_polyT

theorem decDig_polyT : PolyT decDig := parseDig_polyT.comp RingCSP.Group3.decNats_polyT

theorem decVDig_polyT : PolyT decVDig := parseVDig_polyT.comp RingCSP.Group3.decNats_polyT

theorem decOri_polyT : PolyT decOri := parseOri_polyT.comp RingCSP.Group3.decNats_polyT

theorem optWord_polyT : PolyT optWord := by
  have h : PolyT fun p : Option ℕ × ℕ => true :: natWord p.2 :=
    PolyT.cons' (PolyT.const true) (RingCSP.Front.natWord_polyT.comp (by fun_prop))
  have h2 : PolyT fun o : Option ℕ => o.elim ([] : List Bool) (fun w => true :: natWord w) :=
    PolyT.optionElim (f := fun _ w => true :: natWord w) (by fun_prop) (by fun_prop) h
  have : optWord = fun o : Option ℕ => o.elim ([] : List Bool) (fun w => true :: natWord w) := by
    funext o; cases o <;> rfl
  rw [this]; exact h2

private theorem IOPolyT_encNat : PolyT encNat := by
  unfold encNat
  have hb : PolyT fun k : ℕ => Nat.bits k := RingCSP.Front.natWord_polyT
  exact append (flatMap (f := fun _ (b : Bool) => [true, b]) (by fun_prop) hb) (by fun_prop)

theorem encNats_polyT : PolyT encNats := by
  unfold encNats
  exact flatMap (f := fun _ (k : ℕ) => encNat k) (IOPolyT_encNat.comp (by fun_prop)) (by fun_prop)

end RingCSP.Cont
