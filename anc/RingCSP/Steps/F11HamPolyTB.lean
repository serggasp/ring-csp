module

public import RingCSP.Steps.HamDefs
public import RingCSP.Cont.TMEvPolyT

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM Groundwork
open Groundwork.PolyT

/-! ## The parser (copy of the private `TMEv_parseDigRest`) -/

private theorem F11_loopArc : PolyT fun x : ℕ × List ℕ => loopIO parseArc x.1 x.2 := by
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

private theorem F11_parseDigRest : PolyT parseDigRest := by
  have hL : PolyT fun l : List ℕ => loopIO parseArc ((l.drop 2).headD 0) (l.drop 3) :=
    F11_loopArc.comp (g := fun l : List ℕ => ((l.drop 2).headD 0, l.drop 3)) (by fun_prop)
  have h1 := PolyT.comp (f := Prod.fst) (by fun_prop) hL
  have h2 := PolyT.comp (f := Prod.snd) (by fun_prop) hL
  unfold parseDigRest
  simp only
  fun_prop

/-! ## The guarded digraph -/

/-- The digraph tuple with `n` cut at the number of arcs. -/
private def F11_T (nats : List ℕ) : DigT :=
  (min (parseDigRest nats).1.1 (parseDigRest nats).1.2.2.length, (parseDigRest nats).1.2.1,
    (parseDigRest nats).1.2.2)

private theorem F11_T_polyT : PolyT F11_T := by
  have hP := F11_parseDigRest
  unfold F11_T
  fun_prop

private theorem F11_T_unary : Unary fun nats => (F11_T nats).1 := by
  have hP := F11_parseDigRest
  exact unary_min_length (by fun_prop) (by fun_prop)

private theorem F11_datG (nats : List ℕ) (h : datOK nats) : datG nats = toDig (F11_T nats) := by
  unfold datOK datG at h
  change (parseDigRest nats).1.1 ≤ (parseDigRest nats).1.2.2.length at h
  unfold datG F11_T
  rw [min_eq_left h]

private theorem F11_dec : PolyT fun nats : List ℕ => decide (datOK nats) := by
  have hP := F11_parseDigRest
  exact (decide_le (f := fun nats => (parseDigRest nats).1.1)
    (g := fun nats => (parseDigRest nats).1.2.2.length) (by fun_prop) (by fun_prop)).congr
    fun _ => rfl

/-! ## Block values and sets (copies of private lemmas of `TMEvPolyT`) -/

section Sets

variable {α : Type} [Enc α] {T : α → DigT} {R : α → List ℕ} {Φ : α → ℕ → ℕ}

private theorem F11_bOff_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    {b : α → ℕ × ℕ × ℕ} (hb : PolyT b) : PolyT fun x => bOff (toDig (T x)) (R x) (b x) := by
  have hz := (TMEv_tZ_unary hn).poly
  have hB := TMEv_bBits_polyT (T := fun y : α × (ℕ × ℕ × ℕ) => T y.1) (R := fun y => R y.1)
    (b := fun y => y.2) (by fun_prop) (hn.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  have hL := TMEv_bListT_polyT hn
  unfold bOff bIdx
  exact sum (PolyT.map hB (by fun_prop))

private theorem F11_bVal_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    (hΦ : PolyT fun p : α × ℕ => Φ p.1 p.2) {b : α → ℕ × ℕ × ℕ} (hb : PolyT b) :
    PolyT fun x => bVal (toDig (T x)) (R x) (Φ x) (b x) := by
  have hO := F11_bOff_polyT hT hn hR hb
  have hf : PolyT fun p : α × ℕ => Φ p.1 (bOff (toDig (T p.1)) (R p.1) (b p.1) + p.2) :=
    hΦ.comp (g := fun p : α × ℕ => (p.1, bOff (toDig (T p.1)) (R p.1) (b p.1) + p.2))
      (prodMk (by fun_prop) (add (hO.comp (g := fun p : α × ℕ => p.1) (by fun_prop)) (by fun_prop)))
  unfold bVal
  exact TMEv_ofBitsL_polyT (PolyT.map hf (PolyT.range (TMEv_bBits_unary hT hn hR hb)))

private theorem F11_bCodes_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    {b : α → ℕ × ℕ × ℕ} (hb : PolyT b) : PolyT fun x => bCodes (toDig (T x)) (R x) (b x) := by
  unfold bCodes
  exact TMEv_choose_polyT (TMEv_lenDom_unary hT hn hb)
    (TMEv_rAt_polyT (TMEv_tZ_unary hn).poly hR (by fun_prop) (by fun_prop) (by fun_prop))

private theorem F11_bSet_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    (hΦ : PolyT fun p : α × ℕ => Φ p.1 p.2) {b : α → ℕ × ℕ × ℕ} (hb : PolyT b) :
    PolyT fun x => bSet (toDig (T x)) (R x) (Φ x) (b x) := by
  have hD : PolyT fun x => tDom (toDig (T x)) (b x).1 (b x).2.1 (b x).2.2 :=
    TMEv_dom_polyT hT hn (by fun_prop) (by fun_prop) (by fun_prop)
  have hE := TMEv_lenDom_unary hT hn hb
  have hk := TMEv_rAt_polyT (z := fun x => tZ (T x).1) (R := R) (ℓ := fun x => (b x).1)
    (p := fun x => (b x).2.1) (q := fun x => (b x).2.2) (TMEv_tZ_unary hn).poly hR (by fun_prop)
    (by fun_prop) (by fun_prop)
  have hV := F11_bVal_polyT hT hn hR hΦ hb
  have hC := F11_bCodes_polyT hT hn hR hb
  have hU : PolyT fun x => unrankSub (tDom (toDig (T x)) (b x).1 (b x).2.1 (b x).2.2).length
      (min (rAt (tZ (T x).1) (R x) (b x).1 (b x).2.1 (b x).2.2)
        (tDom (toDig (T x)) (b x).1 (b x).2.1 (b x).2.2).length)
      (bVal (toDig (T x)) (R x) (Φ x) (b x)) :=
    TMEv_unrank_polyT hE hE.poly (Unary.of_le hE (min' hk hE.poly) fun _ => min_le_right _ _) hV
      fun _ => le_rfl
  have h : PolyT fun x => if bVal (toDig (T x)) (R x) (Φ x) (b x) < bCodes (toDig (T x)) (R x) (b x)
      then some ((unrankSub (tDom (toDig (T x)) (b x).1 (b x).2.1 (b x).2.2).length
        (min (rAt (tZ (T x).1) (R x) (b x).1 (b x).2.1 (b x).2.2)
          (tDom (toDig (T x)) (b x).1 (b x).2.1 (b x).2.2).length)
        (bVal (toDig (T x)) (R x) (Φ x) (b x))).map fun i =>
          (tDom (toDig (T x)) (b x).1 (b x).2.1 (b x).2.2).getD i (0, 0, 0))
      else none :=
    ite' (decide_lt hV hC) (some' (PolyT.map (PolyT.getD (hD.comp (g := fun p : α × ℕ => p.1)
      (by fun_prop)) (by fun_prop) (by fun_prop)) hU)) (const none)
  refine h.congr fun x => ?_
  unfold bSet
  split_ifs with h1
  · have h2 : rAt (tZ (T x).1) (R x) (b x).1 (b x).2.1 (b x).2.2 ≤
        (tDom (toDig (T x)) (b x).1 (b x).2.1 (b x).2.2).length := by
      by_contra hc
      unfold bCodes at h1
      have e : (toDig (T x)).n = (T x).1 := rfl
      rw [e, Nat.choose_eq_zero_of_lt (by omega)] at h1
      omega
    rw [min_eq_left h2]
    rfl
  · rfl

end Sets

/-! ## The statements -/

theorem nvF_polyT : PolyT nvF := by
  have hT : PolyT fun p : List ℕ × List ℕ => F11_T p.1 := F11_T_polyT.comp (by fun_prop)
  have hn : Unary fun p : List ℕ × List ℕ => (F11_T p.1).1 := F11_T_unary.comp (by fun_prop)
  have hN := (TMEv_tNv_unary hT hn (R := fun p => p.2) (by fun_prop)).poly
  have hd : PolyT fun p : List ℕ × List ℕ => decide (datOK p.1) := F11_dec.comp (by fun_prop)
  refine (ite' hd hN (const 0)).congr fun p => ?_
  unfold nvF
  split_ifs with h
  · rw [F11_datG _ h]
  · rfl

theorem scopeL_polyT : PolyT scopeL := by
  have hT : PolyT fun p : List ℕ × List ℕ × ℕ => F11_T p.1 := F11_T_polyT.comp (by fun_prop)
  have hn : Unary fun p : List ℕ × List ℕ × ℕ => (F11_T p.1).1 := F11_T_unary.comp (by fun_prop)
  have hS := TMEv_tScope_polyT hT hn (R := fun p => p.2.1) (h := fun p => p.2.2) (by fun_prop)
    (by fun_prop)
  have hN : PolyT fun y : (List ℕ × List ℕ × ℕ) × ℕ => tNv (toDig (F11_T y.1.1)) y.1.2.1 :=
    (TMEv_tNv_unary (T := fun y : (List ℕ × List ℕ × ℕ) × ℕ => F11_T y.1.1)
      (R := fun y => y.1.2.1) (F11_T_polyT.comp (by fun_prop))
      (F11_T_unary.comp (by fun_prop)) (by fun_prop)).poly
  have hc : PolyT fun y : (List ℕ × List ℕ × ℕ) × ℕ =>
      decide (y.2 < tNv (toDig (F11_T y.1.1)) y.1.2.1) := decide_lt (by fun_prop) hN
  have hF : PolyT fun p : List ℕ × List ℕ × ℕ =>
      (tScope (toDig (F11_T p.1)) p.2.1 p.2.2).filter (· < tNv (toDig (F11_T p.1)) p.2.1) :=
    PolyT.filter hc hS
  have hd : PolyT fun p : List ℕ × List ℕ × ℕ => decide (datOK p.1) := F11_dec.comp (by fun_prop)
  refine (ite' hd hF (const [])).congr fun p => ?_
  unfold scopeL
  split_ifs with h
  · rw [F11_datG _ h]
  · rfl

/-- The input type of `decL`. -/
private abbrev F11_A : Type := List ℕ × List ℕ × (ℕ × ℕ × ℕ) × List Bool

theorem decL_polyT : PolyT decL := by
  have hT : PolyT fun p : F11_A => F11_T p.1 := F11_T_polyT.comp (by fun_prop)
  have hn : Unary fun p : F11_A => (F11_T p.1).1 := F11_T_unary.comp (by fun_prop)
  have hΦ : PolyT fun y : F11_A × ℕ => (y.1.2.2.2.getD y.2 false).toNat := by fun_prop
  have hS : PolyT fun p : F11_A =>
      bSet (toDig (F11_T p.1)) p.2.1 (fun x => (p.2.2.2.getD x false).toNat) p.2.2.1 := by
    have hR : PolyT fun p : F11_A => p.2.1 := by fun_prop
    have hb : PolyT fun p : F11_A => p.2.2.1 := by fun_prop
    exact F11_bSet_polyT (T := fun p : F11_A => F11_T p.1) (R := fun p : F11_A => p.2.1)
      (Φ := fun p i => (p.2.2.2.getD i false).toNat) (b := fun p : F11_A => p.2.2.1) hT hn hR hΦ hb
  have hL : PolyT fun p : F11_A => bList (tDelta (F11_T p.1).1) (tZ (F11_T p.1).1) :=
    TMEv_bListT_polyT hn
  have hm : PolyT fun p : F11_A =>
      decide (p.2.2.1 ∈ bList (tDelta (F11_T p.1).1) (tZ (F11_T p.1).1)) :=
    decide_mem (by fun_prop) hL
  have hI : PolyT fun p : F11_A =>
      if p.2.2.1 ∈ bList (tDelta (F11_T p.1).1) (tZ (F11_T p.1).1) then
        bSet (toDig (F11_T p.1)) p.2.1 (fun x => (p.2.2.2.getD x false).toNat) p.2.2.1
      else some [] :=
    ite' hm hS (const (some []))
  have hd : PolyT fun p : F11_A => decide (datOK p.1) := F11_dec.comp (by fun_prop)
  refine (ite' hd hI (const none)).congr fun p => ?_
  unfold decL
  by_cases h : datOK p.1
  · rw [F11_datG _ h]
    simp only [h, ↓reduceIte]
    rfl
  · simp only [h, ↓reduceIte]

end RingCSP.Steps
