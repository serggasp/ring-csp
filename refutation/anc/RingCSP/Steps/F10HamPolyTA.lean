module

public import RingCSP.Steps.HamDefs
public import RingCSP.Cont.TMEvPolyT
public import RingCSP.Cont.TMStepPolyT

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM Groundwork

open Groundwork.PolyT

/-! ## The parser (copy of the private lemmas of `TMEvPolyT`) -/

private theorem F10_len_head (r : List ℕ) :
    len (r.headD 0) + len (r.drop 1) ≤ len r + 2 := by
  cases r with
  | nil => simp [len_nil]; rfl
  | cons a t => simp [len_cons]; omega

private theorem F10_len_parseArc (r : List ℕ) :
    len (parseArc r).1 + len (parseArc r).2 ≤ len r + 10 := by
  unfold parseArc
  simp only [len_pair]
  have h1 := F10_len_head r
  have h2 := F10_len_head (r.drop 1)
  have h3 := F10_len_head (r.drop 2)
  have e2 : r.drop 2 = (r.drop 1).drop 1 := by simp
  have e3 : r.drop 3 = (r.drop 2).drop 1 := by simp
  rw [e3]
  rw [e2] at h3 ⊢
  omega

private theorem F10_loopArc : PolyT fun x : ℕ × List ℕ => loopIO parseArc x.1 x.2 := by
  have hp : PolyT parseArc := by unfold parseArc; fun_prop
  have hstep : PolyT fun q : (ℕ × List ℕ) × (List (ℕ × ℕ × ℕ) × List ℕ) × Unit =>
      (q.2.1.1 ++ [(parseArc q.2.1.2).1], (parseArc q.2.1.2).2) := by
    have h1 : PolyT fun q : (ℕ × List ℕ) × (List (ℕ × ℕ × ℕ) × List ℕ) × Unit =>
        parseArc q.2.1.2 := PolyT.comp (f := parseArc) hp (by fun_prop)
    have h2 := PolyT.comp (f := Prod.fst) (by fun_prop) h1
    have h3 := PolyT.comp (f := Prod.snd) (by fun_prop) h1
    fun_prop
  unfold loopIO
  refine PolyT.foldl_add
    (l := fun x : ℕ × List ℕ => List.replicate (min x.1 x.2.length) ())
    (a := fun x => (([] : List (ℕ × ℕ × ℕ)), x.2))
    (g := fun x st _ => (st.1 ++ [(parseArc st.2).1], (parseArc st.2).2))
    (PolyT.unary_min_length (by fun_prop) (by fun_prop)) (by fun_prop) hstep
    ⟨fun _ => 10 + 4, PB.const _, fun x c e _ => ?_⟩
  obtain ⟨c1, c2⟩ := c
  have h1 := F10_len_parseArc c2
  have h2 := len_append c1 [(parseArc c2).1]
  simp only [len_pair, len_cons, len_nil] at *
  omega

private theorem F10_parseDigRest : PolyT parseDigRest := by
  have hL : PolyT fun l : List ℕ => loopIO parseArc ((l.drop 2).headD 0) (l.drop 3) :=
    F10_loopArc.comp (g := fun l : List ℕ => ((l.drop 2).headD 0, l.drop 3)) (by fun_prop)
  have h1 := PolyT.comp (f := Prod.fst) (by fun_prop) hL
  have h2 := PolyT.comp (f := Prod.snd) (by fun_prop) hL
  unfold parseDigRest
  simp only
  fun_prop

/-! ## The guarded vertex count -/

/-- `min n |arcs|` of the data (equal to `n` under `datOK`). -/
private def F10_N (nats : List ℕ) : ℕ :=
  min (parseDigRest nats).1.1 (parseDigRest nats).1.2.2.length

private theorem F10_N_eq (nats : List ℕ) (h : datOK nats) : F10_N nats = (datG nats).n := by
  unfold datOK datG toDig at h
  unfold F10_N datG toDig
  exact min_eq_left h

private theorem F10_N_unary {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    Unary fun x => F10_N (l x) := by
  have hP : PolyT fun x => parseDigRest (l x) := F10_parseDigRest.comp hl
  unfold F10_N
  exact unary_min_length (by fun_prop) (by fun_prop)

private theorem F10_ok_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => decide (datOK (l x)) := by
  have hP : PolyT fun x => parseDigRest (l x) := F10_parseDigRest.comp hl
  unfold datOK datG toDig
  exact decide_le (by fun_prop) (by fun_prop)

/-! ## `GuessOK` (copy of the private `TMSt_GB` of `TMStepPolyT`) -/

private theorem F10_sum_range (z : ℕ) (f : ℕ → ℕ) :
    ∑ p ∈ Finset.range z, f p = ((List.range z).map f).sum := by
  induction z with
  | zero => simp
  | succ z ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

private theorem F10_grpCard (n z h : ℕ) :
    grpCard n z h = ((List.range n).filter fun v => decide (v % z = h)).length := by
  unfold grpCard
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range]
  simp

private def F10_GB (n δ z : ℕ) (r : List ℕ) : Bool :=
  (List.range δ).all fun ℓ =>
    decide (((List.range z).map fun p => ((List.range z).map fun q => rAt z r ℓ p q).sum).sum =
      2 ^ min ℓ δ) &&
    (List.range z).all fun h => decide (((List.range z).map fun p => ((List.range z).map fun q =>
      if p = h ∨ q = h then rAt z r ℓ p q else 0).sum).sum ≤
        ((List.range n).filter fun v => decide (v % z = h)).length)

private theorem F10_GB_eq (n δ z : ℕ) (r : List ℕ) : decide (GuessOK n δ z r) = F10_GB n δ z r := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, GuessOK, F10_GB, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, F10_sum_range, F10_grpCard]
  constructor
  · intro h ℓ hℓ
    rw [min_eq_left hℓ.le]
    exact ⟨(h ℓ hℓ).1, fun k hk => (h ℓ hℓ).2 k hk⟩
  · intro h ℓ hℓ
    have := h ℓ hℓ
    rw [min_eq_left hℓ.le] at this
    exact ⟨this.1, fun k hk => this.2 k hk⟩

private theorem F10_GB_polyT {α : Type} [Enc α] {n δ z : α → ℕ} {r : α → List ℕ} (hn : Unary n)
    (hδ : Unary δ) (hz : Unary z) (hr : PolyT r) : PolyT fun x => F10_GB (n x) (δ x) (z x) (r x) := by
  have hz1 : PolyT fun y : α × ℕ => List.range (z y.1) :=
    PolyT.range (hz.comp (h := fun y : α × ℕ => y.1) (by fun_prop))
  have hz2 : PolyT fun y : (α × ℕ) × ℕ => List.range (z y.1.1) :=
    PolyT.range (hz.comp (h := fun y : (α × ℕ) × ℕ => y.1.1) (by fun_prop))
  have hz3 : PolyT fun y : ((α × ℕ) × ℕ) × ℕ => List.range (z y.1.1.1) :=
    PolyT.range (hz.comp (h := fun y : ((α × ℕ) × ℕ) × ℕ => y.1.1.1) (by fun_prop))
  have hn2 : PolyT fun y : (α × ℕ) × ℕ => List.range (n y.1.1) :=
    PolyT.range (hn.comp (h := fun y : (α × ℕ) × ℕ => y.1.1) (by fun_prop))
  have hpow : PolyT fun y : α × ℕ => 2 ^ min y.2 (δ y.1) :=
    two_pow (Unary.of_le (hδ.comp (h := fun y : α × ℕ => y.1) (by fun_prop))
      (min' (by fun_prop) (hδ.poly.comp (g := fun y : α × ℕ => y.1) (by fun_prop)))
      fun _ => min_le_right _ _)
  have hzp := hz.poly
  have hRa : PolyT fun y : ((α × ℕ) × ℕ) × ℕ => rAt (z y.1.1.1) (r y.1.1.1) y.1.1.2 y.1.2 y.2 :=
    TMEv_rAt_polyT (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hRb : PolyT fun y : (((α × ℕ) × ℕ) × ℕ) × ℕ =>
      rAt (z y.1.1.1.1) (r y.1.1.1.1) y.1.1.1.2 y.1.2 y.2 :=
    TMEv_rAt_polyT (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  unfold F10_GB
  refine PolyT.all (and' (decide_eq (sum (PolyT.map (sum (PolyT.map hRa hz2)) hz1)) hpow) ?_) (PolyT.range hδ)
  refine PolyT.all (decide_le (sum (PolyT.map (sum (PolyT.map ?_ hz3)) hz2)) ?_) hz1
  · exact ite' (decide_or (decide_eq (by fun_prop) (by fun_prop)) (decide_eq (by fun_prop)
      (by fun_prop))) hRb (const 0)
  · exact PolyT.length (PolyT.filter (decide_eq (mod (by fun_prop)
      (hzp.comp (g := fun y : ((α × ℕ) × ℕ) × ℕ => y.1.1.1) (by fun_prop))) (by fun_prop)) hn2)

/-! ## The four maps -/

theorem inKF_polyT : PolyT inKF := by
  have hN := F10_N_unary (l := fun p : List ℕ × List ℕ => p.1) (by fun_prop)
  have hδ := TMEv_tDelta_unary hN
  have hz := TMEv_tZ_unary hN
  have hNp := hN.poly
  have hδp := hδ.poly
  have hzp := hz.poly
  have hNb : PolyT fun y : (List ℕ × List ℕ) × ℕ => F10_N y.1.1 :=
    hNp.comp (g := fun y : (List ℕ × List ℕ) × ℕ => y.1) (by fun_prop)
  have hok := F10_ok_polyT (l := fun p : List ℕ × List ℕ => p.1) (by fun_prop)
  have h1 : PolyT fun p : List ℕ × List ℕ =>
      decide (p.2.length = tDelta (F10_N p.1) * tZ (F10_N p.1) * tZ (F10_N p.1)) :=
    decide_eq (PolyT.length (by fun_prop)) (mul (mul hδp hzp) hzp)
  have h2 : PolyT fun p : List ℕ × List ℕ => decide (∀ a ∈ p.2, a ≤ F10_N p.1) :=
    TMEv_dforall (l := fun p : List ℕ × List ℕ => p.2)
      (P := fun p a => a ≤ F10_N p.1) (by fun_prop) (decide_le (by fun_prop) hNb)
  have h3 := F10_GB_polyT (r := fun p : List ℕ × List ℕ => p.2) hN hδ hz (by fun_prop)
  have h := ite' (f := fun p : List ℕ × List ℕ =>
      decide (p.2.length = tDelta (F10_N p.1) * tZ (F10_N p.1) * tZ (F10_N p.1)) &&
      decide (∀ a ∈ p.2, a ≤ F10_N p.1) &&
      F10_GB (F10_N p.1) (tDelta (F10_N p.1)) (tZ (F10_N p.1)) p.2) (g := fun _ => false)
    (c := fun p => datOK p.1) hok (and' (and' h1 h2) h3) (const false)
  refine h.congr fun p => ?_
  unfold inKF
  split_ifs with h1
  · rw [F10_N_eq _ h1, ← F10_GB_eq]
    simp only [Bool.decide_and, Bool.and_assoc]
  · rfl

theorem zF_polyT : PolyT zF := by
  have hz := (TMEv_tZ_unary (F10_N_unary (l := fun l : List ℕ => l) (by fun_prop))).poly
  have h := ite' (f := fun l : List ℕ => tZ (F10_N l)) (g := fun _ => 1) (c := fun l => datOK l)
    (F10_ok_polyT (l := fun l : List ℕ => l) (by fun_prop)) hz (const 1)
  refine h.congr fun l => ?_
  unfold zF
  split_ifs with h1
  · rw [F10_N_eq _ h1]
  · rfl

theorem grpN_polyT : PolyT grpN := by
  have hz := (TMEv_tZ_unary (F10_N_unary (l := fun p : List ℕ × ℕ => p.1) (by fun_prop))).poly
  have h := ite' (f := fun p : List ℕ × ℕ => p.2 % tZ (F10_N p.1)) (g := fun _ => 0)
    (c := fun p => datOK p.1) (F10_ok_polyT (l := fun p : List ℕ × ℕ => p.1) (by fun_prop)) (mod (by fun_prop) hz) (const 0)
  refine h.congr fun p => ?_
  unfold grpN
  split_ifs with h1
  · rw [F10_N_eq _ h1]
  · rfl

theorem nconF_polyT : PolyT nconF := by
  have hz := (TMEv_tZ_unary (F10_N_unary (l := fun p : List ℕ × List ℕ => p.1) (by fun_prop))).poly
  have h := ite' (f := fun p : List ℕ × List ℕ => tZ (F10_N p.1)) (g := fun _ => 0)
    (c := fun p => datOK p.1) (F10_ok_polyT (l := fun p : List ℕ × List ℕ => p.1) (by fun_prop)) hz (const 0)
  refine h.congr fun p => ?_
  unfold nconF
  split_ifs with h1
  · rw [F10_N_eq _ h1]
  · rfl

end RingCSP.Steps
