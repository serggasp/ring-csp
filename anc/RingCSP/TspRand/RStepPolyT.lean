module

public import RingCSP.TspRand.RMDefs
public import RingCSP.TspRand.RDomPolyT
public import RingCSP.Cont.TMStepPolyT
public import RingCSP.Cont.IOPolyT

@[expose] public section

namespace RingCSP.TspRand

open Finset Groundwork Groundwork.PolyT RingCSPSpecCont RingCSP.Cont RingCSP.ContSp RingCSP.Cont.TM RingCSP.WFree

/-! ## Parsing the input (copied from `IOPolyT.lean`, where these lemmas are private) -/

private theorem RStepPolyT_len_head (r : List ℕ) :
    len (r.headD 0) + len (r.drop 1) ≤ len r + 2 := by
  cases r with
  | nil => simp [len_nil]; rfl
  | cons a t => simp [len_cons]; omega

private theorem RStepPolyT_parseArc : PolyT parseArc := by
  unfold parseArc
  fun_prop

private theorem RStepPolyT_len_parseArc (r : List ℕ) :
    len (parseArc r).1 + len (parseArc r).2 ≤ len r + 10 := by
  unfold parseArc
  simp only [len_pair]
  have h1 := RStepPolyT_len_head r
  have h2 := RStepPolyT_len_head (r.drop 1)
  have h3 := RStepPolyT_len_head (r.drop 2)
  have e2 : r.drop 2 = (r.drop 1).drop 1 := by simp
  have e3 : r.drop 3 = (r.drop 2).drop 1 := by simp
  rw [e3]
  rw [e2] at h3 ⊢
  omega

private theorem RStepPolyT_loop {α : Type} [Groundwork.Enc α] (p : List ℕ → α × List ℕ)
    (hp : PolyT p) (K : ℕ) (hK : ∀ r, len (p r).1 + len (p r).2 ≤ len r + K) :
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

private theorem RStepPolyT_loopArc : PolyT fun x : ℕ × List ℕ => loopIO parseArc x.1 x.2 :=
  RStepPolyT_loop parseArc RStepPolyT_parseArc 10 RStepPolyT_len_parseArc

private theorem RStepPolyT_parseDigRest : PolyT parseDigRest := by
  have hL : PolyT fun l : List ℕ => loopIO parseArc ((l.drop 2).headD 0) (l.drop 3) :=
    RStepPolyT_loopArc.comp (g := fun l : List ℕ => ((l.drop 2).headD 0, l.drop 3)) (by fun_prop)
  have h1 := PolyT.comp (f := Prod.fst) (by fun_prop) hL
  have h2 := PolyT.comp (f := Prod.snd) (by fun_prop) hL
  unfold parseDigRest
  simp only
  fun_prop

/-! ## The weighted digraph `gW` and the decoder -/

private def RStepPolyT_arc (A : DigT) (ρ : List ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  ((A.2.2.getD i (0, 0, 0)).1, (A.2.2.getD i (0, 0, 0)).2.1,
    bMul A.1 A.2.2.length * (A.2.2.getD i (0, 0, 0)).2.2 + ρ.getD i 0)

private theorem RStepPolyT_gW_eq (A : DigT) (ρ : List ℕ) :
    ofDig (gW (toDig A) ρ) = (A.1, bMul A.1 A.2.2.length * A.2.1 + 2 * A.2.2.length,
      (List.range A.2.2.length).map (RStepPolyT_arc A ρ)) := rfl

private theorem RStepPolyT_arc_polyT {α : Type} [Enc α] {A : α → DigT} {ρ : α → List ℕ}
    (hA : PolyT A) (hρ : PolyT ρ) : PolyT fun p : α × ℕ => RStepPolyT_arc (A p.1) (ρ p.1) p.2 := by
  unfold RStepPolyT_arc bMul
  fun_prop

theorem RStepPolyT_gW {α : Type} [Enc α] {A : α → DigT} {ρ : α → List ℕ} (hA : PolyT A)
    (hρ : PolyT ρ) : PolyT fun x => ofDig (gW (toDig (A x)) (ρ x)) := by
  have hM : Unary fun x => (A x).2.2.length :=
    Unary.of_length (w := fun x => (A x).2.2) (by fun_prop)
  have hR : PolyT fun x => List.range (A x).2.2.length := PolyT.range hM
  have hL : PolyT fun x => (List.range (A x).2.2.length).map (RStepPolyT_arc (A x) (ρ x)) :=
    PolyT.map (RStepPolyT_arc_polyT hA hρ) hR
  have hn : PolyT fun x => (A x).1 := by fun_prop
  have hW : PolyT fun x => bMul (A x).1 (A x).2.2.length * (A x).2.1 + 2 * (A x).2.2.length := by
    unfold bMul; fun_prop
  exact (prodMk hn (prodMk hW hL)).congr fun x => (RStepPolyT_gW_eq (A x) (ρ x)).symm

theorem RStepPolyT_decR : PolyT decR := by
  have hP : PolyT fun w : List Bool => parseDigRest (RingCSP.Group3.decNats w) :=
    RStepPolyT_parseDigRest.comp RingCSP.Group3.decNats_polyT
  have hA : PolyT fun w : List Bool => (parseDigRest (RingCSP.Group3.decNats w)).1 :=
    PolyT.comp (f := Prod.fst) (by fun_prop) hP
  have hρ : PolyT fun w : List Bool => (parseDigRest (RingCSP.Group3.decNats w)).2 :=
    PolyT.comp (f := Prod.snd) (by fun_prop) hP
  unfold decR
  exact RStepPolyT_gW hA hρ

/-- The scope of the constraint of group `h`, as a polynomial-time function. -/
theorem RStepPolyT_scope {α : Type} [Enc α] {T : α → DigT} {R : α → List ℕ} (hT : PolyT T)
    (hn : Unary fun x => (T x).1) (hR : PolyT R) {h : α → ℕ} (hh : PolyT h) :
    PolyT fun x => rScope (toDig (T x)) (R x) (h x) := by
  have hL : PolyT fun x => rBList (tZ (T x).1) := rBList_polyT (TMEv_tZ_unary hn)
  have hB := rBits_unary (T := fun y : α × (ℕ × ℕ) => T y.1) (R := fun y => R y.1)
    (b := fun y => y.2) (by fun_prop) (hn.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  have hO := rOff_polyT (T := fun y : (α × (ℕ × ℕ)) × ℕ => T y.1.1) (R := fun y => R y.1.1)
    (b := fun y => y.1.2) (by fun_prop) (hn.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  unfold rScope rScBlocks
  refine PolyT.flatMap (PolyT.map (by fun_prop) (PolyT.range hB)) ?_
  exact PolyT.filter (by fun_prop) hL

/-! ## The guard, the clamped context, the bounds -/

private theorem RStepPolyT_replicate {α β : Type} [Enc α] [Enc β] {k : α → ℕ} {b : α → β}
    (hk : Unary k) (hb : PolyT b) : PolyT fun x => List.replicate (k x) (b x) := by
  have h : PolyT fun x => (List.replicate (k x) ()).map fun _ => b x :=
    PolyT.map (by fun_prop) hk
  exact h.congr fun x => by simp

private theorem RStepPolyT_nats {α : Type} [Enc α] {T : α → DigT} (hT : PolyT T) :
    PolyT fun x => (toDig (T x)).nats := by
  unfold Digraph.nats toDig
  fun_prop

private theorem RStepPolyT_nOK {α : Type} [Enc α] {f : α → TC} (hf : PolyT f) :
    PolyT fun x => nOK (f x) := by
  unfold nOK toDig; fun_prop

/-- The context with `n` cut to the pad length (equal to it under `nOK`). -/
private def RStepPolyT_cl (x : TC) : DigT := (min x.1.1 x.2.length, x.1.2)

private theorem RStepPolyT_cl_eq (x : TC) (h : nOK x = true) : RStepPolyT_cl x = x.1 := by
  unfold nOK toDig at h
  simp only [decide_eq_true_eq] at h
  unfold RStepPolyT_cl
  rw [min_eq_left h]

private theorem RStepPolyT_cl_polyT {α : Type} [Enc α] {f : α → TC} (hf : PolyT f) :
    PolyT fun x => RStepPolyT_cl (f x) := by
  unfold RStepPolyT_cl; fun_prop

private theorem RStepPolyT_cl_unary {α : Type} [Enc α] {f : α → TC} (hf : PolyT f) :
    Unary fun x => (RStepPolyT_cl (f x)).1 :=
  unary_min_length (by fun_prop) (by fun_prop)

private theorem RStepPolyT_bounds {α : Type} [Enc α] {f : α → TC} (hf : PolyT f) :
    PolyT fun x => rBoundsS (f x) := by
  have hC := RStepPolyT_cl_polyT hf
  have hz := TMEv_tZ_unary (RStepPolyT_cl_unary hf)
  have hk : Unary fun x => tZ (RStepPolyT_cl (f x)).1 * tZ (RStepPolyT_cl (f x)).1 := hz.mul hz
  have h := ite' (c := fun x => nOK (f x) = true)
    (f := fun x => List.replicate (tZ (RStepPolyT_cl (f x)).1 * tZ (RStepPolyT_cl (f x)).1)
      (RStepPolyT_cl (f x)).1)
    (g := fun _ => []) (decide_eq_true (RStepPolyT_nOK hf))
    (RStepPolyT_replicate hk (by fun_prop)) (const [])
  refine h.congr fun x => ?_
  unfold rBoundsS
  split_ifs with h1
  · rw [RStepPolyT_cl_eq _ h1]; rfl
  · rfl

/-! ## The step functions `rStart`, `rNext` -/

theorem RStepPolyT_start : PolyT rStart := by
  have hB : PolyT fun x : TC => rBoundsS x := RStepPolyT_bounds PolyT.id'
  have h := ite' (c := fun x : TC => nOK x = true)
    (f := fun x => some (x, (rBoundsS x).map fun _ => 0)) (g := fun _ => none)
    (decide_eq_true (RStepPolyT_nOK (PolyT.id' (α := TC))))
    (by fun_prop) (const none)
  refine h.congr fun x => ?_
  rfl

theorem RStepPolyT_next : PolyT rNext := by
  have hB : PolyT fun s : RSt => rBoundsS s.1 := RStepPolyT_bounds (PolyT.fst PolyT.id')
  have hN : PolyT fun s : RSt => SC.nextBL (rBoundsS s.1) s.2 :=
    TMSt_nextBL_polyT hB (by fun_prop)
  unfold rNext
  fun_prop

/-! ## The guard `rGood` as a Boolean -/

private theorem RStepPolyT_sum_range (z : ℕ) (f : ℕ → ℕ) :
    ∑ p ∈ Finset.range z, f p = ((List.range z).map f).sum := by
  induction z with
  | zero => simp
  | succ z ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

private theorem RStepPolyT_grpCard (n z h : ℕ) :
    grpCard n z h = ((List.range n).filter fun v => decide (v % z = h)).length := by
  unfold grpCard
  rfl

/-- `RGuessOK` and the length of `r` as a Boolean. -/
private def RStepPolyT_GB (n z : ℕ) (r : List ℕ) : Bool :=
  decide (r.length = z * z) && (List.range z).all fun p =>
    decide (((List.range z).map fun q => rgAt z r p q).sum =
        ((List.range n).filter fun v => decide (v % z = p)).length) &&
      decide (((List.range z).map fun q => rgAt z r q p).sum =
        ((List.range n).filter fun v => decide (v % z = p)).length)

private theorem RStepPolyT_good_eq (P : Digraph) (r : List ℕ) :
    decide (rGood P r) = (decide (P.n ≤ P.arcs.length) && RStepPolyT_GB P.n (tZ P.n) r) := by
  rw [Bool.eq_iff_iff]
  simp only [rGood, RGuessOK, RStepPolyT_GB, decide_eq_true_eq, Bool.and_eq_true,
    List.all_eq_true, List.mem_range, RStepPolyT_sum_range, RStepPolyT_grpCard]

private theorem RStepPolyT_GB_polyT {α : Type} [Enc α] {n z : α → ℕ} {r : α → List ℕ}
    (hn : Unary n) (hz : Unary z) (hr : PolyT r) :
    PolyT fun x => RStepPolyT_GB (n x) (z x) (r x) := by
  have hz1 : PolyT fun y : α × ℕ => List.range (z y.1) :=
    PolyT.range (hz.comp (h := fun y : α × ℕ => y.1) (by fun_prop))
  have hn1 : PolyT fun y : α × ℕ => List.range (n y.1) :=
    PolyT.range (hn.comp (h := fun y : α × ℕ => y.1) (by fun_prop))
  have hzp : PolyT z := hz.poly
  have hRa : PolyT fun y : (α × ℕ) × ℕ => rgAt (z y.1.1) (r y.1.1) y.1.2 y.2 := by
    unfold rgAt; fun_prop
  have hRb : PolyT fun y : (α × ℕ) × ℕ => rgAt (z y.1.1) (r y.1.1) y.2 y.1.2 := by
    unfold rgAt; fun_prop
  have hC : PolyT fun y : (α × ℕ) × ℕ => decide (y.2 % z y.1.1 = y.1.2) := by
    fun_prop
  have hCnt : PolyT fun y : α × ℕ =>
      ((List.range (n y.1)).filter fun v => decide (v % z y.1 = y.2)).length :=
    PolyT.length (PolyT.filter hC hn1)
  have hRow : PolyT fun y : α × ℕ =>
      ((List.range (z y.1)).map fun q => rgAt (z y.1) (r y.1) y.2 q).sum :=
    PolyT.sum (PolyT.map hRa hz1)
  have hCol : PolyT fun y : α × ℕ =>
      ((List.range (z y.1)).map fun q => rgAt (z y.1) (r y.1) q y.2).sum :=
    PolyT.sum (PolyT.map hRb hz1)
  have hRowEq : PolyT fun y : α × ℕ => decide
      (((List.range (z y.1)).map fun q => rgAt (z y.1) (r y.1) y.2 q).sum =
        ((List.range (n y.1)).filter fun v => decide (v % z y.1 = y.2)).length) :=
    decide_eq hRow hCnt
  have hColEq : PolyT fun y : α × ℕ => decide
      (((List.range (z y.1)).map fun q => rgAt (z y.1) (r y.1) q y.2).sum =
        ((List.range (n y.1)).filter fun v => decide (v % z y.1 = y.2)).length) :=
    decide_eq hCol hCnt
  have hAll : PolyT fun x => (List.range (z x)).all fun p =>
      decide (((List.range (z x)).map fun q => rgAt (z x) (r x) p q).sum =
          ((List.range (n x)).filter fun v => decide (v % z x = p)).length) &&
        decide (((List.range (z x)).map fun q => rgAt (z x) (r x) q p).sum =
          ((List.range (n x)).filter fun v => decide (v % z x = p)).length) :=
    PolyT.all (and' hRowEq hColEq) (PolyT.range hz)
  unfold RStepPolyT_GB
  exact and' (decide_eq (PolyT.length hr) (PolyT.mul hzp hzp)) hAll

/-- The guard `rGood` as a Boolean function of the state. -/
private theorem RStepPolyT_rGood {α : Type} [Enc α] {T : α → DigT} {R : α → List ℕ}
    (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R) :
    PolyT fun x => decide (rGood (toDig (T x)) (R x)) := by
  have hG := RStepPolyT_GB_polyT (n := fun x => (T x).1) (z := fun x => tZ (T x).1) hn
    (TMEv_tZ_unary hn) hR
  have hN : PolyT fun x => (T x).1 := by fun_prop
  have hL : PolyT fun x => (T x).2.2.length := PolyT.length (by fun_prop)
  have hd : PolyT fun x => decide ((toDig (T x)).n ≤ (toDig (T x)).arcs.length) :=
    decide_le hN hL
  exact (and' hd hG).congr fun x => (RStepPolyT_good_eq (toDig (T x)) (R x)).symm

theorem RStepPolyT_ok : PolyT rOK := by
  have hC : PolyT fun s : RSt => RStepPolyT_cl s.1 :=
    RStepPolyT_cl_polyT (f := fun s : RSt => s.1) (by fun_prop)
  have hn : Unary fun s : RSt => (RStepPolyT_cl s.1).1 :=
    RStepPolyT_cl_unary (f := fun s : RSt => s.1) (by fun_prop)
  have hB : PolyT fun s : RSt => decide (rGood (toDig (RStepPolyT_cl s.1)) s.2) :=
    RStepPolyT_rGood hC hn (by fun_prop)
  have h := ite' (c := fun s : RSt => nOK s.1 = true)
    (f := fun s : RSt => decide (rGood (toDig (RStepPolyT_cl s.1)) s.2))
    (g := fun _ => false)
    (decide_eq_true (RStepPolyT_nOK (f := fun s : RSt => s.1) (by fun_prop))) hB (const false)
  refine h.congr fun s => ?_
  unfold rOK
  split_ifs with h1
  · rw [RStepPolyT_cl_eq _ h1]
  · rfl

private theorem RStepPolyT_nOK_of_rOK (s : RSt) (h : rOK s = true) : nOK s.1 = true := by
  unfold rOK at h
  by_cases h1 : nOK s.1 = true
  · exact h1
  · simp [h1] at h

theorem RStepPolyT_inst : PolyT rInst := by
  have hC : PolyT fun s : RSt => RStepPolyT_cl s.1 :=
    RStepPolyT_cl_polyT (f := fun s : RSt => s.1) (by fun_prop)
  have hn : Unary fun s : RSt => (RStepPolyT_cl s.1).1 :=
    RStepPolyT_cl_unary (f := fun s : RSt => s.1) (by fun_prop)
  have hR : PolyT fun s : RSt => s.2 := by fun_prop
  have hNv : Unary fun s : RSt => rNv (toDig (RStepPolyT_cl s.1)) s.2 :=
    rNv_unary hC hn hR
  have hC2 : PolyT fun p : RSt × ℕ => RStepPolyT_cl p.1.1 :=
    RStepPolyT_cl_polyT (f := fun p : RSt × ℕ => p.1.1) (by fun_prop)
  have hn2 : Unary fun p : RSt × ℕ => (RStepPolyT_cl p.1.1).1 :=
    RStepPolyT_cl_unary (f := fun p : RSt × ℕ => p.1.1) (by fun_prop)
  have hR2 : PolyT fun p : RSt × ℕ => p.1.2 := by fun_prop
  have hS : PolyT fun p : RSt × ℕ => rScope (toDig (RStepPolyT_cl p.1.1)) p.1.2 p.2 :=
    RStepPolyT_scope (T := fun p : RSt × ℕ => RStepPolyT_cl p.1.1) (R := fun p => p.1.2)
      hC2 hn2 hR2 (by fun_prop)
  have hZ : PolyT fun s : RSt => List.range (tZ (toDig (RStepPolyT_cl s.1)).n) :=
    PolyT.range (TMEv_tZ_unary hn)
  have hB : PolyT fun s : RSt => rBCsp (toDig (RStepPolyT_cl s.1)) s.2 := by
    unfold rBCsp
    exact prodMk (append (RStepPolyT_nats hC) hR)
      (prodMk (RStepPolyT_replicate hNv (const 2))
        (prodMk (PolyT.map hS hZ) (const _)))
  have h := ite' (c := fun s : RSt => rOK s = true)
    (f := fun s : RSt => rBCsp (toDig (RStepPolyT_cl s.1)) s.2)
    (g := fun _ => (([], [], [], []) : BCsp))
    (decide_eq_true RStepPolyT_ok) hB (const _)
  refine h.congr fun s => ?_
  unfold rInst
  split_ifs with h1
  · rw [RStepPolyT_cl_eq _ (RStepPolyT_nOK_of_rOK s h1)]
  · rfl

/-! ## The division and the decoder -/

theorem RStepPolyT_div : PolyT rDiv := by
  unfold rDiv bMul
  have hx : PolyT fun q : (TC × Option ℕ) × ℕ => q.1 := PolyT.fst PolyT.id'
  have hn : PolyT fun q : (TC × Option ℕ) × ℕ => q.1.1.1.1 := by
    have h1 : PolyT fun q : (TC × Option ℕ) × ℕ => q.1.1.1 := by
      have h2 : PolyT fun q : (TC × Option ℕ) × ℕ => q.1.1 := by
        have h3 : PolyT fun q : (TC × Option ℕ) × ℕ => q.1.1 := PolyT.fst hx
        exact h3
      exact PolyT.fst h2
    exact PolyT.fst h1
  have hM : PolyT fun q : (TC × Option ℕ) × ℕ => q.1.1.1.2.2.length := by
    have h1 : PolyT fun q : (TC × Option ℕ) × ℕ => q.1.1.1.2.2 := by
      have h2 : PolyT fun q : (TC × Option ℕ) × ℕ => q.1.1.1.2 := PolyT.snd (PolyT.comp
        (f := fun t : DigT => t) (by fun_prop) (PolyT.fst (PolyT.fst hx)))
      exact PolyT.snd h2
    exact PolyT.length h1
  have hd : PolyT fun q : (TC × Option ℕ) × ℕ => 2 * q.1.1.1.1 * q.1.1.1.2.2.length + 1 :=
    PolyT.add (PolyT.mul (PolyT.mul (PolyT.const 2) hn) hM) (PolyT.const 1)
  have hq : PolyT fun q : (TC × Option ℕ) × ℕ => q.2 := PolyT.snd PolyT.id'
  have hf : PolyT fun q : (TC × Option ℕ) × ℕ => q.2 / (2 * q.1.1.1.1 * q.1.1.1.2.2.length + 1) :=
    PolyT.div hq hd
  exact PolyT.optionMap hf (PolyT.snd PolyT.id')

/-- **P04.** -/
theorem rSteps_polyT :
    PolyT rStart ∧ PolyT rNext ∧ PolyT rOK ∧ PolyT rInst ∧ PolyT rDiv ∧ PolyT decR :=
  ⟨RStepPolyT_start, RStepPolyT_next, RStepPolyT_ok, RStepPolyT_inst, RStepPolyT_div,
    RStepPolyT_decR⟩

end RingCSP.TspRand
