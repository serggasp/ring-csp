module

public import RingCSP.Cont.YMDefs
public import RingCSP.Cont.IOPolyT
public import ToTuring.Lib.List3
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2

@[expose] public section

namespace RingCSP.Cont.Y

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM RingCSP.Unif Groundwork
  Groundwork.PolyT

private theorem YSt_optMin_eq (a b : Option ℕ) :
    optMin a b = a.elim b fun x => b.elim (some x) fun y => some (min x y) := by
  cases a <;> cases b <;> rfl

private theorem YSt_optMax_eq (a b : Option ℕ) :
    optMax a b = a.elim b fun x => b.elim (some x) fun y => some (max x y) := by
  cases a <;> cases b <;> rfl

private theorem YSt_yOp_polyT (mode : YMode) :
    PolyT (fun p : Option ℕ × ℕ × Option ℕ => yOp mode p.1 p.2.2) := by
  unfold yOp
  split
  · exact (show PolyT fun p : Option ℕ × ℕ × Option ℕ => p.1.elim p.2.2 fun x =>
      p.2.2.elim (some x) fun y => some (min x y) by fun_prop).congr fun p => (YSt_optMin_eq _ _).symm
  · exact (show PolyT fun p : Option ℕ × ℕ × Option ℕ => p.1.elim p.2.2 fun x =>
      p.2.2.elim (some x) fun y => some (max x y) by fun_prop).congr fun p => (YSt_optMax_eq _ _).symm

private theorem YSt_yDec_polyT (mode : YMode) : PolyT (yDec mode) := by
  unfold yDec
  split
  · exact decOri_polyT
  · exact (show PolyT fun w : List Bool => ((0 : ℕ), decVDig w) by
      have := decVDig_polyT; fun_prop)

private theorem YSt_log_polyT {α : Type} [Enc α] {n : α → ℕ} (hn : PolyT n) :
    PolyT fun x => Nat.log 2 (n x) :=
  (log2' hn).congr fun _ => Nat.log2_eq_log_two

private theorem YSt_hEll_polyT {α : Type} [Enc α] {n : α → ℕ} (hn : PolyT n) :
    PolyT fun x => hEll (n x) := by
  have : PolyT fun x => hLog (n x) := by unfold hLog; exact YSt_log_polyT (by fun_prop)
  unfold hEll; fun_prop

private theorem YSt_tKPar_polyT : PolyT tKPar := by
  have h1 := YSt_hEll_polyT (n := fun t : DigT => t.1) (by fun_prop)
  unfold tKPar hD
  exact prodMk (by fun_prop) (prodMk h1 (mul (const 72) (pow_const (add (div (by fun_prop) h1)
    (const 1)) 2)))

/-! ## The digraph `D_r` -/

/-- The factor of the arc weights of `G` in `D_r`. -/
private def YSt_aw (mode : YMode) (vw : List ℕ) : ℕ :=
  match mode with
  | .long => 0
  | .pc => 1
  | .orient => vw.sum + 1

/-- The detour weight, from `(vw, u)`. -/
private def YSt_dw (mode : YMode) (p : List ℕ × ℕ) : ℕ := if mode = .long then 1 else p.1.getD p.2 0

@[fun_prop] private theorem YSt_dw_polyT (mode : YMode) : PolyT (YSt_dw mode) := by
  unfold YSt_dw; split <;> fun_prop

private theorem YSt_arcWt_eq (mode : YMode) (I : VDigraph) (w : ℕ) :
    yArcWt I mode w = YSt_aw mode I.vw * w := by
  cases mode <;> simp [yArcWt, YSt_aw, vwSum]

private theorem YSt_detWt_eq (mode : YMode) (I : VDigraph) (u : ℕ) :
    yDetWt I mode u = YSt_dw mode (I.vw, u) := by
  cases mode <;> simp [yDetWt, YSt_dw]

private theorem YSt_yOther_polyT0 : PolyT fun p : ℕ × ℕ => yOther p.1 p.2 := by
  unfold yOther; fun_prop

@[fun_prop] private theorem YSt_yOther_polyT {α : Type} [Enc α] {a b : α → ℕ} (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => yOther (a x) (b x) :=
  YSt_yOther_polyT0.comp (g := fun x => (a x, b x)) (by fun_prop)

@[fun_prop] private theorem YSt_aw_polyT (mode : YMode) : PolyT (YSt_aw mode) := by
  cases mode
  · exact (const 0).congr fun _ => rfl
  · exact (const 1).congr fun _ => rfl
  · exact (show PolyT fun v : List ℕ => v.sum + 1 by fun_prop).congr fun _ => rfl

/-- `D_r` in explicit form (arc set given by a list `L`). -/
private def YSt_yDF (mode : YMode) (t : VDigT) (r : ℕ) (ab : Bool) (L : List ℕ) : DigT :=
  (3 * t.1.1, (t.2.1.sum + 1) * (t.1.2.1 + 1),
    (((List.range t.1.1).filter (· != r)).map fun u => (2 * u, 2 * u + 1, 0)) ++
    (((List.range t.1.2.2.length).filter fun i => decide (i ∈ L)).map fun i =>
      (2 * (t.1.2.2.getD i (0, 0, 0)).1 + 1, 2 * (t.1.2.2.getD i (0, 0, 0)).2.1,
        YSt_aw mode t.2.1 * (t.1.2.2.getD i (0, 0, 0)).2.2)) ++
    [(2 * r, 2 * t.1.1, 0), (2 * t.1.1 + (t.1.1 - 1), 2 * r + 1, 0)] ++
    (((List.range (t.1.1 - 1)).map (· + 1)).flatMap fun j =>
      [(2 * t.1.1 + (j - 1), 2 * (yOther r j),
          YSt_dw mode (t.2.1, yOther r j)),
        (2 * (yOther r j) + 1, 2 * t.1.1 + j, 0)] ++
      [(2 * t.1.1 + (j - 1), 2 * t.1.1 + j, 0)].filter fun _ =>
        ab || decide (r < yOther r j)))

private theorem YSt_yDF_eq (mode : YMode) (t : VDigT) (r : ℕ) (ab : Bool) (A : Finset ℕ)
    (L : List ℕ) (hA : ∀ i, i ∈ A ↔ i ∈ L) :
    ofDig (yD (toVDig t) mode r ab A) = YSt_yDF mode t r ab L := by
  simp only [ofDig, yD, yW, vwSum, toVDig, toDig, YSt_yDF, YSt_arcWt_eq, YSt_detWt_eq]
  rw [List.range'_eq_map_range]
  have e1 : (List.range t.1.1).filter (fun x => decide (x ≠ r)) =
      (List.range t.1.1).filter (fun x => x != r) := List.filter_congr fun x _ => by
    by_cases h : x = r <;> simp [h]
  have e2 : (List.range t.1.2.2.length).filter (fun x => decide (x ∈ A)) =
      (List.range t.1.2.2.length).filter (fun x => decide (x ∈ L)) :=
    List.filter_congr fun x _ => by simp [hA x]
  have e3 : (List.range (t.1.1 - 1)).map (fun x => 1 + x) = (List.range (t.1.1 - 1)).map (· + 1) :=
    List.map_congr_left fun x _ => Nat.add_comm _ _
  rw [e1, e2, e3]
  congr 3
  refine List.flatMap_congr fun j _ => ?_
  congr 1
  split <;> simp_all

private theorem YSt_det_polyT {α : Type} [Enc α] (mode : YMode) {T : α → VDigT} {r : α → ℕ}
    {ab : α → Bool} (hT : PolyT T) (hr : PolyT r) (hab : PolyT ab) :
    PolyT fun p : α × ℕ =>
      [(2 * (T p.1).1.1 + (p.2 - 1), 2 * (yOther (r p.1) p.2),
          YSt_dw mode ((T p.1).2.1, yOther (r p.1) p.2)),
        (2 * (yOther (r p.1) p.2) + 1, 2 * (T p.1).1.1 + p.2, 0)] ++
      [(2 * (T p.1).1.1 + (p.2 - 1), 2 * (T p.1).1.1 + p.2, 0)].filter fun _ =>
        ab p.1 || decide (r p.1 < yOther (r p.1) p.2) := by
  have h3 : PolyT fun p : α × ℕ => ab p.1 || decide (r p.1 < yOther (r p.1) p.2) := by
    fun_prop
  have h4 : PolyT fun p : α × ℕ => [(2 * (T p.1).1.1 + (p.2 - 1), 2 * (T p.1).1.1 + p.2, 0)] := by
    fun_prop
  have h5 : PolyT fun p : α × ℕ => [(2 * (T p.1).1.1 + (p.2 - 1), 2 * (T p.1).1.1 + p.2, 0)].filter
      fun _ => ab p.1 || decide (r p.1 < yOther (r p.1) p.2) :=
    filter (f := fun p _ => ab p.1 || decide (r p.1 < yOther (r p.1) p.2))
      (h3.comp (g := fun q : (α × ℕ) × (ℕ × ℕ × ℕ) => q.1) (by fun_prop)) h4
  have h1 : PolyT fun p : α × ℕ => (2 * (T p.1).1.1 + (p.2 - 1),
      2 * (yOther (r p.1) p.2), YSt_dw mode ((T p.1).2.1, yOther (r p.1) p.2)) := by
    fun_prop
  have h2 : PolyT fun p : α × ℕ => (2 * (yOther (r p.1) p.2) + 1,
      2 * (T p.1).1.1 + p.2, 0) := by fun_prop
  exact append (cons' h1 (cons' h2 (const []))) h5

private theorem YSt_t2_polyT {α : Type} [Enc α] (mode : YMode) {T : α → VDigT}
    {L : α → List ℕ} (hT : PolyT T) (hL : PolyT L) :
    PolyT fun x => (((List.range (T x).1.2.2.length).filter fun i => decide (i ∈ L x)).map
      fun i => (2 * ((T x).1.2.2.getD i (0, 0, 0)).1 + 1, 2 * ((T x).1.2.2.getD i (0, 0, 0)).2.1,
        YSt_aw mode (T x).2.1 * ((T x).1.2.2.getD i (0, 0, 0)).2.2)) := by
  have hRm : PolyT fun x => List.range (T x).1.2.2.length :=
    PolyT.range (Unary.of_length (by fun_prop))
  fun_prop

private theorem YSt_yDF_polyT {α : Type} [Enc α] (mode : YMode) {T : α → VDigT} {r : α → ℕ}
    {ab : α → Bool} {L : α → List ℕ} (hT : PolyT T)
    (hn : Unary fun x => (T x).1.1) (hr : PolyT r) (hab : PolyT ab) (hL : PolyT L) :
    PolyT fun x => YSt_yDF mode (T x) (r x) (ab x) (L x) := by
  have t4 : PolyT fun x => [(2 * r x, 2 * (T x).1.1, 0), (2 * (T x).1.1 + ((T x).1.1 - 1), 2 * r x + 1, 0)] := by
    fun_prop
  have t5 : PolyT fun x => 3 * (T x).1.1 := by fun_prop
  have t6 : PolyT fun x => ((T x).2.1.sum + 1) * ((T x).1.2.1 + 1) := by fun_prop
  have t3 : PolyT fun x => (((List.range ((T x).1.1 - 1)).map (· + 1)).flatMap fun j =>
      [(2 * (T x).1.1 + (j - 1), 2 * (yOther (r x) j),
          YSt_dw mode ((T x).2.1, yOther (r x) j)),
        (2 * (yOther (r x) j) + 1, 2 * (T x).1.1 + j, 0)] ++
      [(2 * (T x).1.1 + (j - 1), 2 * (T x).1.1 + j, 0)].filter fun _ =>
        ab x || decide (r x < yOther (r x) j)) := by
    have hR1 : PolyT fun x => List.range ((T x).1.1 - 1) :=
      PolyT.range (Unary.of_le hn (by have := hn.poly; fun_prop) fun _ => Nat.sub_le _ _)
    exact flatMap (YSt_det_polyT mode hT hr hab) (by fun_prop)
  have t1 : PolyT fun x => (((List.range (T x).1.1).filter (· != r x)).map
      fun u => (2 * u, 2 * u + 1, 0)) := by
    have hR : PolyT fun x => List.range (T x).1.1 := PolyT.range hn
    fun_prop
  have t2 := YSt_t2_polyT mode hT hL
  exact prodMk t5 (prodMk t6 (append (append (append t1 t2) t4) t3))

/-! ## The guard -/

/-- The instance of a context with `n` cut to the pad length (`= c.1.2` under `yOK`). -/
private def YSt_cl (c : YC) : VDigT := ((min c.1.2.1.1 c.2.length, c.1.2.1.2), c.1.2.2)

private theorem YSt_cl_polyT : PolyT YSt_cl := by unfold YSt_cl; fun_prop

private theorem YSt_cl_unary : Unary fun c : YC => (YSt_cl c).1.1 :=
  Unary.of_le (Unary.of_length (show PolyT fun c : YC => c.2 by fun_prop))
    (show PolyT fun c : YC => min c.1.2.1.1 c.2.length by fun_prop) fun _ => min_le_right _ _

private theorem YSt_cl_eq {c : YC} (h : yOK c = true) : YSt_cl c = c.1.2 := by
  unfold yOK at h
  simp only [decide_eq_true_eq] at h
  simp [YSt_cl, min_eq_left h]

private theorem YSt_roots_polyT {α : Type} [Enc α] {T : α → VDigT} (hT : PolyT T)
    (hn : Unary fun x => (T x).1.1) : PolyT fun x => yRoots (toVDig (T x)) := by
  have hR : PolyT fun x => List.range (T x).1.1 := PolyT.range hn
  unfold yRoots toVDig toDig
  fun_prop

private theorem YSt_rootsG_eq (c : YC) :
    yRootsG c = if yOK c = true then yRoots (toVDig (YSt_cl c)) else ([], false) := by
  unfold yRootsG
  split
  · rename_i h; rw [YSt_cl_eq h]
  · rfl

private theorem YSt_rootsG_polyT : PolyT yRootsG := by
  have h := YSt_roots_polyT YSt_cl_polyT YSt_cl_unary
  refine PolyT.congr ?_ fun c => (YSt_rootsG_eq c).symm
  have : PolyT fun c : YC => yOK c := by unfold yOK; fun_prop
  fun_prop

private theorem YSt_ctx_eq (mode : YMode) (p : (YC × List ℕ) × ℕ) :
    yCtxAt mode p = if yOK p.1.1 = true ∧ 0 < p.1.1.1.2.1.2.2.length then
      (YSt_yDF mode (YSt_cl p.1.1)
        ((yRootsG p.1.1).1.getD (p.2 / p.1.1.1.2.1.2.2.length) 0) (yRootsG p.1.1).2
        (p.2 % p.1.1.1.2.1.2.2.length :: p.1.2), p.1.1.2)
    else ((0, 0, []), p.1.1.2) := by
  unfold yCtxAt
  dsimp only
  split
  · rename_i h
    rw [← YSt_yDF_eq, YSt_cl_eq h.1]
    intro i
    simp
  · rfl

private theorem YSt_ctx_polyT (mode : YMode) : PolyT (yCtxAt mode) := by
  have hT : PolyT fun p : (YC × List ℕ) × ℕ => YSt_cl p.1.1 :=
    YSt_cl_polyT.comp (g := fun p : (YC × List ℕ) × ℕ => p.1.1) (by fun_prop)
  have hn : Unary fun p : (YC × List ℕ) × ℕ => (YSt_cl p.1.1).1.1 :=
    YSt_cl_unary.comp (h := fun p : (YC × List ℕ) × ℕ => p.1.1) (by fun_prop)
  have hRt : PolyT fun p : (YC × List ℕ) × ℕ => yRootsG p.1.1 :=
    YSt_rootsG_polyT.comp (g := fun p : (YC × List ℕ) × ℕ => p.1.1) (by fun_prop)
  have hr : PolyT fun p : (YC × List ℕ) × ℕ =>
      (yRootsG p.1.1).1.getD (p.2 / p.1.1.1.2.1.2.2.length) 0 :=
    getD (fst hRt) (div (snd id') (length (show PolyT fun p : (YC × List ℕ) × ℕ =>
      p.1.1.1.2.1.2.2 by clear hT hn hRt; fun_prop))) (const 0)
  have hab : PolyT fun p : (YC × List ℕ) × ℕ => (yRootsG p.1.1).2 := by
    clear hT hn hr; fun_prop
  have hL : PolyT fun p : (YC × List ℕ) × ℕ => p.2 % p.1.1.1.2.1.2.2.length :: p.1.2 :=
    cons' (mod (snd id') (length (show PolyT fun p : (YC × List ℕ) × ℕ =>
      p.1.1.1.2.1.2.2 by clear hT hn hRt hr hab; fun_prop))) (by clear hT hn hRt hr hab; fun_prop)
  have hD := YSt_yDF_polyT mode hT hn hr hab hL
  clear hT hn hr hab hL
  have hok : PolyT fun p : (YC × List ℕ) × ℕ => yOK p.1.1 := by
    clear hD; unfold yOK; fun_prop
  refine PolyT.congr ?_ fun p => (YSt_ctx_eq mode p).symm
  fun_prop

/-! ## The finisher -/

private theorem YSt_len_optMax_le (a : Option ℕ) (v : ℕ) :
    len (optMax a (some v)) ≤ len a + len (some v) := by
  cases a with
  | none => simp [optMax]
  | some a =>
    simp only [optMax, len_some]
    rcases le_total a v with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega

private abbrev YSt_P : Type := (VDigT × ℕ × List ℕ) × Option ℕ × ℕ

private theorem YSt_combO_polyT :
    PolyT fun q : VDigT × ℕ × List ℕ => yComb (toVDig q.1) .orient q.2.1 q.2.2 := by
  simp only [yComb, vwSum, toVDig]
  have hR : PolyT fun q : VDigT × ℕ × List ℕ => List.range q.2.2.length :=
    PolyT.range (Unary.of_length (by fun_prop))
  have hS : PolyT fun q : VDigT × ℕ × List ℕ => q.1.2.1.sum := by fun_prop
  have hl : PolyT fun q : VDigT × ℕ × List ℕ => (List.range q.2.2.length).filter fun e =>
      decide (q.2.2.getD e 0 ≠ 0 ∧ e / (q.1.2.1.sum + 1) ≤ q.2.1) := by
    refine filter (f := fun q e => decide (q.2.2.getD e 0 ≠ 0 ∧ e / (q.1.2.1.sum + 1) ≤ q.2.1))
      ?_ hR
    refine decide_and ?_ ?_
    · clear hR hS; fun_prop
    · exact decide_le (div (snd id') (add (hS.comp (g := fun p : (VDigT × ℕ × List ℕ) × ℕ => p.1)
        (fst id')) (const 1))) ((fst (snd id')).comp (g := fun p : (VDigT × ℕ × List ℕ) × ℕ => p.1)
        (fst id'))
  clear hR
  obtain ⟨t, ht, htm, hlt⟩ := len_bound hS
  have hS' : PolyT fun p : YSt_P => p.1.1.2.1.sum := hS.comp (g := fun p : YSt_P => p.1) (fst id')
  have h1 : PolyT fun p : YSt_P => p.1.1.2.1.sum - p.2.2 % (p.1.1.2.1.sum + 1) :=
    sub hS' (mod (snd (snd id')) (add hS' (const 1)))
  have h2 : PolyT fun p : YSt_P => p.2.1 := fst (snd id')
  have h3 : PolyT fun pp : YSt_P × ℕ =>
      some (max pp.2 (pp.1.1.1.2.1.sum - pp.1.2.2 % (pp.1.1.1.2.1.sum + 1))) :=
    some' (max' (snd id') (h1.comp (g := fun pp : YSt_P × ℕ => pp.1) (fst id')))
  have h4 : PolyT fun p : YSt_P =>
      p.2.1.elim (some (p.1.1.2.1.sum - p.2.2 % (p.1.1.2.1.sum + 1))) fun x =>
        some (max x (p.1.1.2.1.sum - p.2.2 % (p.1.1.2.1.sum + 1))) :=
    optionElim (o := fun p : YSt_P => p.2.1)
      (d := fun p : YSt_P => some (p.1.1.2.1.sum - p.2.2 % (p.1.1.2.1.sum + 1)))
      (f := fun p x => some (max x (p.1.1.2.1.sum - p.2.2 % (p.1.1.2.1.sum + 1))))
      h2 (some' h1) h3
  refine foldl_add (g := fun q acc e => optMax acc (some (q.1.2.1.sum - e % (q.1.2.1.sum + 1))))
    hl (const none) ?_ ⟨fun n => t n + 4, ht.add (PB.const 4), fun q c e _ => ?_⟩
  · refine h4.congr fun p => ?_
    cases p.2.1 <;> rfl
  · dsimp only
    refine (YSt_len_optMax_le c _).trans ?_
    have := len_nat_mono (Nat.sub_le q.1.2.1.sum (e % (q.1.2.1.sum + 1)))
    have := hlt q
    rw [len_some]
    omega

private theorem YSt_comb_polyT (mode : YMode) :
    PolyT fun q : VDigT × ℕ × List ℕ => yComb (toVDig q.1) mode q.2.1 q.2.2 := by
  have hR : PolyT fun q : VDigT × ℕ × List ℕ => List.range q.2.2.length :=
    PolyT.range (Unary.of_length (by fun_prop))
  cases mode with
  | pc => simp only [yComb]; fun_prop
  | long => simp only [yComb, toVDig, toDig]; fun_prop
  | orient => exact YSt_combO_polyT

theorem y_steps_polyT (mode : YMode) :
    PolyT (yDec mode) ∧ PolyT yPadLen ∧
      PolyT (fun q : YC × List ℕ => (yRootsG q.1).1.length * q.1.1.2.1.2.2.length) ∧
      PolyT (yCtxAt mode) ∧
      PolyT (fun p : ((YC × List ℕ) × ℕ) × List ℕ =>
        yComb (toVDig p.1.1.1.1.2) mode p.1.1.1.1.1 p.2) ∧
      PolyT (fun p : Option ℕ × ℕ × Option ℕ => yOp mode p.1 p.2.2) ∧
      PolyT (fun q : YC × List ℕ => (((q.1.1.2.1, q.1.2) : TC), q.2)) ∧
      PolyT (fun c : YC => (c, tKPar c.1.2.1)) := by
  refine ⟨YSt_yDec_polyT mode, by unfold yPadLen yWT; fun_prop, ?_, YSt_ctx_polyT mode, ?_,
    YSt_yOp_polyT mode,
    by fun_prop, prodMk id' (YSt_tKPar_polyT.comp (g := fun c : YC => c.1.2.1) (by fun_prop))⟩
  · have := YSt_rootsG_polyT
    fun_prop
  · exact (YSt_comb_polyT mode).comp
      (g := fun p : ((YC × List ℕ) × ℕ) × List ℕ => (p.1.1.1.1.2, p.1.1.1.1.1, p.2)) (by fun_prop)

end RingCSP.Cont.Y
