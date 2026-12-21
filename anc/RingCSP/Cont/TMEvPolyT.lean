module

public import RingCSP.Cont.TMDefs
public import RingCSP.Cont.IOPolyT
public import RingCSP.Unif.UPTabPolyComb
public import ToTuring.Lib.List3
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2

@[expose] public section

namespace RingCSP.Cont.TM

open Finset RingCSPSpecCont RingCSP.Cont Groundwork Groundwork.PolyT

/-! ## The parser (the rest after the arcs) -/

private theorem TMEv_len_head (r : List ℕ) :
    len (r.headD 0) + len (r.drop 1) ≤ len r + 2 := by
  cases r with
  | nil => simp [len_nil]; rfl
  | cons a t => simp [len_cons]; omega

private theorem TMEv_len_parseArc (r : List ℕ) :
    len (parseArc r).1 + len (parseArc r).2 ≤ len r + 10 := by
  unfold parseArc
  simp only [len_pair]
  have h1 := TMEv_len_head r
  have h2 := TMEv_len_head (r.drop 1)
  have h3 := TMEv_len_head (r.drop 2)
  have e2 : r.drop 2 = (r.drop 1).drop 1 := by simp
  have e3 : r.drop 3 = (r.drop 2).drop 1 := by simp
  rw [e3]
  rw [e2] at h3 ⊢
  omega

private theorem TMEv_loopArc : PolyT fun x : ℕ × List ℕ => loopIO parseArc x.1 x.2 := by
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
  have h1 := TMEv_len_parseArc c2
  have h2 := len_append c1 [(parseArc c2).1]
  simp only [len_pair, len_cons, len_nil] at *
  omega

private theorem TMEv_parseDigRest : PolyT parseDigRest := by
  have hL : PolyT fun l : List ℕ => loopIO parseArc ((l.drop 2).headD 0) (l.drop 3) :=
    TMEv_loopArc.comp (g := fun l : List ℕ => ((l.drop 2).headD 0, l.drop 3)) (by fun_prop)
  have h1 := PolyT.comp (f := Prod.fst) (by fun_prop) hL
  have h2 := PolyT.comp (f := Prod.snd) (by fun_prop) hL
  unfold parseDigRest
  simp only
  fun_prop

/-! ## Reachability as a list -/

/-- One round of reachability, kept inside `u :: heads`. -/
private def TMEv_rStep (A : List (ℕ × ℕ × ℕ)) (u : ℕ) (L : List ℕ) : List ℕ :=
  (u :: A.map fun a => a.2.1).filter fun w =>
    decide (w ∈ L) || A.any fun a => decide (a.1 ∈ L) && decide (a.2.1 = w)

private def TMEv_reachL (A : List (ℕ × ℕ × ℕ)) (k u : ℕ) : List ℕ :=
  (List.range k).foldl (fun L _ => TMEv_rStep A u L) [u]

private theorem TMEv_reachL_sub (A : List (ℕ × ℕ × ℕ)) (u : ℕ) :
    ∀ k, ∀ w ∈ TMEv_reachL A k u, w ∈ u :: A.map fun a => a.2.1 := by
  intro k
  cases k with
  | zero => simp [TMEv_reachL]
  | succ k =>
    intro w hw
    rw [TMEv_reachL, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hw
    exact List.mem_of_mem_filter hw

private theorem TMEv_mem_reachL (G : Digraph) (u : ℕ) :
    ∀ k w, w ∈ TMEv_reachL G.arcs k u ↔ w ∈ reachLe G k u := by
  intro k
  induction k with
  | zero => intro w; simp [TMEv_reachL, reachLe]
  | succ k ih =>
    intro w
    have e : TMEv_reachL G.arcs (k + 1) u = TMEv_rStep G.arcs u (TMEv_reachL G.arcs k u) := by
      rw [TMEv_reachL, TMEv_reachL, List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
    rw [e, reachLe, Function.iterate_succ_apply', ← reachLe]
    simp only [TMEv_rStep, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true, Finset.mem_union, outNbrs, List.mem_toFinset, List.mem_map,
      List.mem_filter, ih]
    constructor
    · rintro ⟨-, h | ⟨a, ha, h1, h2⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, ⟨ha, by simpa using h1⟩, h2⟩
    · rintro (h | ⟨a, ⟨ha, h1⟩, h2⟩)
      · refine ⟨?_, Or.inl h⟩
        have := TMEv_reachL_sub G.arcs u k w ((ih w).2 h)
        exact this
      · refine ⟨?_, Or.inr ⟨a, ha, by simpa using h1, h2⟩⟩
        exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨a, ha, h2⟩)

private theorem TMEv_len_filter_le (l : List ℕ) (f : ℕ → Bool) : len (l.filter f) ≤ len l := by
  rw [len_list, len_list]
  have := ((List.filter_sublist (p := f) (l := l)).map fun a : ℕ => len a + 2).sum_le_sum
    (fun _ _ => Nat.zero_le _)
  omega

private theorem TMEv_rStep_polyT {α : Type} [Enc α] {A : α → List (ℕ × ℕ × ℕ)} {u : α → ℕ}
    {L : α → List ℕ} (hA : PolyT A) (hu : PolyT u) (hL : PolyT L) :
    PolyT fun x => TMEv_rStep (A x) (u x) (L x) := by
  unfold TMEv_rStep
  fun_prop

private theorem TMEv_reachL_polyT {α : Type} [Enc α] {A : α → List (ℕ × ℕ × ℕ)} {k u : α → ℕ}
    (hA : PolyT A) (hk : Unary k) (hu : PolyT u) :
    PolyT fun x => TMEv_reachL (A x) (k x) (u x) := by
  unfold TMEv_reachL
  obtain ⟨b, hb, -, hlb⟩ := len_bound (f := fun x => u x :: (A x).map fun a => a.2.1) (by fun_prop)
  refine foldl_add (g := fun x L _ => TMEv_rStep (A x) (u x) L) (PolyT.range hk) (by fun_prop)
    (TMEv_rStep_polyT (by fun_prop) (by fun_prop) (by fun_prop)) ⟨b, hb, fun x c e _ => ?_⟩
  have := TMEv_len_filter_le (u x :: (A x).map fun a => a.2.1)
    (fun w => decide (w ∈ c) || (A x).any fun a => decide (a.1 ∈ c) && decide (a.2.1 = w))
  have h2 := hlb x
  simp only [TMEv_rStep] at *
  omega

/-! ## The numbers `z`, `δ` -/

theorem TMEv_tZ_le (n : ℕ) : tZ n ≤ n := by
  unfold tZ
  cases h : (List.range (n + 1)).find? fun z => decide (n ≤ z ^ 3) with
  | none => rfl
  | some z =>
    have := List.mem_range.1 (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]; omega

theorem TMEv_tDelta_le (n : ℕ) : tDelta n ≤ n + 1 := by
  unfold tDelta
  have : Nat.clog 2 (n - 1) ≤ n - 1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  omega

theorem TMEv_pow_tDelta_le (n : ℕ) : 2 ^ tDelta n ≤ 2 * n + 2 := by
  unfold tDelta
  rcases Nat.eq_zero_or_pos (Nat.clog 2 (n - 1)) with h | h
  · rw [h]; simp
  · have h1 : 1 < n - 1 := by
      by_contra hc
      have : n - 1 ≤ 1 := by omega
      have := Nat.clog_mono_right 2 this
      simp at this; omega
    have h2 := Nat.pow_pred_clog_lt_self 2 h1
    rw [max_eq_right h]
    rw [Nat.pred_eq_sub_one] at h2
    have : 2 ^ Nat.clog 2 (n - 1) = 2 * 2 ^ (Nat.clog 2 (n - 1) - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

theorem TMEv_tZ_unary {α : Type} [Enc α] {n : α → ℕ} (hn : Unary n) :
    Unary fun x => tZ (n x) := by
  have hp := Unary.poly hn
  refine Unary.of_le hn ?_ fun x => TMEv_tZ_le _
  unfold tZ
  have hr : PolyT fun x => List.range (n x + 1) := PolyT.range (hn.add (Unary.const 1))
  fun_prop

theorem TMEv_tDelta_unary {α : Type} [Enc α] {n : α → ℕ} (hn : Unary n) :
    Unary fun x => tDelta (n x) := by
  have hp := Unary.poly hn
  refine Unary.of_le (hn.add (Unary.const 1)) ?_ fun x => TMEv_tDelta_le _
  unfold tDelta
  have := RingCSP.Unif.polyT_clog (n := fun x => n x - 1) (Unary.of_le hn (by fun_prop) fun x => Nat.sub_le _ _)
  fun_prop

private theorem TMEv_pow_unary {α : Type} [Enc α] {n ℓ : α → ℕ} (hn : Unary n) (hℓ : PolyT ℓ) :
    Unary fun x => 2 ^ (tDelta (n x) - ℓ x - 1) := by
  have hd := TMEv_tDelta_unary hn
  have he : Unary fun x => tDelta (n x) - ℓ x - 1 :=
    Unary.of_le hd (by have := hd.poly; fun_prop) fun x => by omega
  refine Unary.of_le ((Unary.const 2).mul hn |>.add (Unary.const 2)) (two_pow he) fun x => ?_
  have := TMEv_pow_tDelta_le (n x)
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num)
    (show tDelta (n x) - ℓ x - 1 ≤ tDelta (n x) by omega)
  omega

/-! ## The domains -/

theorem TMEv_decide_imp {α : Type} [Enc α] {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (hp : PolyT fun x => decide (p x)) (hq : PolyT fun x => decide (q x)) :
    PolyT fun x => decide (p x → q x) :=
  (or' (not' hp) hq).congr fun x => by by_cases h : p x <;> simp [h]

/-- `tDom` with list reachability. -/
private def TMEv_dom (t : DigT) (ℓ p q : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range t.1).flatMap fun u => (List.range t.1).flatMap fun v =>
    ((List.range t.1).filter fun w => decide (v % tZ t.1 = p ∧ w % tZ t.1 = q ∧ u ≠ v ∧ v ≠ w ∧
        v ∈ TMEv_reachL t.2.2 (2 ^ (tDelta t.1 - ℓ - 1)) u ∧
        w ∈ TMEv_reachL t.2.2 (2 ^ (tDelta t.1 - ℓ - 1)) v ∧
        (ℓ = 0 → u = 0 ∧ (w, 0) ∈ t.2.2.map fun a => (a.1, a.2.1)))).map fun w => (u, v, w)

private theorem TMEv_dom_eq (t : DigT) (ℓ p q : ℕ) : tDom (toDig t) ℓ p q = TMEv_dom t ℓ p q := by
  unfold tDom TMEv_dom
  simp only [← TMEv_mem_reachL (toDig t)]
  rfl

theorem TMEv_dom_polyT {α : Type} [Enc α] {T : α → DigT} {ℓ p q : α → ℕ} (hT : PolyT T)
    (hn : Unary fun x => (T x).1) (hℓ : PolyT ℓ) (hp : PolyT p) (hq : PolyT q) :
    PolyT fun x => tDom (toDig (T x)) (ℓ x) (p x) (q x) := by
  refine PolyT.congr ?_ fun x => (TMEv_dom_eq (T x) (ℓ x) (p x) (q x)).symm
  have hr : PolyT fun x => List.range (T x).1 := PolyT.range hn
  have hz : PolyT fun x => tZ (T x).1 := (TMEv_tZ_unary hn).poly
  have hR : PolyT fun y : α × ℕ => TMEv_reachL (T y.1).2.2 (2 ^ (tDelta (T y.1).1 - ℓ y.1 - 1)) y.2 :=
    TMEv_reachL_polyT (by fun_prop)
      (TMEv_pow_unary (n := fun y : α × ℕ => (T y.1).1) (hn.comp (by fun_prop)) (by fun_prop))
      (by fun_prop)
  have hR1 : PolyT fun y : ((α × ℕ) × ℕ) × ℕ =>
      decide (y.1.2 ∈ TMEv_reachL (T y.1.1.1).2.2 (2 ^ (tDelta (T y.1.1.1).1 - ℓ y.1.1.1 - 1)) y.1.1.2) :=
    decide_mem (by fun_prop) (hR.comp (g := fun y : ((α × ℕ) × ℕ) × ℕ => (y.1.1.1, y.1.1.2)) (by fun_prop))
  have hR2 : PolyT fun y : ((α × ℕ) × ℕ) × ℕ =>
      decide (y.2 ∈ TMEv_reachL (T y.1.1.1).2.2 (2 ^ (tDelta (T y.1.1.1).1 - ℓ y.1.1.1 - 1)) y.1.2) :=
    decide_mem (by fun_prop) (hR.comp (g := fun y : ((α × ℕ) × ℕ) × ℕ => (y.1.1.1, y.1.2)) (by fun_prop))
  have hz3 : PolyT fun y : ((α × ℕ) × ℕ) × ℕ => tZ (T y.1.1.1).1 := hz.comp (by fun_prop)
  unfold TMEv_dom
  refine PolyT.flatMap ?_ hr
  refine PolyT.flatMap ?_ (hr.comp (g := fun y : α × ℕ => y.1) (by fun_prop))
  refine PolyT.map (by fun_prop) (PolyT.filter ?_ (hr.comp (g := fun y : (α × ℕ) × ℕ => y.1.1) (by fun_prop)))
  refine decide_and (decide_eq (by fun_prop) (by fun_prop)) (decide_and (decide_eq (by fun_prop) (by fun_prop))
    (decide_and (decide_ne (by fun_prop) (by fun_prop)) (decide_and (decide_ne (by fun_prop) (by fun_prop))
    (decide_and hR1 (decide_and hR2 (TMEv_decide_imp (decide_eq (by fun_prop) (by fun_prop))
      (decide_and (decide_eq (by fun_prop) (by fun_prop)) (decide_mem (by fun_prop) (by fun_prop)))))))))

/-! ## Numbers: binomials, `clog`, bits -/

theorem TMEv_choose_polyT {α : Type} [Enc α] {E k : α → ℕ} (hE : Unary E) (hk : PolyT k) :
    PolyT fun x => (E x).choose (k x) := by
  have hm : Unary fun x => min (k x) (E x) :=
    Unary.of_le hE (min' hk hE.poly) fun x => min_le_right _ _
  have hm' : Unary fun x => E x - min (k x) (E x) :=
    Unary.of_le hE (sub hE.poly hm.poly) fun x => Nat.sub_le _ _
  have h : PolyT fun x => if k x ≤ E x then (E x).factorial /
      ((min (k x) (E x)).factorial * (E x - min (k x) (E x)).factorial) else 0 :=
    ite' (decide_le hk hE.poly) (div (RingCSP.Unif.polyT_factorial hE)
      (mul (RingCSP.Unif.polyT_factorial hm) (RingCSP.Unif.polyT_factorial hm'))) (const 0)
  refine h.congr fun x => ?_
  split_ifs with h1
  · rw [min_eq_left h1, Nat.choose_eq_factorial_div_factorial h1]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]

theorem TMEv_clog_polyT {α : Type} [Enc α] {m : α → ℕ} (hm : PolyT m) :
    PolyT fun x => Nat.clog 2 (m x) := by
  have h : PolyT fun x => Nat.size (m x - 1) := by fun_prop
  refine h.congr fun x => ?_
  have key : ∀ y, Nat.clog 2 (m x) ≤ y ↔ Nat.size (m x - 1) ≤ y := fun y => by
    rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.size_le]
    have := Nat.one_le_two_pow (n := y)
    omega
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

private theorem TMEv_blkBits_le (E k : ℕ) : blkBits E k ≤ E :=
  Nat.clog_le_of_le_pow (Nat.choose_le_two_pow E k)

private theorem TMEv_ofBitsL_eq (l : List ℕ) : ofBitsL l = bval (l.map fun v => decide (v ≠ 0)) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [ofBitsL, List.map_cons, bval_cons, ih]
    by_cases h : v = 0
    · simp [h]
    · simp [h]; omega

theorem TMEv_ofBitsL_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => ofBitsL (l x) :=
  (bval' (by fun_prop)).congr fun x => (TMEv_ofBitsL_eq _).symm

/-! ## Blocks -/

section Blocks

variable {α : Type} [Enc α] {T : α → DigT} {R : α → List ℕ}

theorem TMEv_bList_polyT {δ z : α → ℕ} (hδ : Unary δ) (hz : Unary z) :
    PolyT fun x => bList (δ x) (z x) := by
  have h1 : PolyT fun x => List.range (δ x) := PolyT.range hδ
  have h2 : PolyT fun y : α × ℕ => List.range (z y.1) := PolyT.range (hz.comp (by fun_prop))
  have h3 : PolyT fun y : (α × ℕ) × ℕ => List.range (z y.1.1) := PolyT.range (hz.comp (by fun_prop))
  unfold bList
  fun_prop

theorem TMEv_lenDom_unary (hT : PolyT T) (hn : Unary fun x => (T x).1) {b : α → ℕ × ℕ × ℕ}
    (hb : PolyT b) : Unary fun x => (tDom (toDig (T x)) (b x).1 (b x).2.1 (b x).2.2).length :=
  Unary.of_length (TMEv_dom_polyT hT hn (by fun_prop) (by fun_prop) (by fun_prop))

theorem TMEv_rAt_polyT {z ℓ p q : α → ℕ} (hz : PolyT z) (hR : PolyT R) (hℓ : PolyT ℓ)
    (hp : PolyT p) (hq : PolyT q) : PolyT fun x => rAt (z x) (R x) (ℓ x) (p x) (q x) := by
  unfold rAt bIdx
  fun_prop

theorem TMEv_bBits_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    {b : α → ℕ × ℕ × ℕ} (hb : PolyT b) : PolyT fun x => bBits (toDig (T x)) (R x) (b x) := by
  unfold bBits blkBits
  exact TMEv_clog_polyT (TMEv_choose_polyT (TMEv_lenDom_unary hT hn hb)
    (TMEv_rAt_polyT (TMEv_tZ_unary hn).poly hR (by fun_prop) (by fun_prop) (by fun_prop)))

theorem TMEv_bBits_unary (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    {b : α → ℕ × ℕ × ℕ} (hb : PolyT b) : Unary fun x => bBits (toDig (T x)) (R x) (b x) :=
  Unary.of_le (TMEv_lenDom_unary hT hn hb) (TMEv_bBits_polyT hT hn hR hb) fun _ =>
    TMEv_blkBits_le _ _

theorem TMEv_bListT_polyT (hn : Unary fun x => (T x).1) :
    PolyT fun x => bList (tDelta (T x).1) (tZ (T x).1) :=
  TMEv_bList_polyT (TMEv_tDelta_unary hn) (TMEv_tZ_unary hn)

private theorem TMEv_bOff_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    {b : α → ℕ × ℕ × ℕ} (hb : PolyT b) : PolyT fun x => bOff (toDig (T x)) (R x) (b x) := by
  have hz := (TMEv_tZ_unary hn).poly
  have hB := TMEv_bBits_polyT (T := fun y : α × (ℕ × ℕ × ℕ) => T y.1) (R := fun y => R y.1)
    (b := fun y => y.2) (by fun_prop) (hn.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  have hL := TMEv_bListT_polyT hn
  unfold bOff bIdx
  exact sum (PolyT.map hB (by fun_prop))

theorem TMEv_tScope_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    {h : α → ℕ} (hh : PolyT h) : PolyT fun x => tScope (toDig (T x)) (R x) (h x) := by
  have hL := TMEv_bListT_polyT hn
  have hB := TMEv_bBits_unary (T := fun y : α × (ℕ × ℕ × ℕ) => T y.1) (R := fun y => R y.1)
    (b := fun y => y.2) (by fun_prop) (hn.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  have hO := TMEv_bOff_polyT (T := fun y : (α × (ℕ × ℕ × ℕ)) × ℕ => T y.1.1)
    (R := fun y => R y.1.1) (b := fun y => y.1.2) (by fun_prop) (hn.comp (by fun_prop))
    (by fun_prop) (by fun_prop)
  unfold tScope scBlocks
  refine PolyT.flatMap (PolyT.map (by fun_prop) (PolyT.range hB)) ?_
  exact PolyT.filter (by fun_prop) hL

end Blocks

/-! ## Unranking -/

/-- The largest `a < min E' B` with `C(min a B, k) ≤ c` (0 if none). -/
private def TMEv_uIn (B k c E' : ℕ) : ℕ :=
  (List.range (min E' B)).foldl (fun acc a => if (min a B).choose k ≤ c then a else acc) 0

private def TMEv_uStep (B : ℕ) (s : ℕ × ℕ × List ℕ) (i : ℕ) : ℕ × ℕ × List ℕ :=
  (TMEv_uIn B (i + 1) s.2.1 s.1, s.2.1 - (min (TMEv_uIn B (i + 1) s.2.1 s.1) B).choose (i + 1),
    s.2.2 ++ [TMEv_uIn B (i + 1) s.2.1 s.1])

private theorem TMEv_foldl_sel (P : ℕ → Prop) [DecidablePred P] :
    ∀ (l : List ℕ) (init : ℕ), l.foldl (fun acc a => if P a then a else acc) init = init ∨
      l.foldl (fun acc a => if P a then a else acc) init ∈ l
  | [], _ => Or.inl rfl
  | a :: l, init => by
    rw [List.foldl_cons]
    rcases TMEv_foldl_sel P l (if P a then a else init) with h | h
    · rw [h]; split_ifs
      · exact Or.inr List.mem_cons_self
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem TMEv_uIn_le (B k c E' : ℕ) : TMEv_uIn B k c E' ≤ B := by
  unfold TMEv_uIn
  rcases TMEv_foldl_sel (fun a => (min a B).choose k ≤ c) (List.range (min E' B)) 0 with h | h
  · rw [h]; omega
  · have := List.mem_range.1 h; omega

private theorem TMEv_uIn_eq (B k c E : ℕ) (hE : E ≤ B) : TMEv_uIn B k c E =
    (List.range E).foldl (fun acc a => if Nat.choose a k ≤ c then a else acc) 0 := by
  unfold TMEv_uIn
  rw [min_eq_left hE]
  refine List.foldl_ext _ _ _ fun acc a ha => ?_
  have := List.mem_range.1 ha
  rw [min_eq_left (by omega)]

private theorem TMEv_uFold (B : ℕ) : ∀ r E c acc, E ≤ B →
    ((List.range r).reverse.foldl (TMEv_uStep B) (E, c, acc)).2.2 = acc ++ unrankSub E r c
  | 0, E, c, acc, _ => by simp [unrankSub]
  | r + 1, E, c, acc, hE => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    have hle := TMEv_uIn_le B (r + 1) c E
    have e : TMEv_uStep B (E, c, acc) r = (TMEv_uIn B (r + 1) c E,
        c - (TMEv_uIn B (r + 1) c E).choose (r + 1), acc ++ [TMEv_uIn B (r + 1) c E]) := by
      simp only [TMEv_uStep]; rw [min_eq_left hle]
    rw [e, TMEv_uFold B r _ _ _ hle, unrankSub, TMEv_uIn_eq B (r + 1) c E hE]
    simp

theorem TMEv_unrank_polyT {α : Type} [Enc α] {B E r c : α → ℕ} (hB : Unary B)
    (hE : PolyT E) (hr : Unary r) (hc : PolyT c) (hEB : ∀ x, E x ≤ B x) :
    PolyT fun x => unrankSub (E x) (r x) (c x) := by
  obtain ⟨b, hb, hbm, hlb⟩ := len_bound hB.poly
  -- the inner search
  have hin : PolyT fun y : α × (ℕ × ℕ × List ℕ) × ℕ =>
      TMEv_uIn (B y.1) (y.2.2 + 1) y.2.1.2.1 y.2.1.1 := by
    unfold TMEv_uIn
    have hB1 : Unary fun y : α × (ℕ × ℕ × List ℕ) × ℕ => B y.1 :=
      hB.comp (h := fun y : α × (ℕ × ℕ × List ℕ) × ℕ => y.1) (by fun_prop)
    have hB3 : Unary fun z : (α × (ℕ × ℕ × List ℕ) × ℕ) × ℕ × ℕ => B z.1.1 :=
      hB.comp (h := fun z : (α × (ℕ × ℕ × List ℕ) × ℕ) × ℕ × ℕ => z.1.1) (by fun_prop)
    have hm : Unary fun y : α × (ℕ × ℕ × List ℕ) × ℕ => min y.2.1.1 (B y.1) :=
      Unary.of_le hB1 (min' (by fun_prop) hB1.poly) fun _ => min_le_right _ _
    have hm3 : Unary fun z : (α × (ℕ × ℕ × List ℕ) × ℕ) × ℕ × ℕ => min z.2.2 (B z.1.1) :=
      Unary.of_le hB3 (min' (by fun_prop) hB3.poly) fun _ => min_le_right _ _
    have hch : PolyT fun z : (α × (ℕ × ℕ × List ℕ) × ℕ) × ℕ × ℕ =>
        (min z.2.2 (B z.1.1)).choose (z.1.2.2 + 1) :=
      TMEv_choose_polyT hm3 (by fun_prop)
    refine foldl_add (l := fun y : α × (ℕ × ℕ × List ℕ) × ℕ => List.range (min y.2.1.1 (B y.1)))
      (a := fun _ => 0)
      (g := fun y acc a => if (min a (B y.1)).choose (y.2.2 + 1) ≤ y.2.1.2.1 then a
      else acc) (PolyT.range hm) (by fun_prop) (ite' (decide_le hch (by fun_prop)) (by fun_prop)
        (by fun_prop)) ⟨b, hb, fun y acc a ha => ?_⟩
    have h1 := List.mem_range.1 ha
    have h2 : len a ≤ len (B y.1) := len_nat_mono (by omega)
    have h3 : len (B y.1) ≤ b (len y) := (hlb y.1).trans (hbm (by
      have := len_pair y.1 y.2; rw [Prod.mk.eta] at this; omega))
    split_ifs <;> omega
  have hstep : PolyT fun y : α × (ℕ × ℕ × List ℕ) × ℕ => TMEv_uStep (B y.1) y.2.1 y.2.2 := by
    unfold TMEv_uStep
    have hch : PolyT fun y : α × (ℕ × ℕ × List ℕ) × ℕ =>
        (min (TMEv_uIn (B y.1) (y.2.2 + 1) y.2.1.2.1 y.2.1.1) (B y.1)).choose (y.2.2 + 1) :=
      TMEv_choose_polyT (Unary.of_le (hB.comp (h := fun y : α × (ℕ × ℕ × List ℕ) × ℕ => y.1)
        (by fun_prop)) (min' hin (hB.poly.comp (g := fun y : α × (ℕ × ℕ × List ℕ) × ℕ => y.1)
          (by fun_prop))) fun _ => min_le_right _ _) (by fun_prop)
    exact prodMk hin (prodMk (sub (by fun_prop) hch) (append (by fun_prop) (cons' hin (const []))))
  have hf : PolyT fun x => ((List.range (r x)).reverse.foldl (TMEv_uStep (B x)) (E x, c x, [])) :=
    foldl_add (g := fun x s i => TMEv_uStep (B x) s i) (PolyT.reverse (PolyT.range hr))
      (by fun_prop) hstep ⟨fun n => 2 * b n + 8, (PB.const 2 |>.mul hb).add (PB.const 8),
        fun x s i _ => ?_⟩
  · refine (PolyT.snd (PolyT.snd hf)).congr fun x => ?_
    rw [TMEv_uFold (B x) (r x) (E x) (c x) [] (hEB x)]
    rfl
  · obtain ⟨E', c', acc⟩ := s
    have h1 := TMEv_uIn_le (B x) (i + 1) c' E'
    have h2 : len (TMEv_uIn (B x) (i + 1) c' E') ≤ b (len x) :=
      (len_nat_mono h1).trans (hlb x)
    have h3 : len (c' - (min (TMEv_uIn (B x) (i + 1) c' E') (B x)).choose (i + 1)) ≤ len c' :=
      len_nat_mono (Nat.sub_le _ _)
    have h4 := len_append acc [TMEv_uIn (B x) (i + 1) c' E']
    simp only [TMEv_uStep, len_pair, len_cons, len_nil] at *
    have : len E' ≥ 0 := Nat.zero_le _
    omega

/-! ## Block values and sets -/

section Sets

variable {α : Type} [Enc α] {T : α → DigT} {R : α → List ℕ} {Φ : α → ℕ → ℕ}

private theorem TMEv_bVal_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    (hΦ : PolyT fun p : α × ℕ => Φ p.1 p.2) {b : α → ℕ × ℕ × ℕ} (hb : PolyT b) :
    PolyT fun x => bVal (toDig (T x)) (R x) (Φ x) (b x) := by
  have hO := TMEv_bOff_polyT hT hn hR hb
  have hf : PolyT fun p : α × ℕ => Φ p.1 (bOff (toDig (T p.1)) (R p.1) (b p.1) + p.2) :=
    hΦ.comp (g := fun p : α × ℕ => (p.1, bOff (toDig (T p.1)) (R p.1) (b p.1) + p.2))
      (prodMk (by fun_prop) (add (hO.comp (g := fun p : α × ℕ => p.1) (by fun_prop)) (by fun_prop)))
  unfold bVal
  exact TMEv_ofBitsL_polyT (PolyT.map hf (PolyT.range (TMEv_bBits_unary hT hn hR hb)))

private theorem TMEv_bCodes_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    {b : α → ℕ × ℕ × ℕ} (hb : PolyT b) : PolyT fun x => bCodes (toDig (T x)) (R x) (b x) := by
  unfold bCodes
  exact TMEv_choose_polyT (TMEv_lenDom_unary hT hn hb)
    (TMEv_rAt_polyT (TMEv_tZ_unary hn).poly hR (by fun_prop) (by fun_prop) (by fun_prop))

private theorem TMEv_bSet_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    (hΦ : PolyT fun p : α × ℕ => Φ p.1 p.2) {b : α → ℕ × ℕ × ℕ} (hb : PolyT b) :
    PolyT fun x => bSet (toDig (T x)) (R x) (Φ x) (b x) := by
  have hD : PolyT fun x => tDom (toDig (T x)) (b x).1 (b x).2.1 (b x).2.2 :=
    TMEv_dom_polyT hT hn (by fun_prop) (by fun_prop) (by fun_prop)
  have hE := TMEv_lenDom_unary hT hn hb
  have hk := TMEv_rAt_polyT (z := fun x => tZ (T x).1) (R := R) (ℓ := fun x => (b x).1)
    (p := fun x => (b x).2.1) (q := fun x => (b x).2.2) (TMEv_tZ_unary hn).poly hR (by fun_prop)
    (by fun_prop) (by fun_prop)
  have hV := TMEv_bVal_polyT hT hn hR hΦ hb
  have hC := TMEv_bCodes_polyT hT hn hR hb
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

/-! ## The constraint values -/

theorem TMEv_dforall {α β : Type} [Enc α] [Enc β] {l : α → List β} {P : α → β → Prop}
    [∀ x, DecidablePred (P x)] (hl : PolyT l) (hP : PolyT fun p : α × β => decide (P p.1 p.2)) :
    PolyT fun x => decide (∀ e ∈ l x, P x e) :=
  (PolyT.all (f := fun x e => decide (P x e)) hP hl).congr fun _ => List.decide_forall_mem.symm

theorem TMEv_dexists {α β : Type} [Enc α] [Enc β] {l : α → List β} {P : α → β → Prop}
    [∀ x, DecidablePred (P x)] (hl : PolyT l) (hP : PolyT fun p : α × β => decide (P p.1 p.2)) :
    PolyT fun x => decide (∃ e ∈ l x, P x e) :=
  (PolyT.any (f := fun x e => decide (P x e)) hP hl).congr fun _ => List.decide_exists_mem.symm

section Cval

private theorem TMEv_toDig_n (t : DigT) : (toDig t).n = t.1 := rfl

variable {α : Type} [Enc α] {T : α → DigT} {R : α → List ℕ} {Φ : α → ℕ → ℕ}

private theorem TMEv_arcWt_polyT (hT : PolyT T) {u v : α → ℕ} (hu : PolyT u) (hv : PolyT v) :
    PolyT fun x => (toDig (T x)).arcWt (u x) (v x) := by
  unfold Digraph.arcWt toDig
  fun_prop

private theorem TMEv_sel_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    (hΦ : PolyT fun p : α × ℕ => Φ p.1 p.2) {ℓ p q : α → ℕ} (hℓ : PolyT ℓ) (hp : PolyT p)
    (hq : PolyT q) : PolyT fun x => (bSet (toDig (T x)) (R x) (Φ x) (ℓ x, p x, q x)).getD [] :=
  optionGetD (TMEv_bSet_polyT hT hn hR hΦ (by fun_prop)) (const [])

private theorem TMEv_ylast_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    (hΦ : PolyT fun p : α × ℕ => Φ p.1 p.2) {ℓ h : α → ℕ} (hℓ : PolyT ℓ) (hh : PolyT h) :
    PolyT fun x => (List.range (tZ (T x).1)).flatMap fun p =>
      (bSet (toDig (T x)) (R x) (Φ x) (ℓ x, p, h x)).getD [] :=
  PolyT.flatMap (TMEv_sel_polyT (T := fun y : α × ℕ => T y.1) (R := fun y => R y.1)
    (Φ := fun y => Φ y.1) (by fun_prop) (hn.comp (by fun_prop)) (by fun_prop)
    (hΦ.comp (g := fun y : (α × ℕ) × ℕ => (y.1.1, y.2)) (by fun_prop)) (by fun_prop) (by fun_prop)
    (by fun_prop)) (PolyT.range (TMEv_tZ_unary hn))

private theorem TMEv_ymid_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    (hΦ : PolyT fun p : α × ℕ => Φ p.1 p.2) {ℓ h : α → ℕ} (hℓ : PolyT ℓ) (hh : PolyT h) :
    PolyT fun x => (List.range (tZ (T x).1)).flatMap fun q =>
      (bSet (toDig (T x)) (R x) (Φ x) (ℓ x, h x, q)).getD [] :=
  PolyT.flatMap (TMEv_sel_polyT (T := fun y : α × ℕ => T y.1) (R := fun y => R y.1)
    (Φ := fun y => Φ y.1) (by fun_prop) (hn.comp (by fun_prop)) (by fun_prop)
    (hΦ.comp (g := fun y : (α × ℕ) × ℕ => (y.1.1, y.2)) (by fun_prop)) (by fun_prop) (by fun_prop)
    (by fun_prop)) (PolyT.range (TMEv_tZ_unary hn))

private theorem TMEv_cval_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    (hΦ : PolyT fun p : α × ℕ => Φ p.1 p.2) {h : α → ℕ} (hh : PolyT h) :
    PolyT fun x => cval (toDig (T x)) (R x) (Φ x) (h x) := by
  unfold cval
  simp only [TMEv_toDig_n]
  have hd : PolyT fun x => tDelta (T x).1 := (TMEv_tDelta_unary hn).poly
  have hz : PolyT fun x => tZ (T x).1 := (TMEv_tZ_unary hn).poly
  -- contexts: `ℓ`, then a triple `t`, then a triple `s`
  have hT1 : PolyT fun y : α × ℕ => T y.1 := by fun_prop
  have hn1 : Unary fun y : α × ℕ => (T y.1).1 := hn.comp (h := fun y : α × ℕ => y.1) (by fun_prop)
  have hΦ1 : PolyT fun p : (α × ℕ) × ℕ => Φ p.1.1 p.2 :=
    hΦ.comp (g := fun y : (α × ℕ) × ℕ => (y.1.1, y.2)) (by fun_prop)
  have hT2 : PolyT fun y : (α × ℕ) × (ℕ × ℕ × ℕ) => T y.1.1 := by fun_prop
  have hn2 : Unary fun y : (α × ℕ) × (ℕ × ℕ × ℕ) => (T y.1.1).1 :=
    hn.comp (h := fun y : (α × ℕ) × (ℕ × ℕ × ℕ) => y.1.1) (by fun_prop)
  have hΦ2 : PolyT fun p : ((α × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => Φ p.1.1.1 p.2 :=
    hΦ.comp (g := fun y : ((α × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => (y.1.1.1, y.2)) (by fun_prop)
  have hTb : PolyT fun y : α × (ℕ × ℕ × ℕ) => T y.1 := by fun_prop
  have hnb : Unary fun y : α × (ℕ × ℕ × ℕ) => (T y.1).1 :=
    hn.comp (h := fun y : α × (ℕ × ℕ × ℕ) => y.1) (by fun_prop)
  have hΦb : PolyT fun p : (α × (ℕ × ℕ × ℕ)) × ℕ => Φ p.1.1 p.2 :=
    hΦ.comp (g := fun y : (α × (ℕ × ℕ × ℕ)) × ℕ => (y.1.1, y.2)) (by fun_prop)
  refine ite' ?_ ?_ (const none)
  · refine decide_and ?_ (decide_and ?_ ?_)
    · refine decide_eq_true (PolyT.all ?_ ?_)
      · exact optionIsSome (TMEv_bSet_polyT (T := fun y : α × (ℕ × ℕ × ℕ) => T y.1)
          (R := fun y => R y.1) (Φ := fun y => Φ y.1) hTb hnb (by fun_prop) hΦb (by fun_prop))
      · unfold scBlocks
        exact PolyT.filter (by fun_prop) (TMEv_bListT_polyT hn)
    · refine TMEv_dforall (PolyT.range (TMEv_tDelta_unary hn)) ?_
      refine TMEv_decide_imp (decide_le (const 1) (by fun_prop)) ?_
      refine TMEv_dforall (TMEv_ylast_polyT (T := fun y : α × ℕ => T y.1) (R := fun y => R y.1)
        (Φ := fun y => Φ y.1) (ℓ := fun y => y.2) (h := fun y => h y.1) hT1 hn1 (by fun_prop) hΦ1
        (by fun_prop) (by fun_prop)) ?_
      refine decide_or ?_ ?_
      · exact TMEv_dexists (TMEv_ymid_polyT (T := fun y : (α × ℕ) × (ℕ × ℕ × ℕ) => T y.1.1)
          (R := fun y => R y.1.1) (Φ := fun y => Φ y.1.1) (ℓ := fun y => y.1.2 - 1)
          (h := fun y => h y.1.1) hT2 hn2 (by fun_prop) hΦ2 (by fun_prop) (by fun_prop))
          (decide_and (decide_eq (by fun_prop) (by fun_prop)) (decide_eq (by fun_prop) (by fun_prop)))
      · exact TMEv_dexists (TMEv_ylast_polyT (T := fun y : (α × ℕ) × (ℕ × ℕ × ℕ) => T y.1.1)
          (R := fun y => R y.1.1) (Φ := fun y => Φ y.1.1) (ℓ := fun y => y.1.2 - 1)
          (h := fun y => h y.1.1) hT2 hn2 (by fun_prop) hΦ2 (by fun_prop) (by fun_prop))
          (decide_and (decide_eq (by fun_prop) (by fun_prop)) (decide_eq (by fun_prop) (by fun_prop)))
    · refine TMEv_dforall (PolyT.range hn) ?_
      refine TMEv_decide_imp (decide_eq (mod (by fun_prop) (hz.comp (g := fun y : α × ℕ => y.1)
        (by fun_prop))) (by fun_prop)) ?_
      refine decide_eq (add ?_ ?_) (ite' (decide_eq (by fun_prop) (by fun_prop)) (const 0) (const 1))
      · exact countP (decide_eq (by fun_prop) (by fun_prop))
          (TMEv_ymid_polyT (T := fun y : α × ℕ => T y.1) (R := fun y => R y.1)
            (Φ := fun y => Φ y.1) (ℓ := fun y => tDelta (T y.1).1 - 1) (h := fun y => h y.1)
            hT1 hn1 (by fun_prop) hΦ1 (sub (hd.comp (g := fun y : α × ℕ => y.1) (by fun_prop))
              (const 1)) (by fun_prop))
      · exact countP (decide_eq (by fun_prop) (by fun_prop))
          (TMEv_ylast_polyT (T := fun y : α × ℕ => T y.1) (R := fun y => R y.1)
            (Φ := fun y => Φ y.1) (ℓ := fun y => tDelta (T y.1).1 - 1) (h := fun y => h y.1)
            hT1 hn1 (by fun_prop) hΦ1 (sub (hd.comp (g := fun y : α × ℕ => y.1) (by fun_prop))
              (const 1)) (by fun_prop))
  · refine some' (add (sum (PolyT.map ?_ ?_)) (sum (PolyT.map ?_ ?_)))
    · exact add (TMEv_arcWt_polyT hTb (by fun_prop) (by fun_prop))
        (TMEv_arcWt_polyT hTb (by fun_prop) (by fun_prop))
    · exact TMEv_ylast_polyT (ℓ := fun x => tDelta (T x).1 - 1) hT hn hR hΦ (sub hd (const 1)) hh
    · exact TMEv_arcWt_polyT hTb (by fun_prop) (by fun_prop)
    · exact TMEv_ylast_polyT (ℓ := fun _ => 0) hT hn hR hΦ (const 0) hh

end Cval

theorem TMEv_tNv_unary {α : Type} [Enc α] {T : α → DigT} {R : α → List ℕ} (hT : PolyT T)
    (hn : Unary fun x => (T x).1) (hR : PolyT R) : Unary fun x => tNv (toDig (T x)) (R x) := by
  have hB := TMEv_bBits_unary (T := fun y : α × (ℕ × ℕ × ℕ) => T y.1) (R := fun y => R y.1)
    (b := fun y => y.2) (by fun_prop) (hn.comp (h := fun y : α × (ℕ × ℕ × ℕ) => y.1) (by fun_prop))
    (by fun_prop) (by fun_prop)
  have h : PolyT fun x => (bList (tDelta (T x).1) (tZ (T x).1)).flatMap fun b =>
      List.replicate (bBits (toDig (T x)) (R x) b) () :=
    PolyT.flatMap hB (TMEv_bListT_polyT hn)
  refine h.congr fun x => ?_
  unfold tNv
  rw [List.eq_replicate_iff]
  refine ⟨?_, fun u _ => rfl⟩
  rw [List.length_flatMap]
  simp
  rfl

/-! ## The evaluator -/

private theorem TMEv_tEv_polyT {α : Type} [Enc α] {T : α → DigT} {R : α → List ℕ} {h : α → ℕ}
    {V : α → List ℕ} (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R) (hh : PolyT h)
    (hV : PolyT V) : PolyT fun x => tEv (toDig (T x)) (R x) (h x) (V x) := by
  have hS := TMEv_tScope_polyT (T := fun y : α × ℕ => T y.1) (R := fun y => R y.1)
    (h := fun y => h y.1) (by fun_prop) (hn.comp (h := fun y : α × ℕ => y.1) (by fun_prop))
    (by fun_prop) (by fun_prop)
  have hΦ : PolyT fun p : α × ℕ => (V p.1).getD ((tScope (toDig (T p.1)) (R p.1) (h p.1)).idxOf p.2) 0 :=
    PolyT.getD (by fun_prop) (idxOf (by fun_prop) hS) (const 0)
  unfold tEv
  exact TMEv_cval_polyT (Φ := fun x y => (V x).getD ((tScope (toDig (T x)) (R x) (h x)).idxOf y) 0)
    hT hn hR hΦ hh

theorem tEvG_polyT : PolyT fun q : List ℕ × ℕ × List ℕ => tEvG q.1 q.2.1 q.2.2 := by
  have hP : PolyT fun q : List ℕ × ℕ × List ℕ => parseDigRest q.1 :=
    TMEv_parseDigRest.comp (g := fun q : List ℕ × ℕ × List ℕ => q.1) (by fun_prop)
  have hT : PolyT fun q : List ℕ × ℕ × List ℕ => ((min (parseDigRest q.1).1.1
      (parseDigRest q.1).1.2.2.length, (parseDigRest q.1).1.2.1, (parseDigRest q.1).1.2.2) : DigT) := by
    fun_prop
  have hn : Unary fun q : List ℕ × ℕ × List ℕ =>
      min (parseDigRest q.1).1.1 (parseDigRest q.1).1.2.2.length :=
    unary_min_length (by fun_prop) (by fun_prop)
  have h := ite' (f := fun q : List ℕ × ℕ × List ℕ => tEv (toDig (min (parseDigRest q.1).1.1
      (parseDigRest q.1).1.2.2.length, (parseDigRest q.1).1.2.1, (parseDigRest q.1).1.2.2))
      (parseDigRest q.1).2 q.2.1 q.2.2) (g := fun _ => none)
    (c := fun q => (parseDigRest q.1).1.1 ≤ (parseDigRest q.1).1.2.2.length)
    (decide_le (by fun_prop) (by fun_prop))
    (TMEv_tEv_polyT hT hn (by fun_prop) (by fun_prop) (by fun_prop)) (const none)
  refine h.congr fun q => ?_
  unfold tEvG tEvE
  split_ifs with h1 h2 h2
  · rw [min_eq_left h1]
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

end RingCSP.Cont.TM
