module

public import RingCSP.Cont.SCMDefs
public import RingCSP.Cont.IOPolyT
public import ToTuring.Lib.List3
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Unif Groundwork Groundwork.PolyT

/-! ## Generic helpers -/

private theorem SCEv_oi_polyT :
    PolyT fun p : List ℕ × ℕ => p.1.orderedInsert (· ≤ ·) p.2 := by
  refine (show PolyT fun p : List ℕ × ℕ => p.1.takeWhile (fun b => decide (b < p.2)) ++
      p.2 :: p.1.dropWhile (fun b => decide (b < p.2)) by fun_prop).congr ?_
  intro p; rw [List.orderedInsert_eq_take_drop]; simp

private theorem SCEv_len_oi (c : List ℕ) (a : ℕ) :
    len (c.orderedInsert (· ≤ ·) a) = len (a :: c) := by
  rw [len_list, len_list, ((List.perm_orderedInsert (· ≤ ·) a c).map _).sum_eq]

private theorem SCEv_isort_eq (l : List ℕ) :
    l.insertionSort (· ≤ ·) = l.reverse.foldl (fun c a => c.orderedInsert (· ≤ ·) a) [] := by
  rw [List.foldl_reverse]
  induction l with
  | nil => exact List.insertionSort_nil _
  | cons a l ih => simp [ih]

private theorem SCEv_isort_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).insertionSort (· ≤ ·) := by
  obtain ⟨s, hs, _, hls⟩ := PolyT.len_bound hl
  have h : PolyT fun x => (l x).reverse.foldl (fun c a => c.orderedInsert (· ≤ ·) a) [] := by
    refine PolyT.foldl_add (g := fun _ (c : List ℕ) (a : ℕ) => c.orderedInsert (· ≤ ·) a)
      (by fun_prop) (by fun_prop) ?_ ⟨fun n => s n + 2, hs.add (PB.const 2), ?_⟩
    · exact PolyT.comp (g := fun p : α × List ℕ × ℕ => (p.2.1, p.2.2)) SCEv_oi_polyT (by fun_prop)
    intro x c e he
    rw [List.mem_reverse] at he
    have := (len_le_of_mem he).trans (hls x)
    rw [SCEv_len_oi, len_cons]
    dsimp only
    omega
  exact h.congr fun x => (SCEv_isort_eq _).symm

/-- Sorted, without repetitions. -/
private def SCEv_srt (l : List ℕ) : List ℕ := l.dedup.insertionSort (· ≤ ·)

private theorem SCEv_srt_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => SCEv_srt (l x) := by
  unfold SCEv_srt
  exact SCEv_isort_polyT (by fun_prop)

private theorem SCEv_srt_pw (l : List ℕ) : (SCEv_srt l).Pairwise (· < ·) := by
  have h1 := List.pairwise_insertionSort (· ≤ ·) l.dedup
  have h2 : (SCEv_srt l).Nodup :=
    (List.perm_insertionSort _ _).nodup_iff.2 (List.nodup_dedup _)
  exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2

private theorem SCEv_mem_srt {l : List ℕ} {a : ℕ} : a ∈ SCEv_srt l ↔ a ∈ l := by
  unfold SCEv_srt
  rw [(List.perm_insertionSort _ _).mem_iff, List.mem_dedup]

private theorem SCEv_sort_eq_srt (s : Finset ℕ) (l : List ℕ) (h : ∀ a, a ∈ s ↔ a ∈ l) :
    s.sort (· ≤ ·) = SCEv_srt l := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ (SCEv_srt_pw l) fun a => ?_
  · exact ((Finset.pairwise_sort s (· ≤ ·)).and (Finset.sort_nodup s _)).imp
      fun h => lt_of_le_of_ne h.1 h.2
  · rw [Finset.mem_sort, SCEv_mem_srt, h]

private theorem SCEv_sort_toFinset (l : List ℕ) : l.toFinset.sort (· ≤ ·) = SCEv_srt l :=
  SCEv_sort_eq_srt _ _ fun _ => List.mem_toFinset

private theorem SCEv_setWt_toFinset (w : ℕ → ℕ) (l : List ℕ) :
    setWt w l.toFinset = (l.dedup.map w).sum := by
  unfold setWt
  rw [← List.toFinset_dedup, List.sum_toFinset _ (List.nodup_dedup l)]

private theorem SCEv_prod_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).prod := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  have h : PolyT fun x => (l x).foldr (fun e c => e * c) 1 :=
    foldr_add (g := fun _ e c => e * c) hl (by fun_prop) (by fun_prop)
      ⟨b, hb, fun x c e he => (len_mul_le e c).trans (by have := hfb x e he; omega)⟩
  exact h.congr fun x => by rw [List.prod_eq_foldr]

private theorem SCEv_desc_eq (E : ℕ) : ∀ m : ℕ,
    ((List.range m).map (E - ·)).prod = E.descFactorial m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, SCEv_desc_eq E m,
      Nat.descFactorial_succ]
    simp [mul_comm]

private theorem SCEv_fact_eq : ∀ m : ℕ, ((List.range m).map (· + 1)).prod = m.factorial
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, SCEv_fact_eq m, Nat.factorial_succ]
    simp [mul_comm]

private theorem SCEv_choose_min (E j : ℕ) : Nat.choose E j = Nat.choose E (min j (E + 1)) := by
  rcases le_or_gt j (E + 1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h.le, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]

/-- `C(E, j)` for unary `E`. -/
private theorem SCEv_choose_polyT {α : Type} [Enc α] {E j : α → ℕ} (hE : Unary E) (hj : PolyT j) :
    PolyT fun x => Nat.choose (E x) (j x) := by
  have hm : Unary fun x => min (j x) (E x + 1) := by
    have h := unary_min_length (q := j) (l := fun x => () :: List.replicate (E x) ()) hj
      (cons' (const ()) hE)
    exact h.congr fun x => by simp
  have hEp : PolyT E := Unary.poly hE
  have hd : PolyT fun x => ((List.range (min (j x) (E x + 1))).map (E x - ·)).prod :=
    SCEv_prod_polyT (map (f := fun x (i : ℕ) => E x - i) (by fun_prop) (range hm))
  have hf : PolyT fun x => ((List.range (min (j x) (E x + 1))).map (· + 1)).prod :=
    SCEv_prod_polyT (map (f := fun _ (i : ℕ) => i + 1) (by fun_prop) (range hm))
  refine (div hd hf).congr fun x => ?_
  rw [SCEv_desc_eq, SCEv_fact_eq, ← Nat.choose_eq_descFactorial_div_factorial,
    ← SCEv_choose_min]

private theorem SCEv_clog_polyT {α : Type} [Enc α] {n : α → ℕ} (hn : PolyT n) :
    PolyT fun x => Nat.clog 2 (n x) := by
  have h : PolyT fun x => Nat.size (n x - 1) := by fun_prop
  refine h.congr fun x => ?_
  have key : ∀ y, Nat.clog 2 (n x) ≤ y ↔ Nat.size (n x - 1) ≤ y := fun y => by
    rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.size_le]
    have := Nat.one_le_two_pow (n := y)
    omega
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

private theorem SCEv_count_sqrt (k n : ℕ) :
    ((List.range n).filter fun i => decide (i * i ≤ k)).length = min n (Nat.sqrt k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n * n ≤ k
    · have : n ≤ Nat.sqrt k := Nat.le_sqrt.2 h
      simp [h]; omega
    · have : Nat.sqrt k < n := by
        by_contra h'; exact h (Nat.le_sqrt.1 (Nat.le_of_not_lt h'))
      simp [h]; omega

/-- `⌊√k⌋ + 1` for unary `k`. -/
private theorem SCEv_sqrt1_unary {α : Type} [Enc α] {k : α → ℕ} (hk : Unary k) :
    Unary fun x => Nat.sqrt (k x) + 1 := by
  have h1 : Unary fun x => k x + 1 := Unary.add hk (Unary.const 1)
  have hp : PolyT fun x => ((List.range (k x + 1)).filter fun i => decide (i * i ≤ k x)).length :=
    length (filter (f := fun x (i : ℕ) => decide (i * i ≤ k x))
      (decide_le (by fun_prop) ((Unary.poly hk).comp (g := fun p : α × ℕ => p.1) (by fun_prop)))
      (range h1))
  refine Unary.of_le h1 (hp.congr fun x => ?_) fun x => ?_
  · rw [SCEv_count_sqrt]
    have := Nat.sqrt_le_self (k x)
    omega
  · have := Nat.sqrt_le_self (k x)
    omega

private theorem SCEv_sqrt_unary {α : Type} [Enc α] {k : α → ℕ} (hk : Unary k) :
    Unary fun x => Nat.sqrt (k x) :=
  Unary.of_le hk ((pred (Unary.poly (SCEv_sqrt1_unary hk))).congr fun x => by simp)
    fun x => Nat.sqrt_le_self _

private theorem SCEv_ofBitsL_eq (l : List ℕ) :
    ofBitsL l = l.foldr (fun v c => c + c + (if v = 0 then 0 else 1)) 0 := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [ofBitsL, List.foldr_cons, ← ih]; omega

private theorem SCEv_ofBitsL_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => ofBitsL (l x) := by
  have h : PolyT fun x => (l x).foldr (fun v c => c + c + (if v = 0 then 0 else 1)) 0 := by
    refine foldr_add (g := fun _ v c => c + c + (if v = 0 then 0 else 1)) hl (by fun_prop)
      (by fun_prop) ⟨fun _ => 9, PB.const 9, fun x c e _ => ?_⟩
    have := len_dbl_add_le c (if e = 0 then 0 else 1)
    have h2 : len (if e = 0 then 0 else 1) ≤ 5 := by
      split_ifs <;> simp [len_nat, Nat.size_one]
    dsimp only
    omega
  exact h.congr fun x => (SCEv_ofBitsL_eq _).symm

private theorem SCEv_getLastD_polyT {α β : Type} [Enc α] [Enc β] {l : α → List β} {d : α → β}
    (hl : PolyT l) (hd : PolyT d) : PolyT fun x => (l x).getLastD (d x) := by
  refine (show PolyT fun x => (l x).reverse.headD (d x) by fun_prop).congr fun x => ?_
  simp [List.getLastD_eq_getLast?, List.headD_eq_head?_getD, List.head?_reverse]

private theorem SCEv_foldl_pick (p : ℕ → Prop) [DecidablePred p] : ∀ (l : List ℕ) (d : ℕ),
    l.foldl (fun acc a => if p a then a else acc) d = (l.filter fun a => decide (p a)).getLastD d
  | [], _ => rfl
  | a :: l, d => by
    rw [List.foldl_cons, SCEv_foldl_pick p l, List.filter_cons]
    by_cases h : p a
    · simp only [h, ite_true, decide_true]
      rw [List.getLastD_cons]
    · simp [h]

private theorem SCEv_getLastD_mem_or {l : List ℕ} {d : ℕ} : l.getLastD d ∈ l ∨ l.getLastD d = d := by
  rcases List.eq_nil_or_concat l with h | ⟨L, b, h⟩
  · subst h; simp
  · subst h; simp

/-- The largest `a < min E' E0` with `C(a, r') ≤ c` (`0` if none). -/
private def SCEv_pick (E0 E' r' c : ℕ) : ℕ :=
  ((List.range (min E' E0)).filter fun a => decide (Nat.choose (min a E0) r' ≤ c)).getLastD 0

/-- One round of `unrankSub`, clamped by `E0`. -/
private def SCEv_uStep (E0 : ℕ) (st : ℕ × ℕ × List ℕ) (r' : ℕ) : ℕ × ℕ × List ℕ :=
  (SCEv_pick E0 st.1 r' st.2.1,
    st.2.1 - Nat.choose (min (SCEv_pick E0 st.1 r' st.2.1) E0) r',
    st.2.2 ++ [SCEv_pick E0 st.1 r' st.2.1])

/-- `unrankSub` as a fold, clamped by `E0`. -/
private def SCEv_U (E0 r c : ℕ) : List ℕ :=
  (((List.range (min r E0)).reverse.map (· + 1)).foldl (SCEv_uStep E0) (E0, c, [])).2.2

private theorem SCEv_pick_le' (E0 E' r' c : ℕ) : SCEv_pick E0 E' r' c ≤ min E' E0 := by
  unfold SCEv_pick
  rcases SCEv_getLastD_mem_or (l := ((List.range (min E' E0)).filter
      fun a => decide (Nat.choose (min a E0) r' ≤ c))) (d := 0) with h | h
  · rw [List.mem_filter, List.mem_range] at h; omega
  · rw [h]; omega

private theorem SCEv_fold_U (E0 : ℕ) : ∀ (r E c : ℕ) (acc : List ℕ), E ≤ E0 →
    (((List.range r).reverse.map (· + 1)).foldl (SCEv_uStep E0) (E, c, acc)).2.2 =
      acc ++ unrankSub E r c
  | 0, _, _, _, _ => by simp [unrankSub]
  | r + 1, E, c, acc, hE => by
    rw [List.range_succ, List.reverse_append, List.map_append, List.foldl_append]
    simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil]
    have hp := SCEv_pick_le' E0 E (r + 1) c
    have hmin : min (SCEv_pick E0 E (r + 1) c) E0 = SCEv_pick E0 E (r + 1) c :=
      min_eq_left (by omega)
    have hu : SCEv_uStep E0 (E, c, acc) (r + 1) = (SCEv_pick E0 E (r + 1) c,
        c - Nat.choose (SCEv_pick E0 E (r + 1) c) (r + 1), acc ++ [SCEv_pick E0 E (r + 1) c]) := by
      simp only [SCEv_uStep, hmin]
    rw [hu, SCEv_fold_U E0 r _ _ _ (by omega), unrankSub]
    have ha' : (List.range E).foldl (fun acc a => if Nat.choose a (r + 1) ≤ c then a else acc) 0
        = SCEv_pick E0 E (r + 1) c := by
      rw [SCEv_foldl_pick (fun a => Nat.choose a (r + 1) ≤ c), SCEv_pick, min_eq_left hE]
      congr 1
      refine List.filter_congr fun b hb => ?_
      rw [List.mem_range] at hb
      rw [min_eq_left (by omega)]
    simp only [List.append_assoc, List.singleton_append]
    rw [ha']

private theorem SCEv_U_eq {E0 r c : ℕ} (h : r ≤ E0) : SCEv_U E0 r c = unrankSub E0 r c := by
  unfold SCEv_U
  rw [min_eq_left h, SCEv_fold_U E0 r E0 c [] le_rfl, List.nil_append]

private theorem SCEv_min_unary {α : Type} [Enc α] {a E : α → ℕ} (ha : PolyT a) (hE : Unary E) :
    Unary fun x => min (a x) (E x) :=
  Unary.of_le hE (min' ha (Unary.poly hE)) fun _ => min_le_right _ _

private theorem SCEv_pick_polyT {α : Type} [Enc α] {E0 E' r' c : α → ℕ} (hE : Unary E0)
    (hE' : PolyT E') (hr : PolyT r') (hc : PolyT c) :
    PolyT fun x => SCEv_pick (E0 x) (E' x) (r' x) (c x) := by
  unfold SCEv_pick
  have hE1 : Unary fun p : α × ℕ => E0 p.1 := hE.comp (by fun_prop)
  have hb : PolyT fun p : α × ℕ => decide (Nat.choose (min p.2 (E0 p.1)) (r' p.1) ≤ c p.1) :=
    decide_le (SCEv_choose_polyT (SCEv_min_unary (by fun_prop) hE1) (by fun_prop)) (by fun_prop)
  exact SCEv_getLastD_polyT (filter hb (range (SCEv_min_unary hE' hE))) (const 0)

private theorem SCEv_U_polyT {α : Type} [Enc α] {E0 r c : α → ℕ} (hE : Unary E0) (hr : PolyT r)
    (hc : PolyT c) : PolyT fun x => SCEv_U (E0 x) (r x) (c x) := by
  have hEp := Unary.poly hE
  obtain ⟨t, ht, -, hlt⟩ := len_bound hEp
  have hl : PolyT fun x => (List.range (min (r x) (E0 x))).reverse.map (· + 1) := by
    have := range (SCEv_min_unary hr hE); fun_prop
  have hE1 : Unary fun p : α × (ℕ × ℕ × List ℕ) × ℕ => E0 p.1 := hE.comp (by fun_prop)
  have hpk : PolyT fun p : α × (ℕ × ℕ × List ℕ) × ℕ => SCEv_pick (E0 p.1) p.2.1.1 p.2.2 p.2.1.2.1 :=
    SCEv_pick_polyT hE1 (by fun_prop) (by fun_prop) (by fun_prop)
  have hst : PolyT fun p : α × (ℕ × ℕ × List ℕ) × ℕ => SCEv_uStep (E0 p.1) p.2.1 p.2.2 := by
    unfold SCEv_uStep
    have := SCEv_choose_polyT (SCEv_min_unary hpk hE1) (j := fun p => p.2.2) (by fun_prop)
    fun_prop
  have h := foldl_add (l := fun x => (List.range (min (r x) (E0 x))).reverse.map (· + 1))
    (a := fun x => (E0 x, c x, ([] : List ℕ))) (g := fun x => SCEv_uStep (E0 x)) hl (by fun_prop)
    hst ⟨fun n => t n + t n + 10, (ht.add ht).add (PB.const 10), fun x st e _ => ?_⟩
  · exact (snd (snd h)).congr fun x => rfl
  · obtain ⟨E', c', acc⟩ := st
    have hp : SCEv_pick (E0 x) E' e c' ≤ E0 x := (SCEv_pick_le' _ _ _ _).trans (min_le_right _ _)
    have h1 := len_nat_mono hp
    have h2 := len_nat_mono (Nat.sub_le c' (Nat.choose (min (SCEv_pick (E0 x) E' e c') (E0 x)) e))
    have h3 := len_append acc [SCEv_pick (E0 x) E' e c']
    have h4 := hlt x
    simp only [SCEv_uStep, len_pair, len_cons, len_nil] at *
    omega

/-! ## The instance, clamped -/

/-- The tuple with `n` clamped to `Σ |F_i|` (no change under the guard of `scEv`). -/
private def SCEv_cl (t : SCT) : SCT := (min t.1 (t.2.2.1.map List.length).sum, t.2)

private theorem SCEv_cl_n_unary : Unary fun t : SCT => (SCEv_cl t).1 :=
  (unary_min_length (q := fun t : SCT => t.1) (l := fun t : SCT => t.2.2.1.flatten) (by fun_prop)
    (by fun_prop)).congr fun t => by simp [SCEv_cl, List.length_flatten]

private theorem SCEv_z_unary : Unary fun t : SCT => scZ (toSC (SCEv_cl t)) :=
  SCEv_sqrt1_unary (SCEv_sqrt_unary SCEv_cl_n_unary)

private theorem SCEv_z_polyT : PolyT fun t : SCT => scZ (toSC (SCEv_cl t)) :=
  Unary.poly SCEv_z_unary

private theorem SCEv_pairs_eq (t : SCT) (p q : ℕ) :
    scPairs (toSC (SCEv_cl t)) p q =
      ((List.range t.2.2.1.length).filter fun i => decide (i % scZ (toSC (SCEv_cl t)) = p)).flatMap
        fun i => ((SCEv_srt (t.2.2.1.getD i [])).filter
          fun u => decide (u % scZ (toSC (SCEv_cl t)) = q)).map fun u => (i, u) := by
  simp only [scPairs, SCInst.setOf, SCInst.m, SCEv_sort_toFinset]
  rfl

private theorem SCEv_pairs_polyT :
    PolyT fun a : SCT × ℕ × ℕ => scPairs (toSC (SCEv_cl a.1)) a.2.1 a.2.2 := by
  have hz : PolyT fun a : SCT × ℕ × ℕ => scZ (toSC (SCEv_cl a.1)) :=
    SCEv_z_polyT.comp (g := fun a : SCT × ℕ × ℕ => a.1) (by fun_prop)
  have hz2 : PolyT fun b : (SCT × ℕ × ℕ) × ℕ => scZ (toSC (SCEv_cl b.1.1)) :=
    SCEv_z_polyT.comp (g := fun b : (SCT × ℕ × ℕ) × ℕ => b.1.1) (by fun_prop)
  have hz3 : PolyT fun b : ((SCT × ℕ × ℕ) × ℕ) × ℕ => scZ (toSC (SCEv_cl b.1.1.1)) :=
    SCEv_z_polyT.comp (g := fun b : ((SCT × ℕ × ℕ) × ℕ) × ℕ => b.1.1.1) (by fun_prop)
  have hs : PolyT fun b : (SCT × ℕ × ℕ) × ℕ => SCEv_srt (b.1.1.2.2.1.getD b.2 []) :=
    SCEv_srt_polyT (by fun_prop)
  have hr : PolyT fun a : SCT × ℕ × ℕ => List.range a.1.2.2.1.length :=
    range (Unary.of_length (by fun_prop))
  refine PolyT.congr ?_ fun a => (SCEv_pairs_eq a.1 a.2.1 a.2.2).symm
  fun_prop

/-! ## Blocks -/

private theorem SCEv_pairsB_polyT :
    PolyT fun p : (SCT × List ℕ) × ℕ => scPairs (toSC (SCEv_cl p.1.1))
      (p.2 / scZ (toSC (SCEv_cl p.1.1))) (p.2 % scZ (toSC (SCEv_cl p.1.1))) := by
  have hz : PolyT fun p : (SCT × List ℕ) × ℕ => scZ (toSC (SCEv_cl p.1.1)) :=
    SCEv_z_polyT.comp (g := fun p : (SCT × List ℕ) × ℕ => p.1.1) (by fun_prop)
  exact SCEv_pairs_polyT.comp (g := fun p : (SCT × List ℕ) × ℕ => (p.1.1,
    p.2 / scZ (toSC (SCEv_cl p.1.1)), p.2 % scZ (toSC (SCEv_cl p.1.1)))) (by fun_prop)

private theorem SCEv_E_unary :
    Unary fun p : (SCT × List ℕ) × ℕ => (scPairs (toSC (SCEv_cl p.1.1))
      (p.2 / scZ (toSC (SCEv_cl p.1.1))) (p.2 % scZ (toSC (SCEv_cl p.1.1)))).length :=
  Unary.of_length SCEv_pairsB_polyT

private theorem SCEv_bits_polyT :
    PolyT fun p : (SCT × List ℕ) × ℕ => scBits (toSC (SCEv_cl p.1.1)) p.1.2 p.2 := by
  unfold scBits blkBits
  exact SCEv_clog_polyT (SCEv_choose_polyT SCEv_E_unary (by fun_prop))

/-- `scDecode` with the clamped unranking. -/
private def SCEv_dec (J : SCInst) (r : List ℕ) (b : ℕ) (vs : List ℕ) : Option (List (ℕ × ℕ)) :=
  if ofBitsL vs < Nat.choose (scPairs J (b / scZ J) (b % scZ J)).length (r.getD b 0) then
    some ((SCEv_U (scPairs J (b / scZ J) (b % scZ J)).length (r.getD b 0) (ofBitsL vs)).map
      fun pos => (scPairs J (b / scZ J) (b % scZ J)).getD pos (0, 0))
  else none

private theorem SCEv_dec_eq (J : SCInst) (r : List ℕ) (b : ℕ) (vs : List ℕ) :
    scDecode J r b vs = SCEv_dec J r b vs := by
  unfold scDecode SCEv_dec
  simp only
  split_ifs with h
  · have hr : r.getD b 0 ≤ (scPairs J (b / scZ J) (b % scZ J)).length := by
      by_contra hc
      rw [Nat.choose_eq_zero_of_lt (by omega)] at h
      omega
    rw [SCEv_U_eq hr]
  · rfl

private theorem SCEv_dec_polyT :
    PolyT fun p : ((SCT × List ℕ) × ℕ) × List ℕ =>
      SCEv_dec (toSC (SCEv_cl p.1.1.1)) p.1.1.2 p.1.2 p.2 := by
  have hP : PolyT fun p : ((SCT × List ℕ) × ℕ) × List ℕ => scPairs (toSC (SCEv_cl p.1.1.1))
      (p.1.2 / scZ (toSC (SCEv_cl p.1.1.1))) (p.1.2 % scZ (toSC (SCEv_cl p.1.1.1))) :=
    SCEv_pairsB_polyT.comp (g := fun p : ((SCT × List ℕ) × ℕ) × List ℕ => p.1) (by fun_prop)
  have hE : Unary fun p : ((SCT × List ℕ) × ℕ) × List ℕ => (scPairs (toSC (SCEv_cl p.1.1.1))
      (p.1.2 / scZ (toSC (SCEv_cl p.1.1.1))) (p.1.2 % scZ (toSC (SCEv_cl p.1.1.1)))).length :=
    SCEv_E_unary.comp (by fun_prop)
  have hc : PolyT fun p : ((SCT × List ℕ) × ℕ) × List ℕ => ofBitsL p.2 :=
    SCEv_ofBitsL_polyT (by fun_prop)
  have hC := SCEv_choose_polyT hE (j := fun p => p.1.1.2.getD p.1.2 0) (by fun_prop)
  have hU := SCEv_U_polyT hE (r := fun p => p.1.1.2.getD p.1.2 0) (by fun_prop) hc
  have hP2 : PolyT fun q : (((SCT × List ℕ) × ℕ) × List ℕ) × ℕ => scPairs (toSC (SCEv_cl q.1.1.1.1))
      (q.1.1.2 / scZ (toSC (SCEv_cl q.1.1.1.1))) (q.1.1.2 % scZ (toSC (SCEv_cl q.1.1.1.1))) :=
    hP.comp (g := fun q : (((SCT × List ℕ) × ℕ) × List ℕ) × ℕ => q.1) (by fun_prop)
  unfold SCEv_dec
  fun_prop

private theorem SCEv_len_list_le {β : Type} [Enc β] (l : List β) (B : ℕ) (h : ∀ y ∈ l, len y ≤ B) :
    len l ≤ l.length * (B + 2) + 2 := by
  rw [len_list]
  have : (l.map fun a => len a + 2).sum ≤ l.length * (B + 2) := by
    have := List.sum_le_length_nsmul (l.map fun a => len a + 2) (B + 2) (by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      have := h a ha; omega)
    simpa using this
  omega

private theorem SCEv_fold_U_length (E0 : ℕ) : ∀ (l : List ℕ) (st : ℕ × ℕ × List ℕ),
    (l.foldl (SCEv_uStep E0) st).2.2.length = st.2.2.length + l.length
  | [], _ => rfl
  | a :: l, st => by
    rw [List.foldl_cons, SCEv_fold_U_length E0 l]
    simp [SCEv_uStep]; omega

private theorem SCEv_U_length (E0 r c : ℕ) : (SCEv_U E0 r c).length = min r E0 := by
  unfold SCEv_U
  rw [SCEv_fold_U_length]
  simp

private theorem SCEv_len_getD_le (P : List (ℕ × ℕ)) (i : ℕ) : len (P.getD i (0, 0)) ≤ len P + 6 := by
  rcases lt_or_ge i P.length with h | h
  · have := len_le_of_mem (List.getElem_mem h)
    rw [List.getD_eq_getElem _ _ h]; omega
  · rw [List.getD_eq_default _ _ h]
    simp [len_pair, len_nat]

private theorem SCEv_len_dec_le (J : SCInst) (r : List ℕ) (b : ℕ) (vs : List ℕ) :
    len (SCEv_dec J r b vs) ≤
      len (scPairs J (b / scZ J) (b % scZ J)) * (len (scPairs J (b / scZ J) (b % scZ J)) + 8) + 6 := by
  unfold SCEv_dec
  split_ifs
  · rw [len_some]
    set P := scPairs J (b / scZ J) (b % scZ J)
    have h1 := SCEv_len_list_le ((SCEv_U P.length (r.getD b 0) (ofBitsL vs)).map
      fun pos => P.getD pos (0, 0)) (len P + 6) (by
        intro y hy
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        exact SCEv_len_getD_le P i)
    rw [List.length_map, SCEv_U_length] at h1
    have h2 : min (r.getD b 0) P.length ≤ len P := (min_le_right _ _).trans (length_le_len P)
    have h3 := Nat.mul_le_mul_right (len P + 8) h2
    rw [show len P + 6 + 2 = len P + 8 by omega] at h1
    omega
  · rw [len_none]; omega

/-- One block of `scDecodeAll`. -/
private def SCEv_dStep (J : SCInst) (r : List ℕ) (st : List ℕ × Option (List (ℕ × ℕ))) (b : ℕ) :
    List ℕ × Option (List (ℕ × ℕ)) :=
  (st.1.drop (scBits J r b),
    st.2.bind fun acc => (SCEv_dec J r b (st.1.take (scBits J r b))).map (acc ++ ·))

private theorem SCEv_dStep_none (J : SCInst) (r : List ℕ) : ∀ (bs vs : List ℕ),
    (bs.foldl (SCEv_dStep J r) (vs, none)).2 = none
  | [], _ => rfl
  | b :: bs, vs => by
    rw [List.foldl_cons]
    exact SCEv_dStep_none J r bs _

private theorem SCEv_dStep_fold (J : SCInst) (r : List ℕ) : ∀ (bs vs : List ℕ) (acc : List (ℕ × ℕ)),
    (bs.foldl (SCEv_dStep J r) (vs, some acc)).2 = (scDecodeAll J r bs vs).map (acc ++ ·)
  | [], _, _ => by simp [scDecodeAll]
  | b :: bs, vs, acc => by
    rw [List.foldl_cons, scDecodeAll]
    simp only [SCEv_dStep, ← SCEv_dec_eq]
    cases h : scDecode J r b (vs.take (scBits J r b)) with
    | none => simp [SCEv_dStep_none]
    | some s =>
      simp only [Option.map_some, Option.bind_some]
      rw [SCEv_dStep_fold J r bs _ (acc ++ s)]
      cases scDecodeAll J r bs (vs.drop (scBits J r b)) <;> simp

private theorem SCEv_dAll_polyT :
    PolyT fun x : (SCT × List ℕ) × List ℕ × List ℕ =>
      scDecodeAll (toSC (SCEv_cl x.1.1)) x.1.2 x.2.1 x.2.2 := by
  have hb : PolyT fun p : ((SCT × List ℕ) × List ℕ × List ℕ) × (List ℕ × Option (List (ℕ × ℕ))) × ℕ =>
      scBits (toSC (SCEv_cl p.1.1.1)) p.1.1.2 p.2.2 :=
    SCEv_bits_polyT.comp (g := fun p : ((SCT × List ℕ) × List ℕ × List ℕ) ×
      (List ℕ × Option (List (ℕ × ℕ))) × ℕ => (p.1.1, p.2.2)) (by fun_prop)
  have hd : PolyT fun p : ((SCT × List ℕ) × List ℕ × List ℕ) × (List ℕ × Option (List (ℕ × ℕ))) × ℕ =>
      SCEv_dec (toSC (SCEv_cl p.1.1.1)) p.1.1.2 p.2.2
        (p.2.1.1.take (scBits (toSC (SCEv_cl p.1.1.1)) p.1.1.2 p.2.2)) :=
    SCEv_dec_polyT.comp (g := fun p : ((SCT × List ℕ) × List ℕ × List ℕ) ×
      (List ℕ × Option (List (ℕ × ℕ))) × ℕ => ((p.1.1, p.2.2),
        p.2.1.1.take (scBits (toSC (SCEv_cl p.1.1.1)) p.1.1.2 p.2.2))) (by fun_prop)
  have hd2 : PolyT fun q : (((SCT × List ℕ) × List ℕ × List ℕ) × (List ℕ × Option (List (ℕ × ℕ))) × ℕ)
      × List (ℕ × ℕ) => SCEv_dec (toSC (SCEv_cl q.1.1.1.1)) q.1.1.1.2 q.1.2.2
        (q.1.2.1.1.take (scBits (toSC (SCEv_cl q.1.1.1.1)) q.1.1.1.2 q.1.2.2)) :=
    hd.comp (g := fun q : (((SCT × List ℕ) × List ℕ × List ℕ) × (List ℕ × Option (List (ℕ × ℕ))) × ℕ)
      × List (ℕ × ℕ) => q.1) (by fun_prop)
  have hg : PolyT fun p : ((SCT × List ℕ) × List ℕ × List ℕ) × (List ℕ × Option (List (ℕ × ℕ))) × ℕ =>
      SCEv_dStep (toSC (SCEv_cl p.1.1.1)) p.1.1.2 p.2.1 p.2.2 := by
    unfold SCEv_dStep
    fun_prop
  obtain ⟨B, hB, hBm⟩ := len_bound_mem (f := fun (x : (SCT × List ℕ) × List ℕ × List ℕ) (e : ℕ) =>
      scPairs (toSC (SCEv_cl x.1.1)) (e / scZ (toSC (SCEv_cl x.1.1))) (e % scZ (toSC (SCEv_cl x.1.1))))
    (SCEv_pairsB_polyT.comp (g := fun p : ((SCT × List ℕ) × List ℕ × List ℕ) × ℕ => (p.1.1, p.2))
      (by fun_prop)) (l := fun x => x.2.1) (by fun_prop)
  have h := foldl_add (l := fun x : (SCT × List ℕ) × List ℕ × List ℕ => x.2.1)
    (a := fun x => (x.2.2, (some [] : Option (List (ℕ × ℕ)))))
    (g := fun x => SCEv_dStep (toSC (SCEv_cl x.1.1)) x.1.2) (by fun_prop) (by fun_prop) hg
    ⟨fun n => B n * (B n + 8) + 6, (hB.mul (hB.add (PB.const 8))).add (PB.const 6),
      fun x c e he => ?_⟩
  · refine (snd h).congr fun x => ?_
    rw [SCEv_dStep_fold]
    simp
  · obtain ⟨vs, o⟩ := c
    have h1 := hBm x e he
    have h2 := SCEv_len_dec_le (toSC (SCEv_cl x.1.1)) x.1.2 e
      (vs.take (scBits (toSC (SCEv_cl x.1.1)) x.1.2 e))
    have h3 := Nat.mul_le_mul h1 (Nat.add_le_add_right h1 8)
    have h4 := len_drop_le vs (scBits (toSC (SCEv_cl x.1.1)) x.1.2 e)
    simp only [SCEv_dStep, len_pair]
    cases o with
    | none => simp only [Option.bind_none]; omega
    | some acc =>
      simp only [Option.bind_some]
      cases hs : SCEv_dec (toSC (SCEv_cl x.1.1)) x.1.2 e
          (vs.take (scBits (toSC (SCEv_cl x.1.1)) x.1.2 e)) with
      | none => simp only [Option.map_none, len_none, len_some]; omega
      | some s =>
        rw [hs, len_some] at h2
        have h5 := len_append acc s
        simp only [Option.map_some, len_some]
        omega

/-! ## The evaluator -/

/-- The evaluator of `scCsp J r`, with lists for sets. -/
private def SCEv_evL (J : SCInst) (r : List ℕ) (k : ℕ) (vs : List ℕ) : Option ℕ :=
  (scDecodeAll J r (scCBlocks J k) vs).elim none fun sel =>
    if k < scZ J then
      (bif decide ((sel.map Prod.snd).dedup = sel.map Prod.snd) &&
          decide ((sel.map Prod.snd).length = ((List.range J.n).filter fun u => u % scZ J = k).length)
        then some 0 else none)
    else some (((sel.map Prod.fst).dedup.map J.wtOf).sum)

private theorem SCEv_ev_eq (J : SCInst) (r : List ℕ) (k : ℕ) (vs : List ℕ) :
    (scCsp J r).ev k vs = SCEv_evL J r k vs := by
  simp only [scCsp, SCEv_evL]
  cases scDecodeAll J r (scCBlocks J k) vs with
  | none => rfl
  | some sel =>
    simp only [Option.elim_some, SCEv_setWt_toFinset]
    split_ifs with h1 h2 <;> simp_all [List.dedup_eq_self]

private theorem SCEv_blocks_polyT :
    PolyT fun x : SCT × ℕ => scCBlocks (toSC (SCEv_cl x.1)) x.2 := by
  have hz : Unary fun x : SCT × ℕ => scZ (toSC (SCEv_cl x.1)) :=
    SCEv_z_unary.comp (h := fun x : SCT × ℕ => x.1) (by fun_prop)
  have hz2 : PolyT fun p : (SCT × ℕ) × ℕ => scZ (toSC (SCEv_cl p.1.1)) :=
    SCEv_z_polyT.comp (g := fun p : (SCT × ℕ) × ℕ => p.1.1) (by fun_prop)
  have hr := range hz
  have hzp := Unary.poly hz
  have h1 : PolyT fun x : SCT × ℕ => (List.range (scZ (toSC (SCEv_cl x.1)))).map
      fun p => p * scZ (toSC (SCEv_cl x.1)) + x.2 :=
    map (f := fun (x : SCT × ℕ) (p : ℕ) => p * scZ (toSC (SCEv_cl x.1)) + x.2) (by fun_prop) hr
  have h2 : PolyT fun x : SCT × ℕ => (List.range (scZ (toSC (SCEv_cl x.1)))).map
      fun q => (x.2 - scZ (toSC (SCEv_cl x.1))) * scZ (toSC (SCEv_cl x.1)) + q :=
    map (f := fun (x : SCT × ℕ) (q : ℕ) =>
      (x.2 - scZ (toSC (SCEv_cl x.1))) * scZ (toSC (SCEv_cl x.1)) + q)
      (add (mul (sub (f := fun p : (SCT × ℕ) × ℕ => p.1.2) (by fun_prop) hz2) hz2)
        (g := fun p : (SCT × ℕ) × ℕ => p.2) (by fun_prop)) hr
  have hc : PolyT fun x : SCT × ℕ => decide (x.2 < scZ (toSC (SCEv_cl x.1))) :=
    decide_lt (by fun_prop) hzp
  refine (ite' (c := fun x : SCT × ℕ => x.2 < scZ (toSC (SCEv_cl x.1))) hc h1 h2).congr
    fun x => ?_
  simp only [scCBlocks]

private theorem SCEv_evL_polyT :
    PolyT fun x : (SCT × List ℕ) × ℕ × List ℕ =>
      SCEv_evL (toSC (SCEv_cl x.1.1)) x.1.2 x.2.1 x.2.2 := by
  have hB : PolyT fun x : (SCT × List ℕ) × ℕ × List ℕ => scCBlocks (toSC (SCEv_cl x.1.1)) x.2.1 :=
    SCEv_blocks_polyT.comp (g := fun x : (SCT × List ℕ) × ℕ × List ℕ => (x.1.1, x.2.1))
      (by fun_prop)
  have hD : PolyT fun x : (SCT × List ℕ) × ℕ × List ℕ =>
      scDecodeAll (toSC (SCEv_cl x.1.1)) x.1.2 (scCBlocks (toSC (SCEv_cl x.1.1)) x.2.1) x.2.2 :=
    SCEv_dAll_polyT.comp (g := fun x : (SCT × List ℕ) × ℕ × List ℕ =>
      (x.1, scCBlocks (toSC (SCEv_cl x.1.1)) x.2.1, x.2.2)) (by fun_prop)
  have hz : PolyT fun p : ((SCT × List ℕ) × ℕ × List ℕ) × List (ℕ × ℕ) =>
      scZ (toSC (SCEv_cl p.1.1.1)) :=
    SCEv_z_polyT.comp (g := fun p : ((SCT × List ℕ) × ℕ × List ℕ) × List (ℕ × ℕ) => p.1.1.1)
      (by fun_prop)
  have hz2 : PolyT fun p : (((SCT × List ℕ) × ℕ × List ℕ) × List (ℕ × ℕ)) × ℕ =>
      scZ (toSC (SCEv_cl p.1.1.1.1)) :=
    SCEv_z_polyT.comp (g := fun p : (((SCT × List ℕ) × ℕ × List ℕ) × List (ℕ × ℕ)) × ℕ =>
      p.1.1.1.1) (by fun_prop)
  have hn : PolyT fun p : ((SCT × List ℕ) × ℕ × List ℕ) × List (ℕ × ℕ) =>
      List.range (toSC (SCEv_cl p.1.1.1)).n :=
    range (SCEv_cl_n_unary.comp (h := fun p : ((SCT × List ℕ) × ℕ × List ℕ) × List (ℕ × ℕ) =>
      p.1.1.1) (by fun_prop))
  have hnd : PolyT fun p : ((SCT × List ℕ) × ℕ × List ℕ) × List (ℕ × ℕ) =>
      decide ((p.2.map Prod.snd).dedup = p.2.map Prod.snd) :=
    decide_eq (f := fun p : ((SCT × List ℕ) × ℕ × List ℕ) × List (ℕ × ℕ) =>
      (p.2.map Prod.snd).dedup) (by fun_prop) (by fun_prop)
  have hct : PolyT fun p : ((SCT × List ℕ) × ℕ × List ℕ) × List (ℕ × ℕ) =>
      ((List.range (toSC (SCEv_cl p.1.1.1)).n).filter
        fun u => u % scZ (toSC (SCEv_cl p.1.1.1)) = p.1.2.1).length := by
    fun_prop
  have hln : PolyT fun p : ((SCT × List ℕ) × ℕ × List ℕ) × List (ℕ × ℕ) =>
      decide ((p.2.map Prod.snd).length = ((List.range (toSC (SCEv_cl p.1.1.1)).n).filter
        fun u => u % scZ (toSC (SCEv_cl p.1.1.1)) = p.1.2.1).length) :=
    decide_eq (by fun_prop) hct
  have hb : PolyT fun p : ((SCT × List ℕ) × ℕ × List ℕ) × List (ℕ × ℕ) =>
      (bif decide ((p.2.map Prod.snd).dedup = p.2.map Prod.snd) &&
          decide ((p.2.map Prod.snd).length = ((List.range (toSC (SCEv_cl p.1.1.1)).n).filter
            fun u => u % scZ (toSC (SCEv_cl p.1.1.1)) = p.1.2.1).length)
        then some 0 else none) :=
    cond' (and' hnd hln) (const _) (const _)
  have hw : PolyT fun p : ((SCT × List ℕ) × ℕ × List ℕ) × List (ℕ × ℕ) =>
      some (((p.2.map Prod.fst).dedup.map fun i => p.1.1.1.2.2.2.getD i 0).sum) := by
    fun_prop
  have hlt : PolyT fun p : ((SCT × List ℕ) × ℕ × List ℕ) × List (ℕ × ℕ) =>
      decide (p.1.2.1 < scZ (toSC (SCEv_cl p.1.1.1))) := decide_lt (by fun_prop) hz
  have hf := ite' (c := fun p : ((SCT × List ℕ) × ℕ × List ℕ) × List (ℕ × ℕ) =>
    p.1.2.1 < scZ (toSC (SCEv_cl p.1.1.1))) hlt hb hw
  exact (optionElim (d := fun _ => (none : Option ℕ)) hD (const _) hf).congr fun x => rfl

theorem scEv_polyT : PolyT fun q : List ℕ × ℕ × List ℕ => scEv q.1 q.2.1 q.2.2 := by
  have hp : PolyT fun q : List ℕ × ℕ × List ℕ => parseSC ((q.1.drop 1).drop (q.1.headD 0)) :=
    parseSC_polyT.comp (g := fun q : List ℕ × ℕ × List ℕ => (q.1.drop 1).drop (q.1.headD 0))
      (by fun_prop)
  have he : PolyT fun q : List ℕ × ℕ × List ℕ =>
      SCEv_evL (toSC (SCEv_cl (parseSC ((q.1.drop 1).drop (q.1.headD 0)))))
        ((q.1.drop 1).take (q.1.headD 0)) q.2.1 q.2.2 :=
    SCEv_evL_polyT.comp (g := fun q : List ℕ × ℕ × List ℕ =>
      ((parseSC ((q.1.drop 1).drop (q.1.headD 0)), (q.1.drop 1).take (q.1.headD 0)), q.2.1, q.2.2))
      (by fun_prop)
  have h : PolyT fun q : List ℕ × ℕ × List ℕ =>
      if (parseSC ((q.1.drop 1).drop (q.1.headD 0))).1 ≤
          ((parseSC ((q.1.drop 1).drop (q.1.headD 0))).2.2.1.map List.length).sum
      then SCEv_evL (toSC (SCEv_cl (parseSC ((q.1.drop 1).drop (q.1.headD 0)))))
        ((q.1.drop 1).take (q.1.headD 0)) q.2.1 q.2.2
      else none := by
    fun_prop
  refine h.congr fun q => ?_
  unfold scEv
  simp only
  split_ifs with hg hg' hg'
  · rw [SCEv_ev_eq]
    congr 2
    simp only [SCEv_cl] at hg ⊢
    rw [min_eq_left hg]
  · exact absurd hg hg'
  · exact absurd hg' hg
  · rfl

end RingCSP.Cont.SC
