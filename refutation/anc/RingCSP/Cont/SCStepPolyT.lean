module

public import RingCSP.Cont.SCMDefs
public import ToTuring.Lib.List3
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2
public import ToTuring.Lib.Int

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Unif Groundwork Groundwork.PolyT

/-! ## Generic helpers -/

private theorem SCSt_oi_polyT :
    PolyT fun p : List ℕ × ℕ => p.1.orderedInsert (· ≤ ·) p.2 := by
  refine (show PolyT fun p : List ℕ × ℕ => p.1.takeWhile (fun b => decide (b < p.2)) ++
      p.2 :: p.1.dropWhile (fun b => decide (b < p.2)) by fun_prop).congr ?_
  intro p; rw [List.orderedInsert_eq_take_drop]; simp

private theorem SCSt_len_oi (c : List ℕ) (a : ℕ) :
    len (c.orderedInsert (· ≤ ·) a) = len (a :: c) := by
  rw [len_list, len_list, ((List.perm_orderedInsert (· ≤ ·) a c).map _).sum_eq]

private theorem SCSt_isort_eq (l : List ℕ) :
    l.insertionSort (· ≤ ·) = l.reverse.foldl (fun c a => c.orderedInsert (· ≤ ·) a) [] := by
  rw [List.foldl_reverse]
  induction l with
  | nil => exact List.insertionSort_nil _
  | cons a l ih => simp [ih]

private theorem SCSt_isort_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).insertionSort (· ≤ ·) := by
  obtain ⟨s, hs, _, hls⟩ := PolyT.len_bound hl
  have h : PolyT fun x => (l x).reverse.foldl (fun c a => c.orderedInsert (· ≤ ·) a) [] := by
    refine PolyT.foldl_add (g := fun _ (c : List ℕ) (a : ℕ) => c.orderedInsert (· ≤ ·) a)
      (by fun_prop) (by fun_prop) ?_ ⟨fun n => s n + 2, hs.add (PB.const 2), ?_⟩
    · exact PolyT.comp (g := fun p : α × List ℕ × ℕ => (p.2.1, p.2.2)) SCSt_oi_polyT (by fun_prop)
    intro x c e he
    rw [List.mem_reverse] at he
    have := (len_le_of_mem he).trans (hls x)
    rw [SCSt_len_oi, len_cons]
    dsimp only
    omega
  exact h.congr fun x => (SCSt_isort_eq _).symm

/-- Sorted, without repetitions. -/
private def SCSt_srt (l : List ℕ) : List ℕ := l.dedup.insertionSort (· ≤ ·)

private theorem SCSt_srt_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => SCSt_srt (l x) := by
  unfold SCSt_srt
  exact SCSt_isort_polyT (by fun_prop)

private theorem SCSt_srt_pw (l : List ℕ) : (SCSt_srt l).Pairwise (· < ·) := by
  have h1 := List.pairwise_insertionSort (· ≤ ·) l.dedup
  have h2 : (SCSt_srt l).Nodup :=
    (List.perm_insertionSort _ _).nodup_iff.2 (List.nodup_dedup _)
  exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2

private theorem SCSt_mem_srt {l : List ℕ} {a : ℕ} : a ∈ SCSt_srt l ↔ a ∈ l := by
  unfold SCSt_srt
  rw [(List.perm_insertionSort _ _).mem_iff, List.mem_dedup]

private theorem SCSt_sort_eq_srt (s : Finset ℕ) (l : List ℕ) (h : ∀ a, a ∈ s ↔ a ∈ l) :
    s.sort (· ≤ ·) = SCSt_srt l := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ (SCSt_srt_pw l) fun a => ?_
  · exact ((Finset.pairwise_sort s (· ≤ ·)).and (Finset.sort_nodup s _)).imp
      fun h => lt_of_le_of_ne h.1 h.2
  · rw [Finset.mem_sort, SCSt_mem_srt, h]

private theorem SCSt_sort_toFinset (l : List ℕ) : l.toFinset.sort (· ≤ ·) = SCSt_srt l :=
  SCSt_sort_eq_srt _ _ fun _ => List.mem_toFinset

private theorem SCSt_setWt_toFinset (w : ℕ → ℕ) (l : List ℕ) :
    setWt w l.toFinset = (l.dedup.map w).sum := by
  unfold setWt
  rw [← List.toFinset_dedup, List.sum_toFinset _ (List.nodup_dedup l)]

private theorem SCSt_prod_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).prod := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  have h : PolyT fun x => (l x).foldr (fun e c => e * c) 1 :=
    foldr_add (g := fun _ e c => e * c) hl (by fun_prop) (by fun_prop)
      ⟨b, hb, fun x c e he => (len_mul_le e c).trans (by have := hfb x e he; omega)⟩
  exact h.congr fun x => by rw [List.prod_eq_foldr]

private theorem SCSt_desc_eq (E : ℕ) : ∀ m : ℕ,
    ((List.range m).map (E - ·)).prod = E.descFactorial m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, SCSt_desc_eq E m,
      Nat.descFactorial_succ]
    simp [mul_comm]

private theorem SCSt_fact_eq : ∀ m : ℕ, ((List.range m).map (· + 1)).prod = m.factorial
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, SCSt_fact_eq m, Nat.factorial_succ]
    simp [mul_comm]

private theorem SCSt_choose_min (E j : ℕ) : Nat.choose E j = Nat.choose E (min j (E + 1)) := by
  rcases le_or_gt j (E + 1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h.le, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]

/-- `C(E, j)` for unary `E`. -/
private theorem SCSt_choose_polyT {α : Type} [Enc α] {E j : α → ℕ} (hE : Unary E) (hj : PolyT j) :
    PolyT fun x => Nat.choose (E x) (j x) := by
  have hm : Unary fun x => min (j x) (E x + 1) := by
    have h := unary_min_length (q := j) (l := fun x => () :: List.replicate (E x) ()) hj
      (cons' (const ()) hE)
    exact h.congr fun x => by simp
  have hEp : PolyT E := Unary.poly hE
  have hd : PolyT fun x => ((List.range (min (j x) (E x + 1))).map (E x - ·)).prod :=
    SCSt_prod_polyT (map (f := fun x (i : ℕ) => E x - i) (by fun_prop) (range hm))
  have hf : PolyT fun x => ((List.range (min (j x) (E x + 1))).map (· + 1)).prod :=
    SCSt_prod_polyT (map (f := fun _ (i : ℕ) => i + 1) (by fun_prop) (range hm))
  refine (div hd hf).congr fun x => ?_
  rw [SCSt_desc_eq, SCSt_fact_eq, ← Nat.choose_eq_descFactorial_div_factorial,
    ← SCSt_choose_min]

private theorem SCSt_clog_polyT {α : Type} [Enc α] {n : α → ℕ} (hn : PolyT n) :
    PolyT fun x => Nat.clog 2 (n x) := by
  have h : PolyT fun x => Nat.size (n x - 1) := by fun_prop
  refine h.congr fun x => ?_
  have key : ∀ y, Nat.clog 2 (n x) ≤ y ↔ Nat.size (n x - 1) ≤ y := fun y => by
    rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.size_le]
    have := Nat.one_le_two_pow (n := y)
    omega
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

private theorem SCSt_count_sqrt (k n : ℕ) :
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
private theorem SCSt_sqrt1_unary {α : Type} [Enc α] {k : α → ℕ} (hk : Unary k) :
    Unary fun x => Nat.sqrt (k x) + 1 := by
  have h1 : Unary fun x => k x + 1 := Unary.add hk (Unary.const 1)
  have hp : PolyT fun x => ((List.range (k x + 1)).filter fun i => decide (i * i ≤ k x)).length :=
    length (filter (f := fun x (i : ℕ) => decide (i * i ≤ k x))
      (decide_le (by fun_prop) ((Unary.poly hk).comp (g := fun p : α × ℕ => p.1) (by fun_prop)))
      (range h1))
  refine Unary.of_le h1 (hp.congr fun x => ?_) fun x => ?_
  · rw [SCSt_count_sqrt]
    have := Nat.sqrt_le_self (k x)
    omega
  · have := Nat.sqrt_le_self (k x)
    omega

private theorem SCSt_sqrt_unary {α : Type} [Enc α] {k : α → ℕ} (hk : Unary k) :
    Unary fun x => Nat.sqrt (k x) :=
  Unary.of_le hk ((pred (Unary.poly (SCSt_sqrt1_unary hk))).congr fun x => by simp)
    fun x => Nat.sqrt_le_self _

private theorem SCSt_getLastD_polyT {α β : Type} [Enc α] [Enc β] {l : α → List β} {d : α → β}
    (hl : PolyT l) (hd : PolyT d) : PolyT fun x => (l x).getLastD (d x) := by
  refine (show PolyT fun x => (l x).reverse.headD (d x) by fun_prop).congr fun x => ?_
  simp [List.getLastD_eq_getLast?, List.headD_eq_head?_getD, List.head?_reverse]

private theorem SCSt_len_list_le {β : Type} [Enc β] (l : List β) (B : ℕ) (h : ∀ y ∈ l, len y ≤ B) :
    len l ≤ l.length * (B + 2) + 2 := by
  rw [len_list]
  have : (l.map fun a => len a + 2).sum ≤ l.length * (B + 2) := by
    have := List.sum_le_length_nsmul (l.map fun a => len a + 2) (B + 2) (by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      have := h a ha; omega)
    simpa using this
  omega

private theorem SCSt_min_unary {α : Type} [Enc α] {a E : α → ℕ} (ha : PolyT a) (hE : Unary E) :
    Unary fun x => min (a x) (E x) :=
  Unary.of_le hE (min' ha (Unary.poly hE)) fun _ => min_le_right _ _

/-! ## Parameters -/

private theorem SCSt_log_le (n : ℕ) : Nat.log2 n ≤ (Nat.bits n).length := by
  rw [Nat.size_eq_bits_len]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · exact Nat.le_of_lt ((Nat.log2_lt (by omega)).2 (Nat.lt_size_self n))

private theorem SCSt_log_unary {α : Type} [Enc α] {n : α → ℕ} (hn : PolyT n) :
    Unary fun x => Nat.log 2 (n x) :=
  Unary.of_le (Unary.of_length (bits hn)) ((log2' hn).congr fun x => Nat.log2_eq_log_two)
    fun x => by rw [← Nat.log2_eq_log_two]; exact SCSt_log_le _

private theorem SCSt_scL_polyT {α : Type} [Enc α] {n : α → ℕ} (hn : PolyT n) :
    PolyT fun x => scL (n x) := by
  unfold scL
  exact div hn (Unary.poly (SCSt_sqrt1_unary (SCSt_log_unary hn)))

private theorem SCSt_foldl_max_le {f : ℕ → ℕ} {B : ℕ} : ∀ (l : List ℕ) (a : ℕ), a ≤ B →
    (∀ i ∈ l, f i ≤ B) → l.foldl (fun acc i => max acc (f i)) a ≤ B
  | [], _, ha, _ => ha
  | i :: l, a, ha, h => by
    rw [List.foldl_cons]
    exact SCSt_foldl_max_le l _ (max_le ha (h i (by simp))) fun j hj => h j (by simp [hj])

private theorem SCSt_getD_len_le (L : List (List ℕ)) (i : ℕ) :
    (L.getD i []).length ≤ L.flatten.length := by
  rw [List.length_flatten]
  rcases lt_or_ge i L.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem h, rfl⟩)
  · rw [List.getD_eq_default _ _ h]; simp

private theorem SCSt_card_setOf_le (t : SCT) (i : ℕ) :
    ((toSC t).setOf i).card ≤ t.2.2.1.flatten.length :=
  (List.toFinset_card_le _).trans (SCSt_getD_len_le _ _)

private theorem SCSt_foldl_max_eq {f : ℕ → ℕ} (l : List ℕ) (a : ℕ) :
    l.foldl (fun acc i => max acc (f i)) a = (l.map f).foldl max a := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => simp [ih]

private theorem SCSt_scK_polyT : PolyT fun t : SCT => scK (toSC t) := by
  have hm : PolyT fun t : SCT => (List.range t.2.2.1.length).map
      fun i => (t.2.2.1.getD i []).dedup.length :=
    map (f := fun (t : SCT) (i : ℕ) => (t.2.2.1.getD i []).dedup.length) (by fun_prop)
      (range (Unary.of_length (by fun_prop)))
  have h : PolyT fun t : SCT => ((List.range t.2.2.1.length).map
      fun i => (t.2.2.1.getD i []).dedup.length).foldl max 0 := by
    obtain ⟨b, hb, -, hbl⟩ := len_bound hm
    refine foldl_add (g := fun _ c e => max c e) hm (by fun_prop) (by fun_prop)
      ⟨b, hb, fun x c e he => ?_⟩
    have := (len_le_of_mem he).trans (hbl x)
    rcases le_total c e with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  refine (max' (const 1) h).congr fun t => ?_
  simp only [scK, SCSt_foldl_max_eq, SCInst.setOf, SCInst.m, List.card_toFinset]
  rfl

private theorem SCSt_scK_le (t : SCT) : scK (toSC t) ≤ t.2.2.1.flatten.length + 1 := by
  unfold scK
  refine max_le (by omega) (SCSt_foldl_max_le _ _ (Nat.zero_le _) fun i _ => ?_)
  exact (SCSt_card_setOf_le t i).trans (by omega)

private theorem SCSt_scK_unary : Unary fun t : SCT => scK (toSC t) :=
  Unary.of_le (Unary.add (Unary.of_length (by fun_prop)) (Unary.const 1)) SCSt_scK_polyT
    SCSt_scK_le

/-! ## Tables -/

private theorem SCSt_map_getD_range {β : Type} (l : List β) (d : β) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem]

private theorem SCSt_addL_eq : ∀ l l' : List ℤ,
    addL l l' = (List.range (max l.length l'.length)).map fun i => l.getD i 0 + l'.getD i 0
  | [], l => by simpa [addL] using (SCSt_map_getD_range l 0).symm
  | a :: l, [] => by
    have := SCSt_map_getD_range (a :: l) 0
    simp only [addL, List.length_cons, List.length_nil, List.getD_nil, add_zero]
    rw [show max (l.length + 1) 0 = (a :: l).length by simp]
    exact this.symm
  | a :: l, b :: l' => by
    rw [addL, SCSt_addL_eq l l']
    simp only [List.length_cons, Nat.add_max_add_right]
    rw [List.range_succ_eq_map]
    simp [Function.comp_def]

private theorem SCSt_addL_nil (l : List ℤ) : addL l [] = l := by cases l <;> rfl

private theorem SCSt_addT_eq : ∀ T T' : List (List ℤ),
    addT T T' = (List.range (max T.length T'.length)).map fun i => addL (T.getD i []) (T'.getD i [])
  | [], T => by
    simp only [addT, List.length_nil, Nat.zero_max, List.getD_nil]
    simpa [addL] using (SCSt_map_getD_range T []).symm
  | a :: T, [] => by
    have := SCSt_map_getD_range (a :: T) []
    simp only [addT, List.length_cons, List.length_nil, List.getD_nil, SCSt_addL_nil]
    rw [show max (T.length + 1) 0 = (a :: T).length by simp]
    exact this.symm
  | a :: T, b :: T' => by
    rw [addT, SCSt_addT_eq T T']
    simp only [List.length_cons, Nat.add_max_add_right]
    rw [List.range_succ_eq_map]
    simp [Function.comp_def]

private theorem SCSt_max_unary {α : Type} [Enc α] {a b : α → ℕ} (ha : Unary a) (hb : Unary b) :
    Unary fun x => max (a x) (b x) :=
  Unary.of_le (Unary.add ha hb) (max' (Unary.poly ha) (Unary.poly hb)) fun x => by omega

private theorem SCSt_addL_polyT {α : Type} [Enc α] {l l' : α → List ℤ} (hl : PolyT l)
    (hl' : PolyT l') : PolyT fun x => addL (l x) (l' x) := by
  have hr := range (SCSt_max_unary (Unary.of_length hl) (Unary.of_length hl'))
  exact (map (f := fun x (i : ℕ) => (l x).getD i 0 + (l' x).getD i 0) (by fun_prop) hr).congr
    fun x => (SCSt_addL_eq _ _).symm

private theorem SCSt_addT_polyT {α : Type} [Enc α] {T T' : α → List (List ℤ)} (hT : PolyT T)
    (hT' : PolyT T') : PolyT fun x => addT (T x) (T' x) := by
  have hr := range (SCSt_max_unary (Unary.of_length hT) (Unary.of_length hT'))
  have hf : PolyT fun p : α × ℕ => addL ((T p.1).getD p.2 []) ((T' p.1).getD p.2 []) :=
    SCSt_addL_polyT (by fun_prop) (by fun_prop)
  exact (map (f := fun x (i : ℕ) => addL ((T x).getD i []) ((T' x).getD i [])) hf hr).congr
    fun x => (SCSt_addT_eq _ _).symm

/-! ## `pyTab` -/

/-- One factor of `pyTab`. -/
private def SCSt_pyStep (w : ℕ → ℕ) (R A : ℕ) (T : List (List ℕ)) (j : ℕ) : List (List ℕ) :=
  (List.range (R + 1)).map fun r => (List.range (A + 1)).map fun a =>
    (T.getD r []).getD a 0 + (if 1 ≤ r ∧ w j ≤ a then (T.getD (r - 1) []).getD (a - w j) 0 else 0)

/-- The initial table of `pyTab`. -/
private def SCSt_pyInit (R A : ℕ) : List (List ℕ) :=
  (List.range (R + 1)).map fun r => (List.range (A + 1)).map fun a => if r = 0 ∧ a = 0 then 1 else 0

private theorem SCSt_pyTab_eq (w : ℕ → ℕ) (R A : ℕ) (js : List ℕ) :
    pyTab w R A js = js.foldl (SCSt_pyStep w R A) (SCSt_pyInit R A) := rfl

private theorem SCSt_getD2_le {T : List (List ℕ)} {B : ℕ} (h : ∀ row ∈ T, ∀ v ∈ row, v ≤ B)
    (r a : ℕ) : (T.getD r []).getD a 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  cases h1 : T[r]? with
  | none => simp
  | some row =>
    simp only [Option.getD_some]
    cases h2 : row[a]? with
    | none => simp
    | some v =>
      simp only [Option.getD_some]
      exact h row (List.mem_of_getElem? h1) v (List.mem_of_getElem? h2)

private theorem SCSt_pyStep_le {w : ℕ → ℕ} {R A : ℕ} {T : List (List ℕ)} {B : ℕ}
    (h : ∀ row ∈ T, ∀ v ∈ row, v ≤ B) (j : ℕ) :
    ∀ row ∈ SCSt_pyStep w R A T j, ∀ v ∈ row, v ≤ 2 * B := by
  intro row hrow v hv
  simp only [SCSt_pyStep, List.mem_map, List.mem_range] at hrow
  obtain ⟨r, -, rfl⟩ := hrow
  simp only [List.mem_map, List.mem_range] at hv
  obtain ⟨a, -, rfl⟩ := hv
  have h1 := SCSt_getD2_le h r a
  have h2 := SCSt_getD2_le h (r - 1) (a - w j)
  split_ifs <;> omega

private theorem SCSt_pyFold_le (w : ℕ → ℕ) (R A : ℕ) : ∀ (js : List ℕ) (T : List (List ℕ)) (B : ℕ),
    (∀ row ∈ T, ∀ v ∈ row, v ≤ B) →
    ∀ row ∈ js.foldl (SCSt_pyStep w R A) T, ∀ v ∈ row, v ≤ 2 ^ js.length * B
  | [], T, B, h => by simpa using h
  | j :: js, T, B, h => by
    rw [List.foldl_cons]
    have := SCSt_pyFold_le w R A js _ (2 * B) (SCSt_pyStep_le (w := w) (R := R) (A := A) h j)
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using this

private theorem SCSt_pyInit_le (R A : ℕ) : ∀ row ∈ SCSt_pyInit R A, ∀ v ∈ row, v ≤ 1 := by
  intro row hrow v hv
  simp only [SCSt_pyInit, List.mem_map, List.mem_range] at hrow
  obtain ⟨r, -, rfl⟩ := hrow
  simp only [List.mem_map, List.mem_range] at hv
  obtain ⟨a, -, rfl⟩ := hv
  split_ifs <;> omega

/-- The shape of the tables. -/
private def SCSt_shape (R A : ℕ) (T : List (List ℕ)) : Prop :=
  T.length = R + 1 ∧ ∀ row ∈ T, row.length = A + 1

private theorem SCSt_pyFold_shape (w : ℕ → ℕ) (R A : ℕ) : ∀ (js : List ℕ) (T : List (List ℕ)),
    SCSt_shape R A T → SCSt_shape R A (js.foldl (SCSt_pyStep w R A) T)
  | [], T, h => h
  | j :: js, T, _ => by
    rw [List.foldl_cons]
    refine SCSt_pyFold_shape w R A js _ ⟨by simp [SCSt_pyStep], fun row hrow => ?_⟩
    simp only [SCSt_pyStep, List.mem_map, List.mem_range] at hrow
    obtain ⟨r, -, rfl⟩ := hrow
    simp

private theorem SCSt_pyInit_shape (R A : ℕ) : SCSt_shape R A (SCSt_pyInit R A) := by
  refine ⟨by simp [SCSt_pyInit], fun row hrow => ?_⟩
  simp only [SCSt_pyInit, List.mem_map, List.mem_range] at hrow
  obtain ⟨r, -, rfl⟩ := hrow
  simp

private theorem SCSt_len_tab_le {R A B : ℕ} {T : List (List ℕ)} (hs : SCSt_shape R A T)
    (hb : ∀ row ∈ T, ∀ v ∈ row, v ≤ B) :
    len T ≤ (R + 1) * ((A + 1) * (len B + 2) + 2 + 2) + 2 := by
  have h := SCSt_len_list_le T ((A + 1) * (len B + 2) + 2) fun row hrow => by
    have := SCSt_len_list_le row (len B) fun v hv => len_nat_mono (hb row hrow v hv)
    rw [hs.2 row hrow] at this
    exact this
  rw [hs.1] at h
  exact h

private theorem SCSt_unary_le {α : Type} [Enc α] {R : α → ℕ} (hR : Unary R) :
    ∃ t, PB t ∧ Monotone t ∧ ∀ x, R x ≤ t (len x) := by
  obtain ⟨t, ht, htm, hl⟩ := len_bound hR
  exact ⟨t, ht, htm, fun x => by have := hl x; rw [len_units] at this; simp at this; omega⟩

private theorem SCSt_pyTab_polyT {α : Type} [Enc α] {w : α → ℕ → ℕ} {R A : α → ℕ}
    {js : α → List ℕ} (hw : PolyT fun p : α × ℕ => w p.1 p.2) (hR : Unary R) (hA : Unary A)
    (hjs : PolyT js) : PolyT fun x => pyTab (w x) (R x) (A x) (js x) := by
  have hRp := Unary.poly hR
  have hAp := Unary.poly hA
  have hR1 : PolyT fun p : α × List (List ℕ) × ℕ => List.range (R p.1 + 1) :=
    range (Unary.add (hR.comp (h := fun p : α × List (List ℕ) × ℕ => p.1) (by fun_prop))
      (Unary.const 1))
  have hA1 : PolyT fun p : (α × List (List ℕ) × ℕ) × ℕ => List.range (A p.1.1 + 1) :=
    range (Unary.add (hA.comp (h := fun p : (α × List (List ℕ) × ℕ) × ℕ => p.1.1) (by fun_prop))
      (Unary.const 1))
  have hw2 : PolyT fun q : ((α × List (List ℕ) × ℕ) × ℕ) × ℕ => w q.1.1.1 q.1.1.2.2 :=
    hw.comp (g := fun q : ((α × List (List ℕ) × ℕ) × ℕ) × ℕ => (q.1.1.1, q.1.1.2.2)) (by fun_prop)
  have hst : PolyT fun p : α × List (List ℕ) × ℕ => SCSt_pyStep (w p.1) (R p.1) (A p.1) p.2.1 p.2.2 := by
    unfold SCSt_pyStep
    fun_prop
  have hR0 : PolyT fun x : α => List.range (R x + 1) :=
    range (Unary.add hR (Unary.const 1))
  have hA0 : PolyT fun p : α × ℕ => List.range (A p.1 + 1) :=
    range (Unary.add (hA.comp (h := fun p : α × ℕ => p.1) (by fun_prop)) (Unary.const 1))
  have hin : PolyT fun x : α => SCSt_pyInit (R x) (A x) := by
    unfold SCSt_pyInit
    fun_prop
  obtain ⟨tR, htR, htRm, hRl⟩ := SCSt_unary_le hR
  obtain ⟨tA, htA, htAm, hAl⟩ := SCSt_unary_le hA
  obtain ⟨tj, htj, htjm, hjl⟩ := len_bound hjs
  refine (foldl (l := js) (a := fun x => SCSt_pyInit (R x) (A x))
    (g := fun x => SCSt_pyStep (w x) (R x) (A x)) hjs hin hst
    ⟨fun n => (tR n + 1) * ((tA n + 1) * (3 * (tj n + 1) + 2 + 2) + 2 + 2) + 2,
      ((htR.add (PB.const 1)).mul (((htA.add (PB.const 1)).mul
        (((PB.const 3).mul (htj.add (PB.const 1))).add (PB.const 4))).add (PB.const 4))).add
        (PB.const 2), fun x k => ?_⟩).congr fun x => (SCSt_pyTab_eq _ _ _ _).symm
  have hs := SCSt_pyFold_shape (w x) (R x) (A x) ((js x).take k) _ (SCSt_pyInit_shape _ _)
  have hb := SCSt_pyFold_le (w x) (R x) (A x) ((js x).take k) _ 1 (SCSt_pyInit_le (R x) (A x))
  have h1 := SCSt_len_tab_le (R := R x) (A := A x) hs hb
  have hk : ((js x).take k).length ≤ tj (len x) :=
    (show ((js x).take k).length ≤ (js x).length by rw [List.length_take]; exact min_le_right _ _).trans
      ((length_le_len _).trans (hjl x))
  have h2 : len (2 ^ ((js x).take k).length * 1) ≤ 3 * (tj (len x) + 1) + 2 := by
    rw [mul_one, len_nat, Nat.size_pow]; omega
  have h3 := hRl x
  have h4 := hAl x
  dsimp only
  refine h1.trans ?_
  have e1 : (A x + 1) * (len (2 ^ ((js x).take k).length * 1) + 2) ≤
      (tA (len x) + 1) * (3 * (tj (len x) + 1) + 2 + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e2 := Nat.mul_le_mul (show R x + 1 ≤ tR (len x) + 1 by omega)
    (show (A x + 1) * (len (2 ^ ((js x).take k).length * 1) + 2) + 2 + 2 ≤
      (tA (len x) + 1) * (3 * (tj (len x) + 1) + 2 + 2) + 2 + 2 by omega)
  omega

/-! ## The oracle data, with lists -/

private theorem SCSt_sort_eq_pw (s : Finset ℕ) (l : List ℕ) (hl : l.Pairwise (· < ·))
    (h : ∀ a, a ∈ s ↔ a ∈ l) : s.sort (· ≤ ·) = l := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ hl fun a => ?_
  · exact ((Finset.pairwise_sort s (· ≤ ·)).and (Finset.sort_nodup s _)).imp
      fun h => lt_of_le_of_ne h.1 h.2
  · rw [Finset.mem_sort, h]

section MemL

variable (q : SCC × List ℕ)

/-- The sets. -/
private abbrev SCSt_F : List (List ℕ) := q.1.1.2.2.1

/-- The weights. -/
private abbrev SCSt_wt (i : ℕ) : ℕ := q.1.1.2.2.2.getD i 0

/-- `S`, sorted. -/
private def SCSt_SL : List ℕ := SCSt_srt q.2

/-- `X`, sorted. -/
private def SCSt_XL : List ℕ := SCSt_srt (q.2.flatMap fun i => (SCSt_F q).getD i [])

/-- `J`, sorted. -/
private def SCSt_JL : List ℕ :=
  (List.range (SCSt_F q).length).filter fun j => ((SCSt_F q).getD j []).all fun u => (SCSt_XL q).contains u

/-- `wt(S)`. -/
private def SCSt_w : ℕ := ((SCSt_SL q).map (SCSt_wt q)).sum

/-- `S ∩ [0, i)`. -/
private def SCSt_PL (i : ℕ) : List ℕ := (SCSt_SL q).filter fun j => decide (j < i)

/-- `Y_i`. -/
private def SCSt_YL (i : ℕ) : List ℕ :=
  (SCSt_XL q).filter fun u => !((i :: SCSt_PL q i).any fun j => ((SCSt_F q).getD j []).contains u)

/-- The test of case (c). -/
private def SCSt_cTest (i : ℕ) : Bool :=
  !(SCSt_SL q).contains i && decide ((SCSt_PL q i).length + 1 ≤ (SCSt_SL q).length) &&
    decide (((SCSt_PL q i).map (SCSt_wt q)).sum + SCSt_wt q i ≤ SCSt_w q)

/-- The case-(c) list, with lists for sets. -/
private def SCSt_csL : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) :=
  ((SCSt_JL q).filter (SCSt_cTest q)).map fun i =>
    (i, (SCSt_JL q).filter (fun j => decide (i < j)), SCSt_YL q i,
      (SCSt_SL q).length - (SCSt_PL q i).length - 1,
      SCSt_w q - ((SCSt_PL q i).map (SCSt_wt q)).sum - SCSt_wt q i)

end MemL

private theorem SCSt_mem_SL {q : SCC × List ℕ} {a : ℕ} : a ∈ SCSt_SL q ↔ a ∈ (memData q).S := by
  simp [SCSt_SL, SCSt_mem_srt, memData]

private theorem SCSt_mem_union {q : SCC × List ℕ} {u : ℕ} :
    u ∈ SC.unionOf (toSC q.1.1) q.2.toFinset ↔ u ∈ q.2.flatMap fun i => (SCSt_F q).getD i [] := by
  simp [SC.unionOf, SCInst.setOf, toSC, List.mem_flatMap]

private theorem SCSt_X_eq (q : SCC × List ℕ) : (memData q).X = SCSt_XL q := by
  simp only [memData, SCSt_XL, sortL]
  exact SCSt_sort_eq_srt _ _ fun _ => SCSt_mem_union

private theorem SCSt_mem_XL {q : SCC × List ℕ} {u : ℕ} :
    u ∈ SCSt_XL q ↔ u ∈ SC.unionOf (toSC q.1.1) q.2.toFinset := by
  rw [SCSt_XL, SCSt_mem_srt, SCSt_mem_union]

private theorem SCSt_JL_pw (q : SCC × List ℕ) : (SCSt_JL q).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private theorem SCSt_mem_JL {q : SCC × List ℕ} {j : ℕ} : j ∈ SCSt_JL q ↔ j ∈ (memData q).J := by
  simp only [SCSt_JL, memData, List.mem_filter, List.mem_range, Finset.mem_filter,
    Finset.mem_range, List.all_eq_true, List.contains_iff_mem, SCSt_mem_XL]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun u hu => h2 u ?_⟩
    simpa [SCInst.setOf, toSC] using hu
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun u hu => h2 ?_⟩
    simpa [SCInst.setOf, toSC] using hu

private theorem SCSt_J_eq (q : SCC × List ℕ) : (memData q).J = (SCSt_JL q).toFinset := by
  ext j; rw [List.mem_toFinset, SCSt_mem_JL]

private theorem SCSt_sortJ (q : SCC × List ℕ) : sortL (memData q).J = SCSt_JL q :=
  SCSt_sort_eq_pw _ _ (SCSt_JL_pw q) fun _ => SCSt_mem_JL.symm

private theorem SCSt_SL_nodup (q : SCC × List ℕ) : (SCSt_SL q).Nodup :=
  (SCSt_srt_pw _).imp (fun h => ne_of_lt h) |>.nodup

private theorem SCSt_S_eq (q : SCC × List ℕ) : (memData q).S = (SCSt_SL q).toFinset := by
  ext a; rw [List.mem_toFinset, SCSt_mem_SL]

private theorem SCSt_card_S (q : SCC × List ℕ) : (memData q).S.card = (SCSt_SL q).length := by
  rw [SCSt_S_eq, List.card_toFinset, (SCSt_SL_nodup q).dedup]

private theorem SCSt_setWt_nodup (w : ℕ → ℕ) {l : List ℕ} (hl : l.Nodup) :
    setWt w l.toFinset = (l.map w).sum := by
  rw [SCSt_setWt_toFinset, hl.dedup]

private theorem SCSt_w_eq (q : SCC × List ℕ) : (memData q).w = SCSt_w q := by
  have : (memData q).w = setWt (toSC q.1.1).wtOf (memData q).S := rfl
  rw [this, SCSt_S_eq, SCSt_setWt_nodup _ (SCSt_SL_nodup q)]
  rfl

private theorem SCSt_P_eq (q : SCC × List ℕ) (i : ℕ) :
    (memData q).S.filter (· < i) = (SCSt_PL q i).toFinset := by
  ext a; simp [SCSt_PL, SCSt_mem_SL]

private theorem SCSt_PL_nodup (q : SCC × List ℕ) (i : ℕ) : (SCSt_PL q i).Nodup :=
  (SCSt_SL_nodup q).filter _

private theorem SCSt_cs_eq (q : SCC × List ℕ) : (memData q).cs =
    (SCSt_csL q).map fun c => (c.1, c.2.1.toFinset, c.2.2.1.toFinset, c.2.2.2) := by
  have e : (memData q).cs = ((sortL (memData q).J).filter fun i => decide (i ∉ (memData q).S ∧
      ((memData q).S.filter (· < i)).card + 1 ≤ (memData q).S.card ∧
      setWt (toSC q.1.1).wtOf ((memData q).S.filter (· < i)) + (toSC q.1.1).wtOf i ≤
        (memData q).w)).map fun i =>
      (i, (memData q).J.filter (i < ·), SC.unionOf (toSC q.1.1) q.2.toFinset \
        SC.unionOf (toSC q.1.1) (insert i ((memData q).S.filter (· < i))),
        (memData q).S.card - ((memData q).S.filter (· < i)).card - 1,
        (memData q).w - setWt (toSC q.1.1).wtOf ((memData q).S.filter (· < i)) -
          (toSC q.1.1).wtOf i) := rfl
  rw [e, SCSt_sortJ, SCSt_csL, List.map_map]
  have hP : ∀ i, ((memData q).S.filter (· < i)).card = (SCSt_PL q i).length := fun i => by
    rw [SCSt_P_eq, List.card_toFinset, (SCSt_PL_nodup q i).dedup]
  have hPw : ∀ i, setWt (toSC q.1.1).wtOf ((memData q).S.filter (· < i)) =
      ((SCSt_PL q i).map (SCSt_wt q)).sum := fun i => by
    rw [SCSt_P_eq, SCSt_setWt_nodup _ (SCSt_PL_nodup q i)]; rfl
  have hwt : ∀ i, (toSC q.1.1).wtOf i = SCSt_wt q i := fun _ => rfl
  rw [List.filter_congr (q := SCSt_cTest q) fun i _ => by
    have hm : (SCSt_SL q).contains i = decide (i ∈ (memData q).S) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, SCSt_mem_SL, decide_eq_true_iff]
    simp only [SCSt_cTest, hm, hP, hPw, SCSt_card_S, SCSt_w_eq, hwt]
    by_cases h1 : i ∈ (memData q).S <;> simp [h1]]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, hP, hPw, SCSt_card_S, SCSt_w_eq, hwt, Prod.mk.injEq, true_and,
    and_true]
  refine ⟨?_, ?_⟩
  · ext j; simp [SCSt_J_eq]
  · ext u
    simp only [Finset.mem_sdiff, List.mem_toFinset, SCSt_YL, List.mem_filter, ← SCSt_mem_XL,
      Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem]
    simp only [SC.unionOf, Finset.mem_biUnion, Finset.mem_insert, SCSt_P_eq, List.mem_toFinset,
      SCInst.setOf, toSC, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj hu => h2 ⟨j, hj, hu⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun ⟨j, hj, hu⟩ => h2 j hj hu⟩

/-! ## The term of the oracle -/

/-- The `z`-th subset of `X`, as a list. -/
private def SCSt_ZL (X : List ℕ) (z : ℕ) : List ℕ :=
  ((List.range X.length).filter fun i => z.testBit i).map fun i => X.getD i 0

/-- The indices of `JJ` whose sets avoid `ZL`. -/
private def SCSt_av (F : List (List ℕ)) (ZL JJ : List ℕ) : List ℕ :=
  JJ.filter fun j => (F.getD j []).all fun u => !ZL.contains u

/-- The sign `(-1)^{|Z|}`. -/
private def SCSt_sg (ZL : List ℕ) : ℤ := if ZL.dedup.length % 2 = 0 then 1 else -1

private theorem SCSt_Z_eq (X : List ℕ) (z : ℕ) : subsetOfBits X z = (SCSt_ZL X z).toFinset := by
  ext u; simp [subsetOfBits, SCSt_ZL]

private theorem SCSt_sg_eq (ZL : List ℕ) : (-1 : ℤ) ^ ZL.toFinset.card = SCSt_sg ZL := by
  rw [List.card_toFinset, SCSt_sg, neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one ZL.dedup.length with h | h <;> simp [h]

private theorem SCSt_av_eq (t : SCT) (ZL LJ : List ℕ) (hLJ : LJ.Pairwise (· < ·)) :
    sortL (LJ.toFinset.filter fun j => Disjoint ((toSC t).setOf j) ZL.toFinset) =
      SCSt_av t.2.2.1 ZL LJ := by
  refine SCSt_sort_eq_pw _ _ (hLJ.filter _) fun j => ?_
  simp only [Finset.mem_filter, List.mem_toFinset, SCSt_av, List.mem_filter, List.all_eq_true,
    Bool.not_eq_true', SCInst.setOf, toSC, Finset.disjoint_left]
  simp

/-- `memTerm`, with lists for sets and clamped table sizes. -/
private def SCSt_termL (q : (SCC × List ℕ) × ℕ) : List (List ℤ) × List ℤ :=
  (((pyTab (SCSt_wt q.1) (SCSt_F q.1).length (padCut q.1.1.2 ((SCSt_F q.1).length * q.1.1.1.2.1))
      (SCSt_av (SCSt_F q.1) (SCSt_ZL (SCSt_XL q.1) q.2) (SCSt_JL q.1))).map fun row =>
        row.map fun v => SCSt_sg (SCSt_ZL (SCSt_XL q.1) q.2) * (v : ℤ)),
    (SCSt_csL q.1).map fun c =>
      if ((SCSt_ZL (SCSt_XL q.1) q.2).all fun u => c.2.2.1.contains u) &&
          decide (c.2.2.2.2 ≤ padCut q.1.1.2 ((SCSt_F q.1).length * q.1.1.1.2.1)) then
        SCSt_sg (SCSt_ZL (SCSt_XL q.1) q.2) * (((pyTab (SCSt_wt q.1)
          (min c.2.2.2.1 (SCSt_SL q.1).length)
          (min c.2.2.2.2 (padCut q.1.1.2 ((SCSt_F q.1).length * q.1.1.1.2.1)))
          (SCSt_av (SCSt_F q.1) (SCSt_ZL (SCSt_XL q.1) q.2) c.2.1)).getD c.2.2.2.1 []).getD
            c.2.2.2.2 0 : ℤ)
      else 0)

private theorem SCSt_csL_r_le {q : SCC × List ℕ} {c : ℕ × List ℕ × List ℕ × ℕ × ℕ}
    (hc : c ∈ SCSt_csL q) : c.2.2.2.1 ≤ (SCSt_SL q).length := by
  simp only [SCSt_csL, List.mem_map] at hc
  obtain ⟨i, -, rfl⟩ := hc
  dsimp only; omega

private theorem SCSt_csL_J_pw {q : SCC × List ℕ} {c : ℕ × List ℕ × List ℕ × ℕ × ℕ}
    (hc : c ∈ SCSt_csL q) : c.2.1.Pairwise (· < ·) := by
  simp only [SCSt_csL, List.mem_map] at hc
  obtain ⟨i, -, rfl⟩ := hc
  exact (SCSt_JL_pw q).filter _

private theorem SCSt_term_eq (q : (SCC × List ℕ) × ℕ) : memTerm q = SCSt_termL q := by
  have hZ := SCSt_Z_eq (SCSt_XL q.1) q.2
  have e1 : memTerm q = (((pyTab (toSC q.1.1.1).wtOf (toSC q.1.1.1).m (memData q.1).A
      (sortL ((memData q.1).J.filter fun j => Disjoint ((toSC q.1.1.1).setOf j)
        (subsetOfBits (memData q.1).X q.2)))).map fun row => row.map fun v =>
          (-1 : ℤ) ^ (subsetOfBits (memData q.1).X q.2).card * (v : ℤ)),
      (memData q.1).cs.map fun c => if subsetOfBits (memData q.1).X q.2 ⊆ c.2.2.1 ∧
          c.2.2.2.2 ≤ (memData q.1).A then
        (-1 : ℤ) ^ (subsetOfBits (memData q.1).X q.2).card *
          (((pyTab (toSC q.1.1.1).wtOf c.2.2.2.1 c.2.2.2.2
          (sortL (c.2.1.filter fun j => Disjoint ((toSC q.1.1.1).setOf j)
            (subsetOfBits (memData q.1).X q.2)))).getD c.2.2.2.1 []).getD c.2.2.2.2 0 : ℤ)
        else 0) := rfl
  rw [e1, SCSt_X_eq, hZ, SCSt_sg_eq, SCSt_J_eq, SCSt_av_eq _ _ _ (SCSt_JL_pw _), SCSt_cs_eq, List.map_map,
    SCSt_termL]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  simp only [Function.comp_apply]
  rw [SCSt_av_eq _ _ _ (SCSt_csL_J_pw hc)]
  have hr := SCSt_csL_r_le hc
  have hsub : ((SCSt_ZL (SCSt_XL q.1) q.2).toFinset ⊆ c.2.2.1.toFinset) ↔
      ((SCSt_ZL (SCSt_XL q.1) q.2).all fun u => c.2.2.1.contains u) = true := by
    simp [Finset.subset_iff]
  split_ifs with hA hB hB
  · rw [min_eq_left hr, min_eq_left (show c.2.2.2.2 ≤ padCut q.1.1.2
      ((SCSt_F q.1).length * q.1.1.1.2.1) from hA.2)]
    rfl
  · exact absurd (by simp only [hsub.1 hA.1, Bool.true_and]; exact decide_eq_true hA.2) hB
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
    exact absurd ⟨hsub.2 hB.1, hB.2⟩ hA
  · rfl

private theorem SCSt_XL_polyT : PolyT SCSt_XL := by
  unfold SCSt_XL
  exact SCSt_srt_polyT (by fun_prop)

private theorem SCSt_SL_polyT : PolyT SCSt_SL := by
  unfold SCSt_SL
  exact SCSt_srt_polyT (by fun_prop)

private theorem SCSt_JL_polyT : PolyT SCSt_JL := by
  have hX : PolyT fun p : (SCC × List ℕ) × ℕ => SCSt_XL p.1 :=
    SCSt_XL_polyT.comp (g := fun p : (SCC × List ℕ) × ℕ => p.1) (by fun_prop)
  have hX2 : PolyT fun p : ((SCC × List ℕ) × ℕ) × ℕ => SCSt_XL p.1.1 :=
    SCSt_XL_polyT.comp (g := fun p : ((SCC × List ℕ) × ℕ) × ℕ => p.1.1) (by fun_prop)
  have hr : PolyT fun q : SCC × List ℕ => List.range (SCSt_F q).length :=
    range (Unary.of_length (by fun_prop))
  unfold SCSt_JL
  fun_prop

private theorem SCSt_w_polyT : PolyT SCSt_w := by
  have := SCSt_SL_polyT
  unfold SCSt_w SCSt_wt
  fun_prop

private theorem SCSt_PL_polyT : PolyT fun p : (SCC × List ℕ) × ℕ => SCSt_PL p.1 p.2 := by
  have hS : PolyT fun p : (SCC × List ℕ) × ℕ => SCSt_SL p.1 :=
    SCSt_SL_polyT.comp (g := fun p : (SCC × List ℕ) × ℕ => p.1) (by fun_prop)
  unfold SCSt_PL
  fun_prop

private theorem SCSt_YL_polyT : PolyT fun p : (SCC × List ℕ) × ℕ => SCSt_YL p.1 p.2 := by
  have hX : PolyT fun p : (SCC × List ℕ) × ℕ => SCSt_XL p.1 :=
    SCSt_XL_polyT.comp (g := fun p : (SCC × List ℕ) × ℕ => p.1) (by fun_prop)
  have hP : PolyT fun p : ((SCC × List ℕ) × ℕ) × ℕ => SCSt_PL p.1.1 p.1.2 :=
    SCSt_PL_polyT.comp (g := fun p : ((SCC × List ℕ) × ℕ) × ℕ => p.1) (by fun_prop)
  unfold SCSt_YL
  fun_prop

private theorem SCSt_cTest_polyT : PolyT fun p : (SCC × List ℕ) × ℕ => SCSt_cTest p.1 p.2 := by
  have hS : PolyT fun p : (SCC × List ℕ) × ℕ => SCSt_SL p.1 :=
    SCSt_SL_polyT.comp (g := fun p : (SCC × List ℕ) × ℕ => p.1) (by fun_prop)
  have hw : PolyT fun p : (SCC × List ℕ) × ℕ => SCSt_w p.1 :=
    SCSt_w_polyT.comp (g := fun p : (SCC × List ℕ) × ℕ => p.1) (by fun_prop)
  have hP := SCSt_PL_polyT
  unfold SCSt_cTest SCSt_wt
  fun_prop

private theorem SCSt_csL_polyT : PolyT SCSt_csL := by
  have hJ := SCSt_JL_polyT
  have hJ2 : PolyT fun p : (SCC × List ℕ) × ℕ => SCSt_JL p.1 :=
    SCSt_JL_polyT.comp (g := fun p : (SCC × List ℕ) × ℕ => p.1) (by fun_prop)
  have hS : PolyT fun p : (SCC × List ℕ) × ℕ => SCSt_SL p.1 :=
    SCSt_SL_polyT.comp (g := fun p : (SCC × List ℕ) × ℕ => p.1) (by fun_prop)
  have hw : PolyT fun p : (SCC × List ℕ) × ℕ => SCSt_w p.1 :=
    SCSt_w_polyT.comp (g := fun p : (SCC × List ℕ) × ℕ => p.1) (by fun_prop)
  have hP := SCSt_PL_polyT
  have hY := SCSt_YL_polyT
  have hT := SCSt_cTest_polyT
  have hsum : PolyT fun p : (SCC × List ℕ) × ℕ => ((SCSt_PL p.1 p.2).map (SCSt_wt p.1)).sum := by
    unfold SCSt_wt; fun_prop
  have hr : PolyT fun p : (SCC × List ℕ) × ℕ => (SCSt_SL p.1).length - (SCSt_PL p.1 p.2).length - 1 :=
    sub (sub (length hS) (length hP)) (const 1)
  have ha : PolyT fun p : (SCC × List ℕ) × ℕ =>
      SCSt_w p.1 - ((SCSt_PL p.1 p.2).map (SCSt_wt p.1)).sum - SCSt_wt p.1 p.2 :=
    sub (sub hw hsum) (by unfold SCSt_wt; fun_prop)
  have hf : PolyT fun p : (SCC × List ℕ) × ℕ => (p.2, (SCSt_JL p.1).filter (fun j => decide (p.2 < j)),
      SCSt_YL p.1 p.2, (SCSt_SL p.1).length - (SCSt_PL p.1 p.2).length - 1,
      SCSt_w p.1 - ((SCSt_PL p.1 p.2).map (SCSt_wt p.1)).sum - SCSt_wt p.1 p.2) :=
    prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk hY (prodMk hr ha)))
  unfold SCSt_csL
  exact map hf (filter hT hJ)

private theorem SCSt_ZL_polyT : PolyT fun p : List ℕ × ℕ => SCSt_ZL p.1 p.2 := by
  have hr : PolyT fun p : List ℕ × ℕ => List.range p.1.length := range (Unary.of_length (by fun_prop))
  unfold SCSt_ZL
  fun_prop

private theorem SCSt_av_polyT :
    PolyT fun p : List (List ℕ) × List ℕ × List ℕ => SCSt_av p.1 p.2.1 p.2.2 := by
  unfold SCSt_av
  fun_prop

private theorem SCSt_sg_polyT : PolyT SCSt_sg := by
  unfold SCSt_sg
  fun_prop

private theorem SCSt_cast_eq (l : List ℕ) : (do let a ← l; pure (a : ℤ)) = l.map fun a : ℕ => (a : ℤ) := by
  simp only [List.bind_eq_flatMap, List.pure_def]
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- One case-(c) entry of `SCSt_termL`. -/
private def SCSt_cEnt (q : (SCC × List ℕ) × ℕ) (c : ℕ × List ℕ × List ℕ × ℕ × ℕ) : ℤ :=
  if ((SCSt_ZL (SCSt_XL q.1) q.2).all fun u => c.2.2.1.contains u) &&
      decide (c.2.2.2.2 ≤ padCut q.1.1.2 ((SCSt_F q.1).length * q.1.1.1.2.1)) then
    SCSt_sg (SCSt_ZL (SCSt_XL q.1) q.2) * (((pyTab (SCSt_wt q.1)
      (min c.2.2.2.1 (SCSt_SL q.1).length)
      (min c.2.2.2.2 (padCut q.1.1.2 ((SCSt_F q.1).length * q.1.1.1.2.1)))
      (SCSt_av (SCSt_F q.1) (SCSt_ZL (SCSt_XL q.1) q.2) c.2.1)).getD c.2.2.2.1 []).getD
        c.2.2.2.2 0 : ℤ)
  else 0

theorem memTerm_polyT : PolyT memTerm := by
  refine PolyT.congr ?_ fun q => (SCSt_term_eq q).symm
  have hX : PolyT fun q : (SCC × List ℕ) × ℕ => SCSt_XL q.1 :=
    SCSt_XL_polyT.comp (g := fun q : (SCC × List ℕ) × ℕ => q.1) (by fun_prop)
  have hZ : PolyT fun q : (SCC × List ℕ) × ℕ => SCSt_ZL (SCSt_XL q.1) q.2 :=
    SCSt_ZL_polyT.comp (g := fun q : (SCC × List ℕ) × ℕ => (SCSt_XL q.1, q.2)) (by fun_prop)
  have hsg : PolyT fun q : (SCC × List ℕ) × ℕ => SCSt_sg (SCSt_ZL (SCSt_XL q.1) q.2) :=
    SCSt_sg_polyT.comp hZ
  have hJ : PolyT fun q : (SCC × List ℕ) × ℕ => SCSt_JL q.1 :=
    SCSt_JL_polyT.comp (g := fun q : (SCC × List ℕ) × ℕ => q.1) (by fun_prop)
  have hav : PolyT fun q : (SCC × List ℕ) × ℕ =>
      SCSt_av (SCSt_F q.1) (SCSt_ZL (SCSt_XL q.1) q.2) (SCSt_JL q.1) :=
    SCSt_av_polyT.comp (g := fun q : (SCC × List ℕ) × ℕ =>
      (SCSt_F q.1, SCSt_ZL (SCSt_XL q.1) q.2, SCSt_JL q.1)) (by fun_prop)
  have hA : Unary fun q : (SCC × List ℕ) × ℕ => padCut q.1.1.2 ((SCSt_F q.1).length * q.1.1.1.2.1) :=
    SCSt_min_unary (a := fun q : (SCC × List ℕ) × ℕ => (SCSt_F q.1).length * q.1.1.1.2.1)
      (E := fun q => q.1.1.2.length) (by fun_prop) (Unary.of_length (by fun_prop))
  have hm : Unary fun q : (SCC × List ℕ) × ℕ => (SCSt_F q.1).length := Unary.of_length (by fun_prop)
  have hT : PolyT fun q : (SCC × List ℕ) × ℕ => pyTab (SCSt_wt q.1) (SCSt_F q.1).length
      (padCut q.1.1.2 ((SCSt_F q.1).length * q.1.1.1.2.1))
      (SCSt_av (SCSt_F q.1) (SCSt_ZL (SCSt_XL q.1) q.2) (SCSt_JL q.1)) :=
    SCSt_pyTab_polyT (w := fun q i => SCSt_wt q.1 i)
      (R := fun q : (SCC × List ℕ) × ℕ => (SCSt_F q.1).length)
      (A := fun q : (SCC × List ℕ) × ℕ => padCut q.1.1.2 ((SCSt_F q.1).length * q.1.1.1.2.1))
      (js := fun q : (SCC × List ℕ) × ℕ =>
        SCSt_av (SCSt_F q.1) (SCSt_ZL (SCSt_XL q.1) q.2) (SCSt_JL q.1))
      (by unfold SCSt_wt; fun_prop) hm hA hav
  have hsg2 : PolyT fun p : ((SCC × List ℕ) × ℕ) × List ℕ => SCSt_sg (SCSt_ZL (SCSt_XL p.1.1) p.1.2) :=
    hsg.comp (g := fun p : ((SCC × List ℕ) × ℕ) × List ℕ => p.1) (by fun_prop)
  have hsg3 : PolyT fun p : (((SCC × List ℕ) × ℕ) × List ℕ) × ℤ =>
      SCSt_sg (SCSt_ZL (SCSt_XL p.1.1.1) p.1.1.2) :=
    hsg.comp (g := fun p : (((SCC × List ℕ) × ℕ) × List ℕ) × ℤ => p.1.1) (by fun_prop)
  have h1 : PolyT fun q : (SCC × List ℕ) × ℕ => (pyTab (SCSt_wt q.1) (SCSt_F q.1).length
      (padCut q.1.1.2 ((SCSt_F q.1).length * q.1.1.1.2.1))
      (SCSt_av (SCSt_F q.1) (SCSt_ZL (SCSt_XL q.1) q.2) (SCSt_JL q.1))).map fun row =>
        (row.map fun a : ℕ => (a : ℤ)).map fun v => SCSt_sg (SCSt_ZL (SCSt_XL q.1) q.2) * v := by
    fun_prop
  -- the case-(c) entries
  have hcs : PolyT fun q : (SCC × List ℕ) × ℕ => SCSt_csL q.1 :=
    SCSt_csL_polyT.comp (g := fun q : (SCC × List ℕ) × ℕ => q.1) (by fun_prop)
  have hZp : PolyT fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      SCSt_ZL (SCSt_XL p.1.1) p.1.2 :=
    hZ.comp (g := fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) => p.1) (by fun_prop)
  have hAp : Unary fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      padCut p.1.1.1.2 ((SCSt_F p.1.1).length * p.1.1.1.1.2.1) :=
    hA.comp (h := fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) => p.1) (by fun_prop)
  have hSp : PolyT fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) => SCSt_SL p.1.1 :=
    SCSt_SL_polyT.comp (g := fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) => p.1.1)
      (by fun_prop)
  have hR2 : Unary fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      min p.2.2.2.2.1 (SCSt_SL p.1.1).length :=
    SCSt_min_unary (by fun_prop) (Unary.of_length hSp)
  have hA2 : Unary fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      min p.2.2.2.2.2 (padCut p.1.1.1.2 ((SCSt_F p.1.1).length * p.1.1.1.1.2.1)) :=
    SCSt_min_unary (by fun_prop) hAp
  have hav2 : PolyT fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      SCSt_av (SCSt_F p.1.1) (SCSt_ZL (SCSt_XL p.1.1) p.1.2) p.2.2.1 :=
    SCSt_av_polyT.comp (g := fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      (SCSt_F p.1.1, SCSt_ZL (SCSt_XL p.1.1) p.1.2, p.2.2.1)) (by fun_prop)
  have hT2 := SCSt_pyTab_polyT
    (w := fun (p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ)) i => SCSt_wt p.1.1 i)
    (R := fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      min p.2.2.2.2.1 (SCSt_SL p.1.1).length)
    (A := fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      min p.2.2.2.2.2 (padCut p.1.1.1.2 ((SCSt_F p.1.1).length * p.1.1.1.1.2.1)))
    (js := fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      SCSt_av (SCSt_F p.1.1) (SCSt_ZL (SCSt_XL p.1.1) p.1.2) p.2.2.1)
    (by unfold SCSt_wt; fun_prop) hR2 hA2 hav2
  have hsgp : PolyT fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      SCSt_sg (SCSt_ZL (SCSt_XL p.1.1) p.1.2) :=
    hsg.comp (g := fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) => p.1) (by fun_prop)
  have hAp' := Unary.poly hAp
  have hb : PolyT fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      ((SCSt_ZL (SCSt_XL p.1.1) p.1.2).all fun u => p.2.2.2.1.contains u) &&
          decide (p.2.2.2.2.2 ≤ padCut p.1.1.1.2 ((SCSt_F p.1.1).length * p.1.1.1.1.2.1)) :=
    and' (all (f := fun (p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ)) u =>
      p.2.2.2.1.contains u) (by fun_prop) hZp) (decide_le (by fun_prop) hAp')
  have hv : PolyT fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      SCSt_sg (SCSt_ZL (SCSt_XL p.1.1) p.1.2) * (((pyTab (SCSt_wt p.1.1)
          (min p.2.2.2.2.1 (SCSt_SL p.1.1).length)
          (min p.2.2.2.2.2 (padCut p.1.1.1.2 ((SCSt_F p.1.1).length * p.1.1.1.1.2.1)))
          (SCSt_av (SCSt_F p.1.1) (SCSt_ZL (SCSt_XL p.1.1) p.1.2) p.2.2.1)).getD p.2.2.2.2.1 []).getD
            p.2.2.2.2.2 0 : ℤ) :=
    mulZ hsgp (natCast (getD (getD hT2 (by fun_prop) (const [])) (by fun_prop) (const 0)))
  have hf := ite' (c := fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
    (((SCSt_ZL (SCSt_XL p.1.1) p.1.2).all fun u => p.2.2.2.1.contains u) &&
          decide (p.2.2.2.2.2 ≤ padCut p.1.1.1.2 ((SCSt_F p.1.1).length * p.1.1.1.1.2.1))) = true)
    (decide_eq_true hb) hv (const (0 : ℤ))
  have hf' : PolyT fun p : ((SCC × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      SCSt_cEnt p.1 p.2 := hf.congr fun p => rfl
  have h2 : PolyT fun q : (SCC × List ℕ) × ℕ => (SCSt_csL q.1).map (SCSt_cEnt q) :=
    map (f := SCSt_cEnt) hf' hcs
  refine (prodMk h1 h2).congr fun q => ?_
  simp only [SCSt_termL, SCSt_cast_eq]
  rfl

/-! ## The decision of the oracle -/

/-- `memFinal`, with lists and bounded searches. -/
private def SCSt_finL (acc : MemAcc) : Bool :=
  ((SCSt_SL acc.1).all fun a => decide (a < (SCSt_F acc.1).length)) &&
    !((List.range ((SCSt_F acc.1).length + 1)).any fun r =>
      (List.range (min (SCSt_w acc.1) (acc.2.1.getD r []).length)).any fun a =>
        decide (0 < (acc.2.1.getD r []).getD a 0)) &&
    !((List.range (SCSt_SL acc.1).length).any fun r =>
      decide (0 < (acc.2.1.getD r []).getD (SCSt_w acc.1) 0)) &&
    !((List.range (SCSt_csL acc.1).length).any fun j => decide (0 < acc.2.2.getD j 0))

private theorem SCSt_lt_of_getD_pos {l : List ℤ} {a : ℕ} (h : 0 < l.getD a 0) : a < l.length := by
  by_contra h'
  rw [List.getD_eq_default _ _ (by omega)] at h
  exact lt_irrefl _ h

private theorem SCSt_fin_eq (acc : MemAcc) : memFinal acc = SCSt_finL acc := by
  have hcs : (memData acc.1).cs.length = (SCSt_csL acc.1).length := by
    rw [SCSt_cs_eq, List.length_map]
  have hS : (memData acc.1).S ⊆ range (memData acc.1).I.m ↔
      ∀ a ∈ SCSt_SL acc.1, a < (SCSt_F acc.1).length := by
    rw [SCSt_S_eq]
    simp [Finset.subset_iff, SCInst.m, toSC, memData]
  have hA : (∃ a < (memData acc.1).w, ∃ r ≤ (memData acc.1).I.m,
      0 < (acc.2.1.getD r []).getD a 0) ↔
      ∃ r < (SCSt_F acc.1).length + 1, ∃ a < min (SCSt_w acc.1) (acc.2.1.getD r []).length,
        0 < (acc.2.1.getD r []).getD a 0 := by
    rw [SCSt_w_eq]
    constructor
    · rintro ⟨a, ha, r, hr, h⟩
      exact ⟨r, by simpa [memData, SCInst.m, toSC] using Nat.lt_succ_of_le hr, a,
        lt_min ha (SCSt_lt_of_getD_pos h), h⟩
    · rintro ⟨r, hr, a, ha, h⟩
      exact ⟨a, lt_of_lt_of_le ha (min_le_left _ _), r,
        by simpa [memData, SCInst.m, toSC] using Nat.le_of_lt_succ hr, h⟩
  unfold memFinal SCSt_finL
  simp only
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_false, List.mem_range, List.any_eq_true]
  rw [hS, hA, hcs, SCSt_card_S, SCSt_w_eq]
  simp only [not_exists, not_and, and_assoc]

theorem memFinal_polyT : PolyT memFinal := by
  refine PolyT.congr ?_ fun acc => (SCSt_fin_eq acc).symm
  have hS : PolyT fun acc : MemAcc => SCSt_SL acc.1 :=
    SCSt_SL_polyT.comp (g := fun acc : MemAcc => acc.1) (by fun_prop)
  have hw : PolyT fun p : MemAcc × ℕ => SCSt_w p.1.1 :=
    SCSt_w_polyT.comp (g := fun p : MemAcc × ℕ => p.1.1) (by fun_prop)
  have hw' : PolyT fun p : MemAcc × ℕ => SCSt_w p.1.1 := hw
  have hcs : PolyT fun acc : MemAcc => SCSt_csL acc.1 :=
    SCSt_csL_polyT.comp (g := fun acc : MemAcc => acc.1) (by fun_prop)
  have hr1 : PolyT fun acc : MemAcc => List.range ((SCSt_F acc.1).length + 1) :=
    range (Unary.add (Unary.of_length (by fun_prop)) (Unary.const 1))
  have hr2 : PolyT fun p : MemAcc × ℕ =>
      List.range (min (SCSt_w p.1.1) (p.1.2.1.getD p.2 []).length) :=
    range (unary_min_length hw (by fun_prop))
  have hr3 : PolyT fun acc : MemAcc => List.range (SCSt_SL acc.1).length :=
    range (Unary.of_length hS)
  have hr4 : PolyT fun acc : MemAcc => List.range (SCSt_csL acc.1).length :=
    range (Unary.of_length hcs)
  have hw2 : PolyT fun acc : MemAcc => SCSt_w acc.1 :=
    SCSt_w_polyT.comp (g := fun acc : MemAcc => acc.1) (by fun_prop)
  have hw3 : PolyT fun p : MemAcc × ℕ => SCSt_w p.1.1 := hw
  have hany : PolyT fun p : MemAcc × ℕ =>
      (List.range (min (SCSt_w p.1.1) (p.1.2.1.getD p.2 []).length)).any fun a =>
        decide (0 < (p.1.2.1.getD p.2 []).getD a 0) :=
    any (f := fun (p : MemAcc × ℕ) a => decide (0 < (p.1.2.1.getD p.2 []).getD a 0))
      (decide_ltZ (f := fun _ => (0 : ℤ)) (const 0) (by fun_prop)) hr2
  have h2 : PolyT fun acc : MemAcc => (List.range ((SCSt_F acc.1).length + 1)).any fun r =>
      (List.range (min (SCSt_w acc.1) (acc.2.1.getD r []).length)).any fun a =>
        decide (0 < (acc.2.1.getD r []).getD a 0) :=
    any (f := fun (acc : MemAcc) r => (List.range (min (SCSt_w acc.1) (acc.2.1.getD r []).length)).any
      fun a => decide (0 < (acc.2.1.getD r []).getD a 0)) hany hr1
  have h3 : PolyT fun acc : MemAcc => (List.range (SCSt_SL acc.1).length).any fun r =>
      decide (0 < (acc.2.1.getD r []).getD (SCSt_w acc.1) 0) :=
    any (f := fun (acc : MemAcc) r => decide (0 < (acc.2.1.getD r []).getD (SCSt_w acc.1) 0))
      (decide_ltZ (f := fun _ => (0 : ℤ)) (const 0) (by fun_prop)) hr3
  have h4 : PolyT fun acc : MemAcc => (List.range (SCSt_csL acc.1).length).any fun j =>
      decide (0 < acc.2.2.getD j 0) :=
    any (f := fun (acc : MemAcc) j => decide (0 < acc.2.2.getD j 0))
      (decide_ltZ (f := fun _ => (0 : ℤ)) (const 0) (by fun_prop)) hr4
  have h1 : PolyT fun acc : MemAcc =>
      (SCSt_SL acc.1).all fun a => decide (a < (SCSt_F acc.1).length) := by fun_prop
  unfold SCSt_finL
  exact and' (and' (and' h1 (not' h2)) (not' h3)) (not' h4)

theorem memN_polyT : PolyT fun q : SCC × List ℕ => 2 ^ (memData q).X.length :=
  (two_pow (Unary.of_length SCSt_XL_polyT)).congr fun q => by rw [SCSt_X_eq]

theorem memAcc_polyT :
    PolyT fun p : MemAcc × ℕ × (List (List ℤ) × List ℤ) =>
      ((p.1.1, addT p.1.2.1 p.2.2.1, addL p.1.2.2 p.2.2.2) : MemAcc) := by
  have h1 := SCSt_addT_polyT (T := fun p : MemAcc × ℕ × (List (List ℤ) × List ℤ) => p.1.2.1)
    (T' := fun p => p.2.2.1) (by fun_prop) (by fun_prop)
  have h2 := SCSt_addL_polyT (l := fun p : MemAcc × ℕ × (List (List ℤ) × List ℤ) => p.1.2.2)
    (l' := fun p => p.2.2.2) (by fun_prop) (by fun_prop)
  fun_prop

/-! ## The instance clamped by the pad -/

/-- The tuple with `n` clamped to `|pad|` (no change under the pad guards). -/
private def SCSt_cl (c : SCT × List Unit) : SCT := (min c.1.1 c.2.length, c.1.2)

private theorem SCSt_cl_eq {c : SCT × List Unit} (h : c.1.1 ≤ c.2.length) : SCSt_cl c = c.1 := by
  simp [SCSt_cl, min_eq_left h]

private theorem SCSt_cln_unary : Unary fun c : SCT × List Unit => (SCSt_cl c).1 :=
  SCSt_min_unary (a := fun c : SCT × List Unit => c.1.1) (E := fun c => c.2.length) (by fun_prop)
    (Unary.of_length (by fun_prop))

private theorem SCSt_z_unary : Unary fun c : SCT × List Unit => scZ (toSC (SCSt_cl c)) :=
  SCSt_sqrt1_unary (SCSt_sqrt_unary SCSt_cln_unary)

private theorem SCSt_z_polyT : PolyT fun c : SCT × List Unit => scZ (toSC (SCSt_cl c)) :=
  Unary.poly SCSt_z_unary

private theorem SCSt_pairs_eq (t : SCT) (p q : ℕ) :
    scPairs (toSC t) p q =
      ((List.range t.2.2.1.length).filter fun i => decide (i % scZ (toSC t) = p)).flatMap
        fun i => ((SCSt_srt (t.2.2.1.getD i [])).filter
          fun u => decide (u % scZ (toSC t) = q)).map fun u => (i, u) := by
  simp only [scPairs, SCInst.setOf, SCInst.m, SCSt_sort_toFinset]
  rfl

private theorem SCSt_pairs_polyT :
    PolyT fun a : (SCT × List Unit) × ℕ × ℕ => scPairs (toSC (SCSt_cl a.1)) a.2.1 a.2.2 := by
  have hz : PolyT fun a : (SCT × List Unit) × ℕ × ℕ => scZ (toSC (SCSt_cl a.1)) :=
    SCSt_z_polyT.comp (g := fun a : (SCT × List Unit) × ℕ × ℕ => a.1) (by fun_prop)
  have hz2 : PolyT fun b : ((SCT × List Unit) × ℕ × ℕ) × ℕ => scZ (toSC (SCSt_cl b.1.1)) :=
    SCSt_z_polyT.comp (g := fun b : ((SCT × List Unit) × ℕ × ℕ) × ℕ => b.1.1) (by fun_prop)
  have hz3 : PolyT fun b : (((SCT × List Unit) × ℕ × ℕ) × ℕ) × ℕ => scZ (toSC (SCSt_cl b.1.1.1)) :=
    SCSt_z_polyT.comp (g := fun b : (((SCT × List Unit) × ℕ × ℕ) × ℕ) × ℕ => b.1.1.1) (by fun_prop)
  have hs : PolyT fun b : ((SCT × List Unit) × ℕ × ℕ) × ℕ =>
      SCSt_srt ((SCSt_cl b.1.1).2.2.1.getD b.2 []) :=
    SCSt_srt_polyT (by unfold SCSt_cl; fun_prop)
  have hr : PolyT fun a : (SCT × List Unit) × ℕ × ℕ => List.range (SCSt_cl a.1).2.2.1.length :=
    range (Unary.of_length (by unfold SCSt_cl; fun_prop))
  refine PolyT.congr ?_ fun a => (SCSt_pairs_eq (SCSt_cl a.1) a.2.1 a.2.2).symm
  fun_prop

private theorem SCSt_pairsB_polyT :
    PolyT fun p : (SCT × List Unit) × ℕ => scPairs (toSC (SCSt_cl p.1))
      (p.2 / scZ (toSC (SCSt_cl p.1))) (p.2 % scZ (toSC (SCSt_cl p.1))) := by
  have hz : PolyT fun p : (SCT × List Unit) × ℕ => scZ (toSC (SCSt_cl p.1)) :=
    SCSt_z_polyT.comp (g := fun p : (SCT × List Unit) × ℕ => p.1) (by fun_prop)
  exact SCSt_pairs_polyT.comp (g := fun p : (SCT × List Unit) × ℕ => (p.1,
    p.2 / scZ (toSC (SCSt_cl p.1)), p.2 % scZ (toSC (SCSt_cl p.1)))) (by fun_prop)

private theorem SCSt_zz_unary :
    Unary fun c : SCT × List Unit => scZ (toSC (SCSt_cl c)) * scZ (toSC (SCSt_cl c)) :=
  Unary.mul SCSt_z_unary SCSt_z_unary

private theorem SCSt_bounds_polyT :
    PolyT fun c : SCT × List Unit => scBounds (toSC (SCSt_cl c)) := by
  unfold scBounds
  exact map (f := fun (c : SCT × List Unit) (b : ℕ) => (scPairs (toSC (SCSt_cl c))
      (b / scZ (toSC (SCSt_cl c))) (b % scZ (toSC (SCSt_cl c)))).length)
    (length SCSt_pairsB_polyT) (range SCSt_zz_unary)

private theorem SCSt_boundsP_eq (c : SCT × List Unit) :
    scBoundsP (toSC c.1) c.2 = if c.1.1 ≤ c.2.length then scBounds (toSC (SCSt_cl c)) else [] := by
  unfold scBoundsP
  by_cases h : c.1.1 ≤ c.2.length
  · rw [ite_eq_left (show (toSC c.1).n ≤ c.2.length from h), ite_eq_left h, SCSt_cl_eq h]
  · rw [ite_eq_right (show ¬ (toSC c.1).n ≤ c.2.length from h), ite_eq_right h]

private theorem SCSt_boundsP_polyT : PolyT fun c : SCT × List Unit => scBoundsP (toSC c.1) c.2 := by
  have h := SCSt_bounds_polyT
  refine PolyT.congr ?_ fun c => (SCSt_boundsP_eq c).symm
  fun_prop

private theorem SCSt_subT_polyT : PolyT fun q : SCC × List ℕ => subT q.1.1 q.2 := by
  have hs : PolyT fun q : SCC × List ℕ => SCSt_srt q.2 := SCSt_srt_polyT (by fun_prop)
  refine PolyT.congr (f := fun q : SCC × List ℕ => (q.1.1.1, q.1.1.2.1,
    (SCSt_srt q.2).map (fun i => q.1.1.2.2.1.getD i []),
    (SCSt_srt q.2).map (fun i => q.1.1.2.2.2.getD i 0))) (by fun_prop) fun q => ?_
  simp only [subT, SC.subInst, SCSt_sort_toFinset]
  rfl

/-! ## The successor of a bounded list -/

/-- The digits of `nextBL`, with the zeros of the tail. -/
private def SCSt_nbL (bs r : List ℕ) : List (ℕ × ℕ × List ℕ) :=
  (List.range bs.length).map fun i => (bs.getD i 0, r.getD i 0, (bs.drop (i + 1)).map fun _ => 0)

/-- One digit of `nextBL`, from the last. -/
private def SCSt_nbStep (e : ℕ × ℕ × List ℕ) (o : Option (List ℕ)) : Option (List ℕ) :=
  o.elim (if e.2.1 < e.1 then some ((e.2.1 + 1) :: e.2.2) else none) fun t => some (e.2.1 :: t)

private theorem SCSt_getD_succ (r : List ℕ) (i : ℕ) : r.getD (i + 1) 0 = r.tail.getD i 0 := by
  cases r <;> simp

private theorem SCSt_nbL_cons (b : ℕ) (bs r : List ℕ) :
    SCSt_nbL (b :: bs) r = (b, r.headD 0, bs.map fun _ => 0) :: SCSt_nbL bs r.tail := by
  simp only [SCSt_nbL, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · cases r <;> simp
  · refine List.map_congr_left fun i _ => ?_
    simp

private theorem SCSt_nextBL_eq : ∀ bs r : List ℕ,
    nextBL bs r = (SCSt_nbL bs r).foldr SCSt_nbStep none
  | [], _ => rfl
  | b :: bs, r => by
    rw [SCSt_nbL_cons, List.foldr_cons, ← SCSt_nextBL_eq bs r.tail, nextBL]
    cases nextBL bs r.tail <;> rfl

private theorem SCSt_nextBL_polyT : PolyT fun p : List ℕ × List ℕ => nextBL p.1 p.2 := by
  have hr : PolyT fun p : List ℕ × List ℕ => List.range p.1.length :=
    range (Unary.of_length (by fun_prop))
  have hl : PolyT fun p : List ℕ × List ℕ => SCSt_nbL p.1 p.2 := by
    unfold SCSt_nbL; fun_prop
  have hg : PolyT fun p : (List ℕ × List ℕ) × (ℕ × ℕ × List ℕ) × Option (List ℕ) =>
      SCSt_nbStep p.2.1 p.2.2 := by
    unfold SCSt_nbStep; fun_prop
  obtain ⟨t, ht, -, htl⟩ := len_bound hl
  refine (foldr_add (g := fun _ e o => SCSt_nbStep e o) hl (const none) hg
    ⟨fun n => t n + 12, ht.add (PB.const 12), fun x o e he => ?_⟩).congr
    fun p => (SCSt_nextBL_eq p.1 p.2).symm
  have h1 := (len_le_of_mem he).trans (htl x)
  obtain ⟨b, h, zs⟩ := e
  have h2 : len (h + 1) ≤ len h + 3 := len_le_of_le_dbl (by omega)
  simp only [len_pair] at h1
  cases o with
  | none =>
    simp only [SCSt_nbStep, Option.elim_none]
    split_ifs
    · simp only [len_some, len_cons]; omega
    · simp only [len_none]; omega
  | some l =>
    simp only [SCSt_nbStep, Option.elim_some, len_some, len_cons]
    omega

/-! ## Guesses -/

private theorem SCSt_valid_eq (J : SCInst) (r : List ℕ) : scValid J r =
    (List.range (scZ J)).all fun q => decide (((List.range (scZ J)).map
      fun p => r.getD (p * scZ J + q) 0).sum = ((List.range J.n).filter fun u => u % scZ J = q).length) := by
  unfold scValid
  rw [Bool.eq_iff_iff]
  simp

private theorem SCSt_validP_eq (c : SCT × List Unit) (r : List ℕ) : scValidP (toSC c.1) c.2 r =
    (decide (c.1.1 ≤ c.2.length ∧ c.1.1 ≤ (c.1.2.2.1.map List.length).sum) &&
      scValid (toSC (SCSt_cl c)) r) := by
  unfold scValidP
  by_cases h : c.1.1 ≤ c.2.length
  · rw [SCSt_cl_eq h]; rfl
  · have h' : ¬ ((toSC c.1).n ≤ c.2.length ∧ (toSC c.1).n ≤ ((toSC c.1).sets.map List.length).sum) :=
      fun h2 => h h2.1
    rw [decide_eq_false h', decide_eq_false fun h2 => h h2.1]
    rfl

private theorem SCSt_valid_polyT :
    PolyT fun p : (SCT × List Unit) × List ℕ => scValid (toSC (SCSt_cl p.1)) p.2 := by
  have hz : Unary fun p : (SCT × List Unit) × List ℕ => scZ (toSC (SCSt_cl p.1)) :=
    SCSt_z_unary.comp (h := fun p : (SCT × List Unit) × List ℕ => p.1) (by fun_prop)
  have hz2 : Unary fun p : ((SCT × List Unit) × List ℕ) × ℕ => scZ (toSC (SCSt_cl p.1.1)) :=
    SCSt_z_unary.comp (h := fun p : ((SCT × List Unit) × List ℕ) × ℕ => p.1.1) (by fun_prop)
  have hz3 : PolyT fun p : (((SCT × List Unit) × List ℕ) × ℕ) × ℕ => scZ (toSC (SCSt_cl p.1.1.1)) :=
    SCSt_z_polyT.comp (g := fun p : (((SCT × List Unit) × List ℕ) × ℕ) × ℕ => p.1.1.1) (by fun_prop)
  have hz2' := Unary.poly hz2
  have hn : Unary fun p : ((SCT × List Unit) × List ℕ) × ℕ => (toSC (SCSt_cl p.1.1)).n :=
    SCSt_cln_unary.comp (h := fun p : ((SCT × List Unit) × List ℕ) × ℕ => p.1.1) (by fun_prop)
  have hs : PolyT fun p : (((SCT × List Unit) × List ℕ) × ℕ) × ℕ =>
      p.1.1.2.getD (p.2 * scZ (toSC (SCSt_cl p.1.1.1)) + p.1.2) 0 :=
    getD (by fun_prop) (add (mul (by fun_prop) hz3) (by fun_prop)) (const 0)
  have hsum : PolyT fun p : ((SCT × List Unit) × List ℕ) × ℕ => ((List.range (scZ (toSC (SCSt_cl p.1.1)))).map
      fun q => p.1.2.getD (q * scZ (toSC (SCSt_cl p.1.1)) + p.2) 0).sum :=
    sum (map hs (range hz2))
  have hcnt : PolyT fun p : ((SCT × List Unit) × List ℕ) × ℕ =>
      ((List.range (toSC (SCSt_cl p.1.1)).n).filter fun u => u % scZ (toSC (SCSt_cl p.1.1)) = p.2).length :=
    length (filter (f := fun (p : ((SCT × List Unit) × List ℕ) × ℕ) u =>
      decide (u % scZ (toSC (SCSt_cl p.1.1)) = p.2))
      (decide_eq (mod (by fun_prop) (hz2'.comp (g := fun q : (((SCT × List Unit) × List ℕ) × ℕ) × ℕ => q.1)
        (by fun_prop))) (by fun_prop)) (range hn))
  refine (all (f := fun (p : (SCT × List Unit) × List ℕ) q => decide (((List.range
      (scZ (toSC (SCSt_cl p.1)))).map fun p' => p.2.getD (p' * scZ (toSC (SCSt_cl p.1)) + q) 0).sum =
      ((List.range (toSC (SCSt_cl p.1)).n).filter fun u => u % scZ (toSC (SCSt_cl p.1)) = q).length))
    (decide_eq hsum hcnt) (range hz)).congr fun p => (SCSt_valid_eq _ _).symm

theorem bodyStart_polyT : PolyT fun q : SCC × List ℕ => (some (((subT q.1.1 q.2, q.1.2),
    (scBoundsP (toSC (subT q.1.1 q.2)) q.1.2).map fun _ => 0) : GSt) : Option GSt) := by
  have hS := SCSt_subT_polyT
  have hB : PolyT fun q : SCC × List ℕ => scBoundsP (toSC (subT q.1.1 q.2)) q.1.2 :=
    SCSt_boundsP_polyT.comp (g := fun q : SCC × List ℕ => (subT q.1.1 q.2, q.1.2)) (by fun_prop)
  fun_prop

theorem bodyNext_polyT :
    PolyT fun s : GSt => (nextBL (scBoundsP (toSC s.1.1) s.1.2) s.2).map fun r => (s.1, r) := by
  have hB : PolyT fun s : GSt => scBoundsP (toSC s.1.1) s.1.2 :=
    SCSt_boundsP_polyT.comp (g := fun s : GSt => s.1) (by fun_prop)
  have hN : PolyT fun s : GSt => nextBL (scBoundsP (toSC s.1.1) s.1.2) s.2 :=
    SCSt_nextBL_polyT.comp (g := fun s : GSt => (scBoundsP (toSC s.1.1) s.1.2, s.2)) (by fun_prop)
  fun_prop

theorem bodySel_polyT : PolyT fun s : GSt =>
    (if scValidP (toSC s.1.1) s.1.2 s.2 then Sum.inl s else Sum.inr s : GSt ⊕ GSt) := by
  have hV : PolyT fun s : GSt => scValid (toSC (SCSt_cl s.1)) s.2 := SCSt_valid_polyT
  have hP : PolyT fun s : GSt => scValidP (toSC s.1.1) s.1.2 s.2 := by
    refine PolyT.congr ?_ fun s => (SCSt_validP_eq s.1 s.2).symm
    exact and' (by fun_prop) hV
  exact ite' (c := fun s : GSt => scValidP (toSC s.1.1) s.1.2 s.2 = true) (decide_eq_true hP)
    (by fun_prop) (by fun_prop)

/-! ## The engine instance -/

private theorem SCSt_bits_le (J : SCInst) (r : List ℕ) (b : ℕ) :
    scBits J r b ≤ (scPairs J (b / scZ J) (b % scZ J)).length := by
  unfold scBits blkBits
  exact Nat.clog_le_of_le_pow (Nat.choose_le_two_pow _ _)

private theorem SCSt_bits_zero (J : SCInst) (r : List ℕ) {b : ℕ} (hb : scZ J * scZ J ≤ b) :
    scBits J r b = 0 := by
  have hz : 0 < scZ J := Nat.succ_pos _
  have hp : scPairs J (b / scZ J) (b % scZ J) = [] := by
    unfold scPairs
    rw [List.flatMap_eq_nil_iff]
    intro i hi
    rw [List.mem_filter, decide_eq_true_iff] at hi
    have h1 := Nat.mod_lt i hz
    have h2 : scZ J ≤ b / scZ J := (Nat.le_div_iff_mul_le hz).2 hb
    omega
  unfold scBits blkBits
  rw [hp]
  exact Nat.clog_of_right_le_one (by simpa using Nat.choose_le_two_pow 0 (r.getD b 0)) 2

private theorem SCSt_off_min (J : SCInst) (r : List ℕ) : ∀ b : ℕ,
    scOff J r b = scOff J r (min b (scZ J * scZ J))
  | 0 => by simp [scOff]
  | b + 1 => by
    rcases le_or_gt (b + 1) (scZ J * scZ J) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h.le, show scOff J r (b + 1) = scOff J r b + scBits J r b by
        simp [scOff, List.range_succ], SCSt_bits_zero J r (by omega), SCSt_off_min J r b,
        min_eq_right (by omega), add_zero]

private theorem SCSt_nv_le (J : SCInst) (r : List ℕ) : (scCsp J r).nv ≤
    ((List.range (scZ J * scZ J)).flatMap fun b => scPairs J (b / scZ J) (b % scZ J)).length := by
  show scOff J r (scZ J * scZ J) ≤ _
  rw [scOff, List.length_flatMap]
  exact List.sum_le_sum (fun b _ => SCSt_bits_le J r b)

private theorem SCSt_E_unary :
    Unary fun p : ((SCT × List Unit) × List ℕ) × ℕ => (scPairs (toSC (SCSt_cl p.1.1))
      (p.2 / scZ (toSC (SCSt_cl p.1.1))) (p.2 % scZ (toSC (SCSt_cl p.1.1)))).length :=
  Unary.of_length (SCSt_pairsB_polyT.comp (g := fun p : ((SCT × List Unit) × List ℕ) × ℕ =>
    (p.1.1, p.2)) (by fun_prop))

private theorem SCSt_bits_polyT :
    PolyT fun p : ((SCT × List Unit) × List ℕ) × ℕ => scBits (toSC (SCSt_cl p.1.1)) p.1.2 p.2 := by
  unfold scBits blkBits
  exact SCSt_clog_polyT (SCSt_choose_polyT SCSt_E_unary (by fun_prop))

private theorem SCSt_bits_unary :
    Unary fun p : ((SCT × List Unit) × List ℕ) × ℕ => scBits (toSC (SCSt_cl p.1.1)) p.1.2 p.2 :=
  Unary.of_le SCSt_E_unary SCSt_bits_polyT fun _ => SCSt_bits_le _ _ _

private theorem SCSt_zzY_unary : Unary fun p : (SCT × List Unit) × List ℕ =>
    scZ (toSC (SCSt_cl p.1)) * scZ (toSC (SCSt_cl p.1)) :=
  SCSt_zz_unary.comp (h := fun p : (SCT × List Unit) × List ℕ => p.1) (by fun_prop)

private theorem SCSt_nv_polyT :
    PolyT fun p : (SCT × List Unit) × List ℕ => (scCsp (toSC (SCSt_cl p.1)) p.2).nv := by
  show PolyT fun p : (SCT × List Unit) × List ℕ => ((List.range (scZ (toSC (SCSt_cl p.1)) *
    scZ (toSC (SCSt_cl p.1)))).map (scBits (toSC (SCSt_cl p.1)) p.2)).sum
  exact sum (map (f := fun (p : (SCT × List Unit) × List ℕ) b => scBits (toSC (SCSt_cl p.1)) p.2 b)
    SCSt_bits_polyT (range SCSt_zzY_unary))

private theorem SCSt_nv_unary :
    Unary fun p : (SCT × List Unit) × List ℕ => (scCsp (toSC (SCSt_cl p.1)) p.2).nv := by
  have hP : PolyT fun p : ((SCT × List Unit) × List ℕ) × ℕ => scPairs (toSC (SCSt_cl p.1.1))
      (p.2 / scZ (toSC (SCSt_cl p.1.1))) (p.2 % scZ (toSC (SCSt_cl p.1.1))) :=
    SCSt_pairsB_polyT.comp (g := fun p : ((SCT × List Unit) × List ℕ) × ℕ => (p.1.1, p.2))
      (by fun_prop)
  exact Unary.of_le (Unary.of_length (flatMap hP (range SCSt_zzY_unary))) SCSt_nv_polyT
    fun p => SCSt_nv_le _ _

private theorem SCSt_off_polyT :
    PolyT fun p : ((SCT × List Unit) × List ℕ) × ℕ => scOff (toSC (SCSt_cl p.1.1)) p.1.2 p.2 := by
  have hm : Unary fun p : ((SCT × List Unit) × List ℕ) × ℕ =>
      min p.2 (scZ (toSC (SCSt_cl p.1.1)) * scZ (toSC (SCSt_cl p.1.1))) :=
    SCSt_min_unary (by fun_prop) (SCSt_zzY_unary.comp
      (h := fun p : ((SCT × List Unit) × List ℕ) × ℕ => p.1) (by fun_prop))
  have hb : PolyT fun q : (((SCT × List Unit) × List ℕ) × ℕ) × ℕ =>
      scBits (toSC (SCSt_cl q.1.1.1)) q.1.1.2 q.2 :=
    SCSt_bits_polyT.comp (g := fun q : (((SCT × List Unit) × List ℕ) × ℕ) × ℕ => (q.1.1, q.2))
      (by fun_prop)
  refine (sum (map (f := fun (p : ((SCT × List Unit) × List ℕ) × ℕ) b =>
    scBits (toSC (SCSt_cl p.1.1)) p.1.2 b) hb (range hm))).congr fun p => ?_
  rw [SCSt_off_min _ _ p.2]
  rfl

private theorem SCSt_blk_polyT :
    PolyT fun p : ((SCT × List Unit) × List ℕ) × ℕ => scBlkVars (toSC (SCSt_cl p.1.1)) p.1.2 p.2 := by
  have ho : PolyT fun q : (((SCT × List Unit) × List ℕ) × ℕ) × ℕ =>
      scOff (toSC (SCSt_cl q.1.1.1)) q.1.1.2 q.1.2 :=
    SCSt_off_polyT.comp (g := fun q : (((SCT × List Unit) × List ℕ) × ℕ) × ℕ => q.1) (by fun_prop)
  unfold scBlkVars
  exact map (f := fun (p : ((SCT × List Unit) × List ℕ) × ℕ) i =>
    scOff (toSC (SCSt_cl p.1.1)) p.1.2 p.2 + i) (add ho (by fun_prop)) (range SCSt_bits_unary)

private theorem SCSt_cblocks_polyT :
    PolyT fun x : (SCT × List Unit) × ℕ => scCBlocks (toSC (SCSt_cl x.1)) x.2 := by
  have hz : Unary fun x : (SCT × List Unit) × ℕ => scZ (toSC (SCSt_cl x.1)) :=
    SCSt_z_unary.comp (h := fun x : (SCT × List Unit) × ℕ => x.1) (by fun_prop)
  have hz2 : PolyT fun p : ((SCT × List Unit) × ℕ) × ℕ => scZ (toSC (SCSt_cl p.1.1)) :=
    SCSt_z_polyT.comp (g := fun p : ((SCT × List Unit) × ℕ) × ℕ => p.1.1) (by fun_prop)
  have hr := range hz
  have hzp := Unary.poly hz
  have h1 : PolyT fun x : (SCT × List Unit) × ℕ => (List.range (scZ (toSC (SCSt_cl x.1)))).map
      fun p => p * scZ (toSC (SCSt_cl x.1)) + x.2 :=
    map (f := fun (x : (SCT × List Unit) × ℕ) (p : ℕ) => p * scZ (toSC (SCSt_cl x.1)) + x.2)
      (add (mul (by fun_prop) hz2) (g := fun p : ((SCT × List Unit) × ℕ) × ℕ => p.1.2) (by fun_prop)) hr
  have h2 : PolyT fun x : (SCT × List Unit) × ℕ => (List.range (scZ (toSC (SCSt_cl x.1)))).map
      fun q => (x.2 - scZ (toSC (SCSt_cl x.1))) * scZ (toSC (SCSt_cl x.1)) + q :=
    map (f := fun (x : (SCT × List Unit) × ℕ) (q : ℕ) =>
      (x.2 - scZ (toSC (SCSt_cl x.1))) * scZ (toSC (SCSt_cl x.1)) + q)
      (add (mul (sub (f := fun p : ((SCT × List Unit) × ℕ) × ℕ => p.1.2) (by fun_prop) hz2) hz2)
        (g := fun p : ((SCT × List Unit) × ℕ) × ℕ => p.2) (by fun_prop)) hr
  have hc : PolyT fun x : (SCT × List Unit) × ℕ => decide (x.2 < scZ (toSC (SCSt_cl x.1))) :=
    decide_lt (f := fun x : (SCT × List Unit) × ℕ => x.2) (by fun_prop) hzp
  refine (ite' (c := fun x : (SCT × List Unit) × ℕ => x.2 < scZ (toSC (SCSt_cl x.1))) hc h1 h2).congr
    fun x => ?_
  simp only [scCBlocks]

private theorem SCSt_scopes_polyT :
    PolyT fun p : (SCT × List Unit) × List ℕ => (scCsp (toSC (SCSt_cl p.1)) p.2).scopes := by
  have hz : Unary fun p : (SCT × List Unit) × List ℕ => scZ (toSC (SCSt_cl p.1)) :=
    SCSt_z_unary.comp (h := fun p : (SCT × List Unit) × List ℕ => p.1) (by fun_prop)
  have h2z : Unary fun p : (SCT × List Unit) × List ℕ => 2 * scZ (toSC (SCSt_cl p.1)) :=
    (Unary.add hz hz).congr fun p => by simp only [two_mul]
  have hB : PolyT fun q : ((SCT × List Unit) × List ℕ) × ℕ => scCBlocks (toSC (SCSt_cl q.1.1)) q.2 :=
    SCSt_cblocks_polyT.comp (g := fun q : ((SCT × List Unit) × List ℕ) × ℕ => (q.1.1, q.2))
      (by fun_prop)
  have hV : PolyT fun q : (((SCT × List Unit) × List ℕ) × ℕ) × ℕ =>
      scBlkVars (toSC (SCSt_cl q.1.1.1)) q.1.1.2 q.2 :=
    SCSt_blk_polyT.comp (g := fun q : (((SCT × List Unit) × List ℕ) × ℕ) × ℕ => (q.1.1, q.2))
      (by fun_prop)
  show PolyT fun p : (SCT × List Unit) × List ℕ => (List.range (2 * scZ (toSC (SCSt_cl p.1)))).map
    fun j => (scCBlocks (toSC (SCSt_cl p.1)) j).flatMap (scBlkVars (toSC (SCSt_cl p.1)) p.2)
  exact map (f := fun (p : (SCT × List Unit) × List ℕ) j =>
    (scCBlocks (toSC (SCSt_cl p.1)) j).flatMap (scBlkVars (toSC (SCSt_cl p.1)) p.2))
    (flatMap (f := fun (q : ((SCT × List Unit) × List ℕ) × ℕ) b =>
      scBlkVars (toSC (SCSt_cl q.1.1)) q.1.2 b) hV hB) (range h2z)

private theorem SCSt_nats_polyT : PolyT fun t : SCT => (toSC t).nats := by
  unfold SCInst.nats toSC
  fun_prop

private theorem SCSt_scB_polyT :
    PolyT fun p : (SCT × List Unit) × List ℕ => scB (toSC (SCSt_cl p.1)) p.1.2 p.2 := by
  have hN : PolyT fun p : (SCT × List Unit) × List ℕ => (toSC (SCSt_cl p.1)).nats :=
    SCSt_nats_polyT.comp (g := fun p : (SCT × List Unit) × List ℕ => SCSt_cl p.1)
      (by unfold SCSt_cl; fun_prop)
  have hD : PolyT fun p : (SCT × List Unit) × List ℕ => scDat (toSC (SCSt_cl p.1)) p.2 := by
    unfold scDat; fun_prop
  have hR : PolyT fun p : (SCT × List Unit) × List ℕ =>
      List.replicate (scCsp (toSC (SCSt_cl p.1)) p.2).nv 2 :=
    (map (f := fun (_ : (SCT × List Unit) × List ℕ) (_ : Unit) => 2) (const 2) SCSt_nv_unary).congr
      fun p => by rw [List.map_replicate]
  have hS := SCSt_scopes_polyT
  have hT : PolyT fun p : (SCT × List Unit) × List ℕ =>
      p.1.2.take ((toSC (SCSt_cl p.1)).n * (toSC (SCSt_cl p.1)).W) :=
    take (mul ((Unary.poly SCSt_cln_unary).comp (g := fun p : (SCT × List Unit) × List ℕ => p.1)
      (by fun_prop)) (show PolyT fun p : (SCT × List Unit) × List ℕ => p.1.1.2.1 by fun_prop))
      (by fun_prop)
  unfold scB
  exact prodMk hD (prodMk hR (prodMk hS hT))

theorem scBP_polyT : PolyT fun s : GSt => scBP (toSC s.1.1) s.1.2 s.2 := by
  have h := SCSt_scB_polyT
  refine PolyT.congr (f := fun s : GSt => if s.1.1.1 ≤ s.1.2.length then
    scB (toSC (SCSt_cl s.1)) s.1.2 s.2 else (([], [], [], []) : BCsp)) (by fun_prop) fun s => ?_
  unfold scBP
  by_cases hs : s.1.1.1 ≤ s.1.2.length
  · rw [ite_eq_left hs, ite_eq_left (show (toSC s.1.1).n ≤ s.1.2.length from hs), SCSt_cl_eq hs]
  · rw [ite_eq_right hs, ite_eq_right (show ¬ (toSC s.1.1).n ≤ s.1.2.length from hs)]

/-! ## Dynamic programming -/

private theorem SCSt_testBit_bval : ∀ (L : List Bool) (i : ℕ), (bval L).testBit i = L.getD i false
  | [], i => by simp [bval_nil]
  | b :: L, 0 => by simp [bval]
  | b :: L, i + 1 => by
    rw [show bval (b :: L) = Nat.bit b (bval L) from rfl, Nat.testBit_bit_succ, SCSt_testBit_bval L i]
    simp

private theorem SCSt_land_eq (X M : ℕ) :
    X &&& M = bval ((List.range (Nat.bits M).length).map fun i => X.testBit i && M.testBit i) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_land, SCSt_testBit_bval]
  rcases lt_or_ge i (Nat.bits M).length with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    have : M.testBit i = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (Nat.lt_size_self M) (Nat.pow_le_pow_right (by norm_num)
        (by rwa [Nat.size_eq_bits_len] at h)))
    simp [this]

private theorem SCSt_land_polyT {α : Type} [Enc α] {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) :
    PolyT fun x => f x &&& g x := by
  have hr : PolyT fun x => List.range (Nat.bits (g x)).length := range (Unary.of_length (bits hg))
  exact (bval' (map (f := fun x i => (f x).testBit i && (g x).testBit i) (by fun_prop) hr)).congr
    fun x => (SCSt_land_eq _ _).symm

private theorem SCSt_optMin_eq (a b : Option ℕ) :
    optMin a b = a.elim b fun x => b.elim (some x) fun y => some (min x y) := by
  cases a <;> cases b <;> rfl

private theorem SCSt_len_optMin (a b : Option ℕ) : len (optMin a b) ≤ len a + len b := by
  cases a with
  | none => simp [optMin, len_none]
  | some x =>
    cases b with
    | none => simp [optMin, len_none]
    | some y =>
      simp only [optMin, len_some]
      have := len_nat_mono (min_le_left x y)
      omega

/-- `setMask (setOf i)`, with the elements clamped by the pad. -/
private def SCSt_mask (c : SCC) (i : ℕ) : ℕ :=
  (((c.1.2.2.1.getD i []).dedup).map fun u => 2 ^ min u c.2.length).sum

private theorem SCSt_mask_eq {c : SCC} (h : ∀ F ∈ c.1.2.2.1, ∀ u ∈ F, u ≤ c.2.length) (i : ℕ) :
    SC.setMask ((toSC c.1).setOf i) = SCSt_mask c i := by
  have e : SC.setMask ((toSC c.1).setOf i) = setWt (fun u => 2 ^ u) ((toSC c.1).setOf i) := rfl
  rw [e, SCInst.setOf, SCSt_setWt_toFinset, SCSt_mask]
  congr 1
  refine List.map_congr_left fun u hu => ?_
  rw [List.mem_dedup] at hu
  change u ∈ c.1.2.2.1.getD i [] at hu
  have hu' : u ≤ c.2.length := by
    rcases lt_or_ge i c.1.2.2.1.length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi] at hu
      exact h _ (List.getElem_mem hi) u hu
    · rw [List.getD_eq_default _ _ hi] at hu; simp at hu
  rw [min_eq_left hu']

/-- `dpStep` with the clamped masks. -/
private def SCSt_dpC (c : SCC) (tab : List (Option ℕ)) (X : ℕ) : Option ℕ :=
  if X = 0 then some 0 else
    ((List.range c.1.2.2.1.length).filter fun i => (X &&& SCSt_mask c i) ≠ 0).foldl
      (fun acc i => optMin acc ((tab.getD (X - (X &&& SCSt_mask c i)) none).map
        (· + c.1.2.2.2.getD i 0))) none

private theorem SCSt_dpStepP_eq (c : SCC) (tab : List (Option ℕ)) (X : ℕ) :
    dpStepP c tab X = if (c.1.2.2.1.all fun F => F.all fun u => decide (u ≤ c.2.length)) then
      SCSt_dpC c tab X else none := by
  unfold dpStepP
  have hiff : (∀ F ∈ c.1.2.2.1, ∀ u ∈ F, u ≤ c.2.length) ↔
      (c.1.2.2.1.all fun F => F.all fun u => decide (u ≤ c.2.length)) = true := by simp
  by_cases h : ∀ F ∈ c.1.2.2.1, ∀ u ∈ F, u ≤ c.2.length
  · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
    unfold SC.dpStep SCSt_dpC
    simp only [SCSt_mask_eq h]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h'))]

private theorem SCSt_mask_polyT : PolyT fun p : SCC × ℕ => SCSt_mask p.1 p.2 := by
  unfold SCSt_mask
  have hm : Unary fun q : (SCC × ℕ) × ℕ => min q.2 q.1.1.2.length :=
    SCSt_min_unary (by fun_prop) (Unary.of_length (by fun_prop))
  have := two_pow hm
  fun_prop

private theorem SCSt_dpC_polyT :
    PolyT fun p : List (Option ℕ) × ℕ × SCC => SCSt_dpC p.2.2 p.1 p.2.1 := by
  have hM : PolyT fun q : (List (Option ℕ) × ℕ × SCC) × ℕ => SCSt_mask q.1.2.2 q.2 :=
    SCSt_mask_polyT.comp (g := fun q : (List (Option ℕ) × ℕ × SCC) × ℕ => (q.1.2.2, q.2))
      (by fun_prop)
  have hA : PolyT fun q : (List (Option ℕ) × ℕ × SCC) × ℕ => q.1.2.1 &&& SCSt_mask q.1.2.2 q.2 :=
    SCSt_land_polyT (by fun_prop) hM
  have hr : PolyT fun p : List (Option ℕ) × ℕ × SCC => List.range p.2.2.1.2.2.1.length :=
    range (Unary.of_length (by fun_prop))
  have hl : PolyT fun p : List (Option ℕ) × ℕ × SCC => (List.range p.2.2.1.2.2.1.length).filter
      fun i => (p.2.1 &&& SCSt_mask p.2.2 i) ≠ 0 :=
    filter (f := fun (p : List (Option ℕ) × ℕ × SCC) i => decide ((p.2.1 &&& SCSt_mask p.2.2 i) ≠ 0))
      (decide_ne hA (const 0)) hr
  have hv : PolyT fun q : (List (Option ℕ) × ℕ × SCC) × ℕ =>
      (q.1.1.getD (q.1.2.1 - (q.1.2.1 &&& SCSt_mask q.1.2.2 q.2)) none).map (· + q.1.2.2.1.2.2.2.getD q.2 0) :=
    optionMap (f := fun (q : (List (Option ℕ) × ℕ × SCC) × ℕ) (v : ℕ) => v + q.1.2.2.1.2.2.2.getD q.2 0)
      (by fun_prop) (getD (by fun_prop) (sub (by fun_prop) hA) (const none))
  obtain ⟨B, hB, hBm⟩ := len_bound_mem (f := fun (p : List (Option ℕ) × ℕ × SCC) i =>
    (p.1.getD (p.2.1 - (p.2.1 &&& SCSt_mask p.2.2 i)) none).map (· + p.2.2.1.2.2.2.getD i 0)) hv hl
  have hg : PolyT fun q : (List (Option ℕ) × ℕ × SCC) × Option ℕ × ℕ =>
      optMin q.2.1 ((q.1.1.getD (q.1.2.1 - (q.1.2.1 &&& SCSt_mask q.1.2.2 q.2.2)) none).map
        (· + q.1.2.2.1.2.2.2.getD q.2.2 0)) := by
    have hv2 : PolyT fun q : (List (Option ℕ) × ℕ × SCC) × Option ℕ × ℕ =>
        (q.1.1.getD (q.1.2.1 - (q.1.2.1 &&& SCSt_mask q.1.2.2 q.2.2)) none).map
          (· + q.1.2.2.1.2.2.2.getD q.2.2 0) :=
      hv.comp (g := fun q : (List (Option ℕ) × ℕ × SCC) × Option ℕ × ℕ => (q.1, q.2.2)) (by fun_prop)
    have hv3 : PolyT fun r : ((List (Option ℕ) × ℕ × SCC) × Option ℕ × ℕ) × ℕ =>
        (r.1.1.1.getD (r.1.1.2.1 - (r.1.1.2.1 &&& SCSt_mask r.1.1.2.2 r.1.2.2)) none).map
          (· + r.1.1.2.2.1.2.2.2.getD r.1.2.2 0) :=
      hv2.comp (g := fun r : ((List (Option ℕ) × ℕ × SCC) × Option ℕ × ℕ) × ℕ => r.1) (by fun_prop)
    have hin : PolyT fun r : ((List (Option ℕ) × ℕ × SCC) × Option ℕ × ℕ) × ℕ =>
        ((r.1.1.1.getD (r.1.1.2.1 - (r.1.1.2.1 &&& SCSt_mask r.1.1.2.2 r.1.2.2)) none).map
          (· + r.1.1.2.2.1.2.2.2.getD r.1.2.2 0)).elim (some r.2) fun y => some (min r.2 y) :=
      optionElim (f := fun (r : ((List (Option ℕ) × ℕ × SCC) × Option ℕ × ℕ) × ℕ) y =>
        some (min r.2 y)) hv3 (by fun_prop) (by fun_prop)
    refine PolyT.congr ?_ fun q => (SCSt_optMin_eq _ _).symm
    exact optionElim (o := fun q : (List (Option ℕ) × ℕ × SCC) × Option ℕ × ℕ => q.2.1)
      (f := fun (q : (List (Option ℕ) × ℕ × SCC) × Option ℕ × ℕ) x =>
        ((q.1.1.getD (q.1.2.1 - (q.1.2.1 &&& SCSt_mask q.1.2.2 q.2.2)) none).map
          (· + q.1.2.2.1.2.2.2.getD q.2.2 0)).elim (some x) fun y => some (min x y))
      (by fun_prop) hv2 hin
  have hF := foldl_add (a := fun _ => (none : Option ℕ)) (g := fun (p : List (Option ℕ) × ℕ × SCC) acc i =>
      optMin acc ((p.1.getD (p.2.1 - (p.2.1 &&& SCSt_mask p.2.2 i)) none).map
        (· + p.2.2.1.2.2.2.getD i 0))) hl (const _) hg
    ⟨B, hB, fun x c e he => (SCSt_len_optMin _ _).trans (by have := hBm x e he; omega)⟩
  refine (ite' (c := fun p : List (Option ℕ) × ℕ × SCC => p.2.1 = 0) (by fun_prop) (const (some 0))
    hF).congr fun p => rfl

theorem dp_polyT : PolyT scDPN ∧
    PolyT fun p : List (Option ℕ) × ℕ × SCC => p.1 ++ [dpStepP p.2.2 p.1 p.2.1] := by
  refine ⟨?_, ?_⟩
  · have hm : Unary fun c : SCC => min c.1.1 c.2.length :=
      SCSt_min_unary (by fun_prop) (Unary.of_length (by fun_prop))
    have h2 := two_pow hm
    refine PolyT.congr (f := fun c : SCC => if c.1.1 ≤ c.2.length then 2 ^ min c.1.1 c.2.length
      else 0) (by fun_prop) fun c => ?_
    unfold scDPN
    by_cases h : c.1.1 ≤ c.2.length
    · rw [ite_eq_left h, ite_eq_left h, min_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  · have hD := SCSt_dpC_polyT
    have hP : PolyT fun p : List (Option ℕ) × ℕ × SCC => dpStepP p.2.2 p.1 p.2.1 :=
      PolyT.congr (by fun_prop) fun p => (SCSt_dpStepP_eq _ _ _).symm
    fun_prop

theorem core_polyT : PolyT scKPar ∧ PolyT scPadLen := by
  refine ⟨?_, ?_⟩
  · have hL : PolyT fun t : SCT => scL t.1 := SCSt_scL_polyT (by fun_prop)
    have hK := SCSt_scK_polyT
    have hD : PolyT fun t : SCT => scD t.1 (scK (toSC t)) := by
      have hb : PolyT fun t : SCT => 6 * t.1 / (scK (toSC t) * scL t.1) + 1 :=
        add (div (mul (const 6) (fst id')) (mul hK hL)) (const 1)
      exact (pow_unary (b := fun t : SCT => 6 * t.1 / (scK (toSC t) * scL t.1) + 1)
        (e := fun t : SCT => scK (toSC t)) hb SCSt_scK_unary).congr fun t => rfl
    unfold scKPar
    exact (show PolyT fun t : SCT => (t.2.2.1.length, scL t.1, scD t.1 (scK (toSC t))) by
      fun_prop).congr fun t => rfl
  · unfold scPadLen
    fun_prop

end RingCSP.Cont.SC
