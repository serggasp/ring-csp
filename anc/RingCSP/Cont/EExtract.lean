module

public import RingCSP.Cont.EDefs

@[expose] public section

namespace RingCSP.Cont

open Groundwork

/-- Reversed indexing. -/
theorem extract_rev (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    l.reverse.getD k 0 = l.getD (l.length - 1 - k) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hk]

/-- **E08.** -/
theorem firstNZ_eq_some (l : List ℕ) (i : ℕ) :
    firstNZ l = some i ↔ i < l.length ∧ l.getD i 0 ≠ 0 ∧ ∀ j < i, l.getD j 0 = 0 := by
  unfold firstNZ
  rw [List.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨h, h1, h2⟩
    refine ⟨h, ?_, fun j hj => ?_⟩
    · rw [List.getD_eq_getElem _ _ h]; simpa using h1
    · have := h2 j hj
      rw [List.getD_eq_getElem _ _ (by omega)]
      simpa using this
  · rintro ⟨h, h1, h2⟩
    refine ⟨h, ?_, fun j hj => ?_⟩
    · rw [List.getD_eq_getElem _ _ h] at h1; simpa using h1
    · have := h2 j hj
      rw [List.getD_eq_getElem _ _ (by omega)] at this
      simpa using this

/-- **E08.** -/
theorem firstNZ_eq_none (l : List ℕ) : firstNZ l = none ↔ ∀ i, l.getD i 0 = 0 := by
  unfold firstNZ
  rw [List.findIdx?_eq_none_iff]
  constructor
  · intro h i
    by_cases hi : i < l.length
    · rw [List.getD_eq_getElem _ _ hi]
      have := h l[i] (List.getElem_mem hi)
      simpa using this
    · rw [List.getD_eq_default _ _ (by omega)]
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := h i
    rw [List.getD_eq_getElem _ _ hi] at this
    simpa using this

/-- **E08.** -/
theorem lastNZ_eq_some (l : List ℕ) (i : ℕ) :
    lastNZ l = some i ↔ i < l.length ∧ l.getD i 0 ≠ 0 ∧ ∀ j, i < j → l.getD j 0 = 0 := by
  unfold lastNZ
  constructor
  · intro h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨k, hk, rfl⟩ := h
    obtain ⟨hkl, hkne, hkz⟩ := (firstNZ_eq_some _ _).mp hk
    rw [List.length_reverse] at hkl
    have hkl' : l.length - 1 - k < l.length := by omega
    refine ⟨hkl', ?_, fun j hj => ?_⟩
    · rw [extract_rev l k hkl] at hkne; exact hkne
    · by_cases hjl : j < l.length
      · have := hkz (l.length - 1 - j) (by omega)
        rw [extract_rev l (l.length - 1 - j) (by omega),
          show l.length - 1 - (l.length - 1 - j) = j by omega] at this
        exact this
      · rw [List.getD_eq_default _ _ (by omega)]
  · rintro ⟨h, h1, h2⟩
    rw [Option.map_eq_some_iff]
    have hk : l.length - 1 - (l.length - 1 - i) = i := by omega
    refine ⟨l.length - 1 - i, (firstNZ_eq_some _ _).mpr ⟨by rw [List.length_reverse]; omega, ?_, fun j hj => ?_⟩, by omega⟩
    · rw [extract_rev l (l.length - 1 - i) (by omega), hk]
      exact h1
    · rw [extract_rev l j (by omega)]
      exact h2 _ (by omega)

/-- **E08.** -/
theorem lastNZ_eq_none (l : List ℕ) : lastNZ l = none ↔ ∀ i, l.getD i 0 = 0 := by
  unfold lastNZ
  have hfz := firstNZ_eq_none l.reverse
  unfold firstNZ at hfz
  rw [Option.map_eq_none_iff, hfz]
  constructor
  · intro h i
    by_cases hi : i < l.length
    · have := h (l.length - 1 - i)
      rw [extract_rev l (l.length - 1 - i) (by omega),
        show l.length - 1 - (l.length - 1 - i) = i by omega] at this
      exact this
    · rw [List.getD_eq_default _ _ (by omega)]
  · intro h i
    by_cases hi : i < l.length
    · rw [extract_rev l i hi]
      exact h _
    · rw [List.getD_eq_default _ _ (by rw [List.length_reverse]; omega)]

/-- **E08.** -/
theorem vecAdd_getD (l l' : List ℕ) (i : ℕ) :
    (vecAdd l l').getD i 0 = l.getD i 0 + l'.getD i 0 := by
  induction l generalizing l' i with
  | nil => simp [vecAdd]
  | cons a l ih =>
    cases l' with
    | nil => simp [vecAdd]
    | cons b l' =>
      cases i with
      | zero => simp [vecAdd]
      | succ i => simpa [vecAdd] using ih l' i

/-- **E08.** -/
theorem vecAdd_length (l l' : List ℕ) : (vecAdd l l').length = max l.length l'.length := by
  induction l generalizing l' with
  | nil => simp [vecAdd]
  | cons a l ih =>
    cases l' with
    | nil => simp [vecAdd]
    | cons b l' => simp [vecAdd, ih]

/-- **E08.** The table evaluator reads back its tables. -/
theorem splitTabs_flatten (T : List (List ℕ)) (f : ℕ)
    (hf : (T.map fun t => t.length :: t).flatten.length ≤ f) :
    splitTabs f (T.map fun t => t.length :: t).flatten = T := by
  induction T generalizing f with
  | nil => cases f <;> simp [splitTabs]
  | cons t T ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [List.map_cons, List.flatten_cons, List.cons_append, splitTabs]
    rw [List.take_left' rfl, List.drop_left' rfl]
    congr 1
    apply ih
    omega

/-- The first nonzero index, via the leading zeros. -/
theorem firstNZ_eq_ite (l : List ℕ) : firstNZ l = if l.all (fun x => decide (x = 0)) then none
    else some (l.takeWhile (fun x => decide (x = 0))).length := by
  induction l with
  | nil => simp [firstNZ]
  | cons a l ih =>
    unfold firstNZ at ih ⊢
    by_cases ha : a = 0
    · subst ha
      simp only [List.findIdx?_cons, List.all_cons, List.takeWhile_cons, decide_true,
        Bool.true_and]
      rw [ih]
      by_cases hl : l.all (fun x => decide (x = 0)) = true <;> simp [hl]
    · simp [List.findIdx?_cons, ha]

/-- **E08.** -/
theorem firstNZ_polyT : PolyT firstNZ := by
  have h : firstNZ = fun l => if l.all (fun x => decide (x = 0)) then none
      else some (l.takeWhile (fun x => decide (x = 0))).length :=
    funext firstNZ_eq_ite
  rw [h]
  fun_prop

/-- **E08.** -/
theorem lastNZ_polyT : PolyT lastNZ := by
  have ho : PolyT fun l : List ℕ => firstNZ l.reverse := by
    have := firstNZ_polyT.comp (g := fun l : List ℕ => l.reverse) (by fun_prop)
    exact this
  exact PolyT.optionMap (f := fun (l : List ℕ) (i : ℕ) => l.length - 1 - i) (by fun_prop) ho

/-- The entrywise sum as a map over the range of the longer length. -/
theorem vecAdd_eq_range (l l' : List ℕ) : vecAdd l l' =
    (List.range (max l.length l'.length)).map fun i => l.getD i 0 + l'.getD i 0 := by
  apply List.ext_getElem
  · simp [vecAdd_length]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ _ h1]
    exact vecAdd_getD l l' i

/-- **E08.** -/
theorem vecAdd_polyT : PolyT fun q : List ℕ × List ℕ => vecAdd q.1 q.2 := by
  have hn : Unary fun q : List ℕ × List ℕ => max q.1.length q.2.length :=
    Unary.of_le (g := fun q : List ℕ × List ℕ => (q.1 ++ q.2).length)
      (Unary.of_length (w := fun q : List ℕ × List ℕ => q.1 ++ q.2) (by fun_prop))
      (by fun_prop) (fun q => by simp only [List.length_append]; omega)
  have hr : PolyT fun q : List ℕ × List ℕ => List.range (max q.1.length q.2.length) :=
    PolyT.range hn
  have hm : PolyT fun q : List ℕ × List ℕ => (List.range (max q.1.length q.2.length)).map
      fun i => q.1.getD i 0 + q.2.getD i 0 :=
    PolyT.map (f := fun (q : List ℕ × List ℕ) (i : ℕ) => q.1.getD i 0 + q.2.getD i 0)
      (by fun_prop) hr
  exact hm.congr fun q => (vecAdd_eq_range q.1 q.2).symm

/-! ### The table evaluator: the walk over the headers -/

/-- The position of the next table header after the header at `p`. -/
def EExtract_nx (dat : List ℕ) (p : ℕ) : ℕ := p + 1 + dat.getD p 0

theorem splitTabs_nil (g : ℕ) : splitTabs g [] = [] := by
  cases g <;> rfl

theorem EExtract_drop_cons {dat : List ℕ} {q a : ℕ} {l' : List ℕ} (h : dat.drop q = a :: l') :
    dat.getD q 0 = a ∧ dat.drop (q + 1) = l' := by
  constructor
  · have h0 := congrArg (fun l => l[0]?) h
    simp only [List.getElem?_drop, List.getElem?_cons_zero, Nat.add_zero] at h0
    rw [List.getD_eq_getElem?_getD, h0]
    rfl
  · rw [← List.drop_drop, h]
    rfl

theorem EExtract_drop_nx {dat : List ℕ} {q a : ℕ} {l' : List ℕ} (h : dat.drop q = a :: l') :
    dat.drop (EExtract_nx dat q) = l'.drop a := by
  obtain ⟨h1, h2⟩ := EExtract_drop_cons h
  unfold EExtract_nx
  rw [h1, ← h2, List.drop_drop]

theorem EExtract_nx_ge (dat : List ℕ) (p : ℕ) : p + 1 ≤ EExtract_nx dat p := by
  unfold EExtract_nx; omega

theorem EExtract_iter_ge (dat : List ℕ) (n : ℕ) : ∀ q, q + n ≤ (EExtract_nx dat)^[n] q := by
  induction n with
  | zero => intro q; simp
  | succ n ih =>
    intro q
    rw [Function.iterate_succ_apply]
    have h1 := EExtract_nx_ge dat q
    have h2 := ih (EExtract_nx dat q)
    omega

theorem EExtract_getD_take (l : List ℕ) (m L i : ℕ) :
    ((l.drop m).take L).getD i 0 = if i < L then l.getD (m + i) 0 else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_take, List.getElem?_drop]
  split_ifs <;> simp_all

theorem EExtract_split (dat : List ℕ) (k : ℕ) : ∀ (q g : ℕ), (dat.drop q).length ≤ g →
    (splitTabs g (dat.drop q)).getD k [] =
      (dat.drop ((EExtract_nx dat)^[k] q + 1)).take (dat.getD ((EExtract_nx dat)^[k] q) 0) := by
  induction k with
  | zero =>
    intro q g hg
    cases hl : dat.drop q with
    | nil =>
      have hq : dat.length ≤ q := by rw [List.drop_eq_nil_iff] at hl; exact hl
      simp only [Function.iterate_zero_apply]
      rw [List.getD_eq_default _ _ hq, splitTabs_nil]
      simp
    | cons a l' =>
      rw [hl] at hg
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hg; omega⟩
      obtain ⟨h1, h2⟩ := EExtract_drop_cons hl
      simp only [Function.iterate_zero_apply, splitTabs, List.getD_cons_zero]
      rw [h1, h2]
  | succ k ih =>
    intro q g hg
    cases hl : dat.drop q with
    | nil =>
      have hq : dat.length ≤ q := by rw [List.drop_eq_nil_iff] at hl; exact hl
      have hge : q ≤ (EExtract_nx dat)^[k + 1] q :=
        le_trans (Nat.le_add_right q (k + 1)) (EExtract_iter_ge dat (k + 1) q)
      rw [List.getD_eq_default _ _ (show dat.length ≤ (EExtract_nx dat)^[k + 1] q by omega),
        splitTabs_nil]
      simp
    | cons a l' =>
      rw [hl] at hg
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hg; omega⟩
      have hlen : (dat.drop (EExtract_nx dat q)).length ≤ g' := by
        rw [EExtract_drop_nx hl]
        simp at hg ⊢
        omega
      simp only [splitTabs, List.getD_cons_succ]
      rw [← EExtract_drop_nx hl, ih (EExtract_nx dat q) g' hlen, Function.iterate_succ_apply]

/-- The index `Σ_i 2^i v_i` of the values, as a value of the table. -/
def EExtract_x (dat : List ℕ) (p : ℕ) (vs : List ℕ) : ℕ :=
  if binIdx vs < dat.getD p 0 then dat.getD (p + 1 + binIdx vs) 0 else 0

/-- The table evaluator at the table with header position `p`. -/
def EExtract_F (dat : List ℕ) (p : ℕ) (vs : List ℕ) : Option ℕ :=
  if EExtract_x dat p vs = 0 then none else some (EExtract_x dat p vs - 1)

theorem EExtract_tab (dat : List ℕ) (k : ℕ) (vs : List ℕ) :
    tabEv dat k vs = EExtract_F dat ((EExtract_nx dat)^[k] 0) vs := by
  have h := EExtract_split dat k 0 dat.length (by simp)
  rw [List.drop_zero] at h
  unfold tabEv
  rw [h, EExtract_getD_take]
  change (match EExtract_x dat ((EExtract_nx dat)^[k] 0) vs with | 0 => none | a + 1 => some a) =
    EExtract_F dat ((EExtract_nx dat)^[k] 0) vs
  unfold EExtract_F
  generalize EExtract_x dat ((EExtract_nx dat)^[k] 0) vs = x
  rcases x with _ | a <;> simp

theorem EExtract_F_min (dat : List ℕ) (k : ℕ) (vs : List ℕ) :
    EExtract_F dat ((EExtract_nx dat)^[k] 0) vs =
      EExtract_F dat ((EExtract_nx dat)^[min k dat.length] 0) vs := by
  by_cases hk : k ≤ dat.length
  · rw [Nat.min_eq_left hk]
  · rw [Nat.min_eq_right (by omega : dat.length ≤ k)]
    have h1 : dat.length ≤ (EExtract_nx dat)^[k] 0 := by
      have := EExtract_iter_ge dat k 0; omega
    have h2 : dat.length ≤ (EExtract_nx dat)^[dat.length] 0 := by
      have := EExtract_iter_ge dat dat.length 0; omega
    unfold EExtract_F EExtract_x
    rw [List.getD_eq_default _ _ h1, List.getD_eq_default _ _ h2]
    simp

/-- The walk as a fold. -/
theorem EExtract_foldl (dat : List ℕ) (m : ℕ) : ∀ c : ℕ,
    (List.replicate m ()).foldl (fun c _ => EExtract_nx dat c) c = (EExtract_nx dat)^[m] c := by
  induction m with
  | zero => intro c; rfl
  | succ m ih =>
    intro c
    rw [List.replicate_succ, List.foldl_cons, ih, Function.iterate_succ_apply]

theorem EExtract_size_add (c e : ℕ) : Nat.size (c + e) ≤ Nat.size c + Nat.size e + 1 := by
  rw [Nat.size_le]
  have h1 := Nat.lt_size_self c
  have h2 := Nat.lt_size_self e
  have h3 : 2 ^ Nat.size c ≤ 2 ^ (Nat.size c + Nat.size e) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ Nat.size e ≤ 2 ^ (Nat.size c + Nat.size e) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

theorem EExtract_len_add (a b : ℕ) : len (a + b) ≤ len a + len b + 1 := by
  rw [len_nat, len_nat, len_nat]
  have := EExtract_size_add a b
  omega

theorem EExtract_len_nx (dat : List ℕ) (c : ℕ) :
    len (EExtract_nx dat c) ≤ len c + len dat + 20 := by
  unfold EExtract_nx
  have h1 := EExtract_len_add (c + 1) (dat.getD c 0)
  have h2 := EExtract_len_add c 1
  have h3 : len (dat.getD c 0) ≤ len dat + 2 := by
    by_cases hc : c < dat.length
    · have hm : dat.getD c 0 ∈ dat := by
        rw [List.getD_eq_getElem _ _ hc]
        exact List.getElem_mem hc
      have := len_le_of_mem hm
      omega
    · rw [List.getD_eq_default _ _ (by omega), len_nat]
      simp
  have h4 : len (1 : ℕ) = 5 := by simp [len_nat]
  omega

theorem EExtract_nx_polyT : PolyT fun q : List ℕ × ℕ => EExtract_nx q.1 q.2 := by
  unfold EExtract_nx
  fun_prop

set_option maxHeartbeats 800000 in
theorem EExtract_pos_polyT : PolyT fun q : List ℕ × ℕ × List ℕ =>
    (EExtract_nx q.1)^[min q.2.1 q.1.length] 0 := by
  have hl : PolyT fun q : List ℕ × ℕ × List ℕ => List.replicate (min q.2.1 q.1.length) () :=
    Unary.of_le (g := fun q : List ℕ × ℕ × List ℕ => q.1.length)
      (Unary.of_length (w := fun q : List ℕ × ℕ × List ℕ => q.1) (by fun_prop))
      (by fun_prop) (fun q => Nat.min_le_right _ _)
  have hnx := EExtract_nx_polyT
  have hg1 : PolyT fun p : (List ℕ × ℕ × List ℕ) × ℕ × Unit => (p.1.1, p.2.1) :=
    PolyT.prodMk (by fun_prop) (by fun_prop)
  have hg : PolyT fun p : (List ℕ × ℕ × List ℕ) × ℕ × Unit => EExtract_nx p.1.1 p.2.1 :=
    PolyT.comp (f := fun p : List ℕ × ℕ => EExtract_nx p.1 p.2) EExtract_nx_polyT hg1
  have hb : ∀ (x : List ℕ × ℕ × List ℕ) (c : ℕ), len (EExtract_nx x.1 c) ≤ len c + (len x + 22) := by
    intro x c
    have h1 := EExtract_len_nx x.1 c
    have h2 : len x.1 ≤ len x := by
      rcases x with ⟨d, k, vs⟩
      simp only [len_pair]
      omega
    omega
  have hB : ∃ b, PB b ∧ ∀ (x : List ℕ × ℕ × List ℕ) (c : ℕ), ∀ e ∈
      List.replicate (min x.2.1 x.1.length) (), len (EExtract_nx x.1 c) ≤ len c + b (len x) :=
    ⟨fun n => n + 22, PB.id'.add (PB.const 22), fun x c _ _ => hb x c⟩
  have hfold : PolyT fun q : List ℕ × ℕ × List ℕ =>
      (List.replicate (min q.2.1 q.1.length) ()).foldl (fun c _ => EExtract_nx q.1 c) 0 :=
    PolyT.foldl_add (l := fun q : List ℕ × ℕ × List ℕ => List.replicate (min q.2.1 q.1.length) ())
      (a := fun _ => (0 : ℕ)) (g := fun q c _ => EExtract_nx q.1 c) hl (PolyT.const 0) hg hB
  exact hfold.congr fun q => EExtract_foldl q.1 _ 0

theorem EExtract_binIdx_polyT : PolyT binIdx := by
  have hb : ∀ (vs : List ℕ) (c e : ℕ), e ∈ vs → len (e + 2 * c) ≤ len c + (len vs + 22) := by
    intro vs c e he
    have h1 := len_le_of_mem he
    have h2 := EExtract_len_add e (2 * c)
    have h3 := PolyT.len_mul_le 2 c
    have h4 : len (2 : ℕ) ≤ 20 := by
      have : Nat.size 2 ≤ 5 := Nat.size_le.2 (by norm_num)
      rw [len_nat]; omega
    omega
  have hB : ∃ b, PB b ∧ ∀ (vs : List ℕ) (c : ℕ), ∀ e ∈ vs, len (e + 2 * c) ≤ len c + b (len vs) :=
    ⟨fun n => n + 22, PB.id'.add (PB.const 22), fun vs c e he => hb vs c e he⟩
  have hg : PolyT fun p : List ℕ × ℕ × ℕ => p.2.1 + 2 * p.2.2 := by fun_prop
  have hgg : PolyT fun p : (List ℕ) × ℕ × ℕ => p.2.1 + 2 * p.2.2 := hg
  unfold binIdx
  exact PolyT.foldr_add (l := fun vs : List ℕ => vs) (a := fun _ => (0 : ℕ))
    (g := fun _ v acc => v + 2 * acc) PolyT.id' (PolyT.const 0) hgg hB

theorem EExtract_x_polyT : PolyT fun q : List ℕ × ℕ × List ℕ => EExtract_x q.1 q.2.1 q.2.2 := by
  have hsnd : PolyT fun q : List ℕ × ℕ × List ℕ => q.2.2 := by fun_prop
  have hbin : PolyT fun q : List ℕ × ℕ × List ℕ => binIdx q.2.2 :=
    PolyT.comp (f := binIdx) EExtract_binIdx_polyT hsnd
  unfold EExtract_x
  fun_prop

theorem EExtract_F_polyT : PolyT fun q : List ℕ × ℕ × List ℕ => EExtract_F q.1 q.2.1 q.2.2 := by
  have hx := EExtract_x_polyT
  unfold EExtract_F
  fun_prop

/-- **E08.** -/
theorem tabEv_polyT : PolyT fun q : List ℕ × ℕ × List ℕ => tabEv q.1 q.2.1 q.2.2 := by
  have hF : PolyT fun q : List ℕ × ℕ × List ℕ =>
      EExtract_F q.1 ((EExtract_nx q.1)^[min q.2.1 q.1.length] 0) q.2.2 :=
    PolyT.comp (f := fun r : List ℕ × ℕ × List ℕ => EExtract_F r.1 r.2.1 r.2.2)
      (g := fun q : List ℕ × ℕ × List ℕ => (q.1, (EExtract_nx q.1)^[min q.2.1 q.1.length] 0, q.2.2))
      EExtract_F_polyT
      (PolyT.prodMk (by fun_prop) (PolyT.prodMk EExtract_pos_polyT (by fun_prop)))
  exact hF.congr fun q => by
    rw [EExtract_tab]
    exact (EExtract_F_min _ _ _).symm

end RingCSP.Cont
