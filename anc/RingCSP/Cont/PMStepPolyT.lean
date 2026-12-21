module

public import RingCSP.Cont.PMDefs
public import RingCSP.Cont.IOPolyT
public import RingCSP.Cont.PMGauss
public import RingCSP.Cont.PMPhi
public import RingCSP.Cont.PMLists
public import ToTuring.Lib.List3
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2

@[expose] public section

namespace RingCSP.Cont.Pack

open RingCSPSpec RingCSPSpecUniform RingCSP.Cont Groundwork Groundwork.PolyT

/-! ## Generic helpers -/

private theorem PMSt_foldr_max_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).foldr max 0 := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  refine foldr_add (g := fun _ e c => max e c) hl (by fun_prop) (by fun_prop)
    ⟨b, hb, fun x c e he => ?_⟩
  have := hfb x e he
  rcases le_total e c with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

private theorem PMSt_foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ a ∈ l, a ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private theorem PMSt_max?_eq (l : List ℕ) :
    l.max? = bif l.isEmpty then none else some (l.foldr max 0) := by
  cases l with
  | nil => rfl
  | cons a t =>
    simp only [List.isEmpty_cons, Bool.cond_false]
    obtain ⟨m, hm⟩ : ∃ m, (a :: t).max? = some m := by
      cases h : (a :: t).max? with
      | none => simp at h
      | some m => exact ⟨m, rfl⟩
    rw [hm]
    obtain ⟨h1, h2⟩ := List.max?_eq_some_iff.1 hm
    exact congrArg some (le_antisymm (le_foldr_max h1) (PMSt_foldr_max_le h2))

private theorem PMSt_max?_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).max? :=
  (cond' (isEmpty hl) (const none) (some' (PMSt_foldr_max_polyT hl))).congr
    fun _ => (PMSt_max?_eq _).symm

private theorem PMSt_wtL_polyT {α : Type} [Enc α] {w : α → List ℕ} {Q : α → List ℕ}
    (hw : PolyT w) (hQ : PolyT Q) : PolyT fun x => wtL (w x) (Q x) := by
  unfold wtL
  exact sum (map (f := fun x (i : ℕ) => (w x).getD i 0) (by fun_prop) hQ)

private theorem PMSt_min_unary {α β : Type} [Enc α] [Enc β] {a : α → ℕ} {l : α → List β}
    (ha : PolyT a) (hl : PolyT l) : Unary fun x => min (a x) (l x).length :=
  unary_min_length ha hl

private theorem PMSt_choose_min (E j : ℕ) : Nat.choose E j = Nat.choose E (min j (E + 1)) := by
  rcases le_or_gt j (E + 1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h.le, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]

private theorem PMSt_prod_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).prod := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  have h : PolyT fun x => (l x).foldr (fun e c => e * c) 1 :=
    foldr_add (g := fun _ e c => e * c) hl (by fun_prop) (by fun_prop)
      ⟨b, hb, fun x c e he => (len_mul_le e c).trans (by have := hfb x e he; omega)⟩
  exact h.congr fun x => by rw [List.prod_eq_foldr]

private theorem PMSt_desc_eq (E : ℕ) : ∀ m : ℕ,
    ((List.range m).map (E - ·)).prod = E.descFactorial m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, PMSt_desc_eq E m,
      Nat.descFactorial_succ]
    simp [mul_comm]

private theorem PMSt_fact_eq : ∀ m : ℕ, ((List.range m).map (· + 1)).prod = m.factorial
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, PMSt_fact_eq m, Nat.factorial_succ]
    simp [mul_comm]

/-- `C(E, j)` for unary `E`. -/
private theorem PMSt_choose_polyT {α : Type} [Enc α] {E j : α → ℕ} (hE : Unary E) (hj : PolyT j) :
    PolyT fun x => Nat.choose (E x) (j x) := by
  have hm : Unary fun x => min (j x) (E x + 1) := by
    have h := unary_min_length (q := j) (l := fun x => () :: List.replicate (E x) ()) hj
      (cons' (const ()) hE)
    exact h.congr fun x => by simp
  have hEp : PolyT E := Unary.poly hE
  have hd : PolyT fun x => ((List.range (min (j x) (E x + 1))).map (E x - ·)).prod :=
    PMSt_prod_polyT (map (f := fun x (i : ℕ) => E x - i) (by fun_prop) (range hm))
  have hf : PolyT fun x => ((List.range (min (j x) (E x + 1))).map (· + 1)).prod :=
    PMSt_prod_polyT (map (f := fun _ (i : ℕ) => i + 1) (by fun_prop) (range hm))
  refine (div hd hf).congr fun x => ?_
  rw [PMSt_desc_eq, PMSt_fact_eq, ← Nat.choose_eq_descFactorial_div_factorial,
    ← PMSt_choose_min]

/-! ## Sorting and sublists -/

private theorem PMSt_len_perm {β : Type} [Enc β] {l₁ l₂ : List β} (h : l₁.Perm l₂) :
    len l₁ = len l₂ := by
  rw [len_list, len_list, (h.map _).sum_eq]

private theorem PMSt_len_sublist {β : Type} [Enc β] {l₁ l₂ : List β} (h : l₁.Sublist l₂) :
    len l₁ ≤ len l₂ := by
  rw [len_list, len_list]
  have := (h.map fun a => len a + 2).sum_le_sum (fun _ _ => Nat.zero_le _)
  omega

private theorem PMSt_len_list_le {β : Type} [Enc β] (l : List β) (B : ℕ) (h : ∀ y ∈ l, len y ≤ B) :
    len l ≤ l.length * (B + 2) + 2 := by
  rw [len_list]
  have : (l.map fun a => len a + 2).sum ≤ l.length * (B + 2) := by
    have := List.sum_le_length_nsmul (l.map fun a => len a + 2) (B + 2) (by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      have := h a ha; omega)
    simpa using this
  omega

private theorem PMSt_oi_polyT {α β : Type} [Enc α] [Enc β] {r : α → β → β → Prop}
    [∀ x, DecidableRel (r x)] (hr : PolyT fun p : α × β × β => decide (r p.1 p.2.1 p.2.2)) :
    PolyT fun p : α × β × List β => p.2.2.orderedInsert (r p.1) p.2.1 := by
  have hf : PolyT fun q : (α × β × List β) × β => decide ¬ r q.1.1 q.1.2.1 q.2 :=
    decide_not (hr.comp (g := fun q : (α × β × List β) × β => (q.1.1, q.1.2.1, q.2)) (by fun_prop))
  have h : PolyT fun p : α × β × List β =>
      p.2.2.takeWhile (fun b => decide ¬ r p.1 p.2.1 b) ++
        p.2.1 :: p.2.2.dropWhile (fun b => decide ¬ r p.1 p.2.1 b) :=
    append (takeWhile hf (by fun_prop)) (cons' (by fun_prop) (dropWhile hf (by fun_prop)))
  exact h.congr fun p => (List.orderedInsert_eq_take_drop _ _ _).symm

private theorem PMSt_isort_eq {β : Type} (r : β → β → Prop) [DecidableRel r] (l : List β) :
    l.insertionSort r = l.foldr (fun a c => c.orderedInsert r a) [] := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem PMSt_isort_polyT {α β : Type} [Enc α] [Enc β] {r : α → β → β → Prop}
    [∀ x, DecidableRel (r x)] (hr : PolyT fun p : α × β × β => decide (r p.1 p.2.1 p.2.2))
    {l : α → List β} (hl : PolyT l) : PolyT fun x => (l x).insertionSort (r x) := by
  obtain ⟨s, hs, _, hls⟩ := len_bound hl
  have h : PolyT fun x => (l x).foldr (fun a c => c.orderedInsert (r x) a) [] := by
    refine foldr (g := fun x a c => c.orderedInsert (r x) a) hl (const []) (PMSt_oi_polyT hr)
      ⟨s, hs, fun x k => ?_⟩
    rw [← PMSt_isort_eq, PMSt_len_perm (List.perm_insertionSort _ _)]
    exact (len_drop_le _ _).trans (hls x)
  exact h.congr fun x => (PMSt_isort_eq _ _).symm

private theorem PMSt_sortN_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => sortN (l x) := by
  have h := PMSt_isort_polyT (r := fun _ (a b : ℕ) => a ≤ b)
    (decide_le (by fun_prop) (by fun_prop)) hl
  exact h.congr fun x => (List.mergeSort_eq_insertionSort (· ≤ ·) (l x)).symm

private theorem PMSt_sublists_polyT {α β : Type} [Enc α] [Enc β] {l : α → List β} (hl : PolyT l)
    {B : ℕ → ℕ} (hB : PB B) (h2 : ∀ x, 2 ^ (l x).length ≤ B (len x)) :
    PolyT fun x => (l x).sublists := by
  obtain ⟨s, hs, _, hls⟩ := len_bound hl
  have hg : PolyT fun p : α × β × List (List β) => p.2.2.flatMap fun y => [y, p.2.1 :: y] :=
    flatMap (f := fun (p : α × β × List (List β)) (y : List β) => [y, p.2.1 :: y]) (by fun_prop)
      (by fun_prop)
  have h : PolyT fun x => (l x).foldr (fun a acc => acc.flatMap fun y => [y, a :: y]) [[]] := by
    refine foldr (g := fun _ a acc => acc.flatMap fun y => [y, a :: y]) hl (const [[]]) hg
      ⟨fun n => B n * (s n + 2) + 2, (hB.mul (hs.add (PB.const 2))).add (PB.const 2),
        fun x k => ?_⟩
    change len ((l x).drop k).sublists ≤ _
    refine (PMSt_len_list_le _ (s (len x)) fun y hy => ?_).trans ?_
    · exact ((PMSt_len_sublist ((List.mem_sublists.1 hy).trans (List.drop_sublist _ _))).trans
        (hls x))
    · rw [List.length_sublists]
      have : 2 ^ ((l x).drop k).length ≤ B (len x) :=
        (Nat.pow_le_pow_right (by norm_num) (by simp)).trans (h2 x)
      have := Nat.mul_le_mul_right (s (len x) + 2) this
      dsimp only
      omega
  exact h.congr fun x => rfl

/-! ## Preparation -/

private theorem PMSt_pkPrep_polyT : PolyT pkPrep := by
  unfold pkPrep compressSets elemsAll
  have he : PolyT fun t : SCT => sortN t.2.2.1.flatten.dedup := PMSt_sortN_polyT (by fun_prop)
  have hf : PolyT fun p : SCT × List ℕ =>
      sortN (p.2.dedup.map fun v => (sortN p.1.2.2.1.flatten.dedup).idxOf v) := by
    refine PMSt_sortN_polyT (map (f := fun (p : SCT × List ℕ) v =>
      (sortN p.1.2.2.1.flatten.dedup).idxOf v) ?_ (by fun_prop))
    exact idxOf (by fun_prop) (he.comp (g := fun q : (SCT × List ℕ) × ℕ => q.1.1) (by fun_prop))
  exact prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk (map hf (by fun_prop)) (by fun_prop)))

/-- A set of a coverage instance cut by `covTrunc`. -/
private def PMSt_trunc (d : ℕ) (A : List ℕ) : List ℕ :=
  if A.dedup.length ≤ d then A else A.dedup.take d

private theorem PMSt_trunc_dedup (d : ℕ) (A : List ℕ) :
    (PMSt_trunc d A).dedup.take d = (PMSt_trunc d A).dedup := by
  apply List.take_of_length_le
  unfold PMSt_trunc
  split_ifs with h
  · exact h
  · rw [List.dedup_eq_self.2 ((List.nodup_dedup A).sublist (List.take_sublist _ _))]
    exact List.length_take_le _ _

private theorem PMSt_trunc_polyT (d : ℕ) : PolyT (PMSt_trunc d) := by
  unfold PMSt_trunc
  exact ite' (decide_le (length (dedup id')) (const d)) id' (take (const d) (dedup id'))

/-- `packT ∘ covToPack ∘ covTrunc d ∘ toCov`, with the sublists of short lists. -/
private def PMSt_covG (d : ℕ) (c : CovT) : SCT :=
  (c.1, c.2.1 * ((c.2.2.2.map (PMSt_trunc d)).map List.length).foldr max 0,
    (c.2.2.2.map (PMSt_trunc d)).flatMap (fun A => ((A.dedup.take d).sublists.filter
      fun s => decide (s ≠ []))),
    ((c.2.2.2.map (PMSt_trunc d)).flatMap (fun A => ((A.dedup.take d).sublists.filter
      fun s => decide (s ≠ [])))).map fun s => (s.map fun v => c.2.2.1.getD v 0).sum)

private theorem PMSt_covG_eq (d : ℕ) (c : CovT) :
    PMSt_covG d c = packT (covToPack (covTrunc d (toCov c))) := by
  have key : (c.2.2.2.map (PMSt_trunc d)).flatMap (fun A => ((A.dedup.take d).sublists.filter
      fun s => decide (s ≠ []))) = (c.2.2.2.map (PMSt_trunc d)).flatMap (fun A =>
      (A.dedup.sublists.filter fun s => decide (s ≠ []))) := by
    refine List.flatMap_congr fun A hA => ?_
    obtain ⟨B, -, rfl⟩ := List.mem_map.1 hA
    rw [PMSt_trunc_dedup]
  simp only [PMSt_covG, key]
  rfl

private theorem PMSt_covG_polyT (d : ℕ) : PolyT (PMSt_covG d) := by
  have hT : PolyT fun c : CovT => c.2.2.2.map (PMSt_trunc d) :=
    map (f := fun _ A => PMSt_trunc d A) ((PMSt_trunc_polyT d).comp (by fun_prop)) (by fun_prop)
  have hsub : PolyT fun p : CovT × List ℕ => (p.2.dedup.take d).sublists :=
    PMSt_sublists_polyT (l := fun p : CovT × List ℕ => p.2.dedup.take d) (by fun_prop)
      (PB.const (2 ^ d)) fun p => Nat.pow_le_pow_right (by norm_num) (List.length_take_le _ _)
  have hS : PolyT fun c : CovT => (c.2.2.2.map (PMSt_trunc d)).flatMap (fun A =>
      ((A.dedup.take d).sublists.filter fun s => decide (s ≠ []))) := by
    refine flatMap (f := fun (_ : CovT) (A : List ℕ) => ((A.dedup.take d).sublists.filter
      fun s => decide (s ≠ []))) ?_ hT
    exact filter (f := fun _ (s : List ℕ) => decide (s ≠ []))
      (decide_ne (by fun_prop) (const [])) hsub
  have hM : PolyT fun c : CovT => ((c.2.2.2.map (PMSt_trunc d)).map List.length).foldr max 0 :=
    PMSt_foldr_max_polyT (map (f := fun _ (A : List ℕ) => A.length) (by fun_prop) hT)
  have hw : PolyT fun p : CovT × List ℕ => (p.2.map fun v => p.1.2.2.1.getD v 0).sum :=
    sum (map (f := fun (p : CovT × List ℕ) (v : ℕ) => p.1.2.2.1.getD v 0) (by fun_prop)
      (by fun_prop))
  unfold PMSt_covG
  exact prodMk (by fun_prop) (prodMk (mul (by fun_prop) hM) (prodMk hS (map hw hS)))

/-! ## Easy steps -/

private theorem PMSt_freshL_polyT {α : Type} [Enc α] {S : α → List (List ℕ)} (hS : PolyT S) :
    PolyT fun x => freshL (S x) := by
  unfold freshL
  exact add (PMSt_foldr_max_polyT (flatten hS)) (const 1)

private theorem PMSt_pbound_polyT (d : ℕ) {α : Type} [Enc α] {S : α → List (List ℕ)}
    (hS : PolyT S) : PolyT fun x => pbound d (S x) := by
  unfold pbound
  exact add (add (PMSt_freshL_polyT hS) (mul (const d) (length hS))) (const d)

private theorem PMSt_wmax_polyT {α : Type} [Enc α] {t : α → SCT} (ht : PolyT t) :
    PolyT fun x => wmax (t x) := by
  unfold wmax
  exact PMSt_foldr_max_polyT (map (f := fun x (i : ℕ) => (t x).2.2.2.getD i 0) (by fun_prop)
    (range (Unary.of_length (by fun_prop))))

private theorem PMSt_famBestOf_polyT {α : Type} [Enc α] {B j : α → ℕ} {g : α → List ℕ}
    (hB : PolyT B) (hj : PolyT j) (hg : PolyT g) :
    PolyT fun x => famBestOf (B x) (j x) (g x) := by
  unfold famBestOf
  refine getLast? (filter (f := fun x (a : ℕ) => decide ((g x).getD (a + j x * B x) 0 ≠ 0))
    ?_ (range (PMSt_min_unary hB hg)))
  exact decide_ne (getD (by fun_prop) (by fun_prop) (const 0)) (const 0)

private theorem PMSt_bTarget_polyT {α : Type} [Enc α] {k : α → ℕ} (hk : PolyT k) :
    PolyT fun x => bTarget (k x) := by
  have h : PolyT fun x => Nat.log2 (k x + 2) * (Nat.log2 (Nat.log2 (k x + 4)) + 1) ^ 2 :=
    mul (log2' (add hk (const 2))) (pow_const (add (log2' (log2' (add hk (const 4)))) (const 1)) 2)
  refine h.congr fun x => ?_
  simp only [bTarget, Nat.log2_eq_log_two]

private theorem PMSt_bTarget_le (k : ℕ) :
    bTarget k + 1 ≤ Nat.size (k + 4) * (Nat.size (k + 4) * Nat.size (k + 4)) + 1 := by
  unfold bTarget
  have hs : Nat.log 2 (k + 4) < Nat.size (k + 4) :=
    Nat.lt_size.2 (Nat.pow_log_le_self 2 (by omega))
  have h1 : Nat.log 2 (k + 2) ≤ Nat.size (k + 4) :=
    ((Nat.log_mono_right (by omega)).trans hs.le)
  have h2 : Nat.log 2 (Nat.log 2 (k + 4)) + 1 ≤ Nat.size (k + 4) := by
    have := Nat.log_le_self 2 (Nat.log 2 (k + 4))
    omega
  have := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 2)
  have e : Nat.size (k + 4) ^ 2 = Nat.size (k + 4) * Nat.size (k + 4) := by ring
  rw [e] at this
  omega

private theorem PMSt_bTarget_unary {α : Type} [Enc α] {k : α → ℕ} (hk : PolyT k) :
    Unary fun x => bTarget (k x) + 1 := by
  have hs : Unary fun x => Nat.size (k x + 4) :=
    (Unary.of_length (bits (f := fun x => k x + 4) (by fun_prop))).congr
      fun x => by dsimp only; rw [Nat.size_eq_bits_len]
  refine Unary.of_le (Unary.add (Unary.mul hs (Unary.mul hs hs)) (Unary.const 1)) (add (PMSt_bTarget_polyT hk) (const 1)) fun x => PMSt_bTarget_le (k x)

private theorem PMSt_bParL_polyT (d : ℕ) {α : Type} [Enc α] {k : α → ℕ} (hk : PolyT k) :
    PolyT fun x => bParL d (k x) := by
  unfold bParL
  have hb : PolyT fun p : α × ℕ => bTarget (k p.1) :=
    PMSt_bTarget_polyT (k := fun p : α × ℕ => k p.1) (by fun_prop)
  refine max' (const 2) (optionGetD (find? ?_ (range (PMSt_bTarget_unary hk))) (const 0))
  exact decide_or (decide_le hb (pow_const (by fun_prop) _)) (decide_le hb (by fun_prop))

private theorem PMSt_rOf_polyT (d : ℕ) {α : Type} [Enc α] {t : α → SCT} {j : α → ℕ} (ht : PolyT t)
    (hj : PolyT j) : PolyT fun x => rOf d (t x) (j x) := by
  unfold rOf
  have hb := PMSt_bParL_polyT d (k := fun x => (t x).1) (by fun_prop)
  exact ite' (decide_lt hj hb) hj (div hj hb)

private theorem PMSt_rOf_le (d : ℕ) (t : SCT) (j : ℕ) : rOf d t j ≤ j := by
  unfold rOf; split_ifs <;> simp [Nat.div_le_self]

/-! ## Levels: the prime, the padded sets, `extendL`, `sortPrefL`, `firstPerUnionL` -/

private theorem PMSt_trialPrime_polyT {α : Type} [Enc α] {p : α → ℕ} (hp : Unary p) :
    PolyT fun x => trialPrime (p x) := by
  unfold trialPrime
  have hr : PolyT fun x => List.range' 2 (p x - 2) := by
    have h2 : Unary fun x => p x - 2 :=
      Unary.of_le hp (sub (Unary.poly hp) (const 2)) fun x => Nat.sub_le _ _
    exact (map (f := fun _ (i : ℕ) => 2 + i) (by fun_prop) (range h2)).congr
      fun x => List.range'_eq_map_range.symm
  refine and' (decide_le (const 2) (Unary.poly hp)) (all (f := fun x q => p x % q != 0) ?_ hr)
  exact bne' (mod ((Unary.poly hp).comp (g := fun q : α × ℕ => q.1) (by fun_prop)) (by fun_prop))
    (const 0)

private theorem PMSt_primeTD_polyT {α : Type} [Enc α] {pad : α → List Unit} {N : α → ℕ}
    (hpad : PolyT pad) (hN : PolyT N) : PolyT fun x => primeTD (pad x) (N x) := by
  have hN' : Unary fun x => min (N x) (pad x).length := unary_min_length hN hpad
  have hM : PolyT fun p : α × ℕ => (pad p.1 ++ pad p.1 ++ [(), ()]) := by fun_prop
  have hm : Unary fun p : α × ℕ => min p.2 (pad p.1 ++ pad p.1 ++ [(), ()]).length :=
    unary_min_length (by fun_prop) hM
  have hr : PolyT fun x => List.range' (min (N x) (pad x).length + 1)
      (min (N x) (pad x).length + 2) := by
    have := map (f := fun x (i : ℕ) => (min (N x) (pad x).length + 1) + i)
      (add (add ((Unary.poly hN').comp (g := fun q : α × ℕ => q.1) (by fun_prop)) (const 1))
        (by fun_prop)) (range (Unary.add hN' (Unary.const 2)))
    exact this.congr fun x => List.range'_eq_map_range.symm
  have h : PolyT fun x => if N x + 2 ≤ (pad x).length then
      ((List.range' (min (N x) (pad x).length + 1) (min (N x) (pad x).length + 2)).find?
        fun p => trialPrime (min p (pad x ++ pad x ++ [(), ()]).length)).getD 2 else 2 :=
    ite' (decide_le (add hN (const 2)) (by fun_prop))
      (optionGetD (find? (PMSt_trialPrime_polyT hm) hr) (const 2)) (const 2)
  refine h.congr fun x => ?_
  unfold primeTD
  split_ifs with h1
  · rw [min_eq_left (by omega)]
    congr 1
    refine List.find?_congr fun p hp => ?_
    rw [List.mem_range'_1] at hp
    rw [min_eq_left (by simp; omega)]
  · rfl

private theorem PMSt_primeTD_pos (pad : List Unit) (N : ℕ) : 0 < primeTD pad N := by
  unfold primeTD
  split_ifs
  · cases h : (List.range' (N + 1) (N + 2)).find? trialPrime with
    | none => simp
    | some p =>
      have := List.find?_some h
      simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq] at this
      simp only [Option.getD_some]
      omega
  · omega

private theorem PMSt_psetsL_polyT (d : ℕ) {α : Type} [Enc α] {S : α → List (List ℕ)}
    (hS : PolyT S) : PolyT fun x => psetsL d (S x) := by
  unfold psetsL padL
  have hS' : PolyT fun p : α × ℕ => (S p.1).getD p.2 [] := getD (by fun_prop) (by fun_prop) (const [])
  have hf : PolyT fun p : α × ℕ => (S p.1).getD p.2 [] ++ (List.range (d - ((S p.1).getD p.2 []).length)).map
      fun t => freshL (S p.1) + d * p.2 + t := by
    refine append hS' (map (f := fun (p : α × ℕ) t => freshL (S p.1) + d * p.2 + t) ?_
      (range (Unary.of_le (Unary.const d) (sub (const d) (length hS')) fun _ => Nat.sub_le _ _)))
    exact add (add ((PMSt_freshL_polyT hS).comp (g := fun q : (α × ℕ) × ℕ => q.1.1) (by fun_prop))
      (by fun_prop)) (by fun_prop)
  exact map hf (range (Unary.of_length hS))

private theorem PMSt_uniL_polyT {α : Type} [Enc α] {PS : α → List (List ℕ)} {Q : α → List ℕ}
    (hPS : PolyT PS) (hQ : PolyT Q) : PolyT fun x => uniL (PS x) (Q x) := by
  unfold uniL
  exact PMSt_sortN_polyT (dedup (flatMap (f := fun x (i : ℕ) => (PS x).getD i [])
    (getD (by fun_prop) (by fun_prop) (const [])) hQ))

private theorem PMSt_disjL_polyT {α : Type} [Enc α] {a b : α → List ℕ} (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => disjL (a x) (b x) := by
  unfold disjL
  exact all (f := fun x (y : ℕ) => !(b x).contains y) (not' (contains (by fun_prop) (by fun_prop))) ha

private theorem PMSt_extendL_polyT {α : Type} [Enc α] {m : α → ℕ} {PS : α → List (List ℕ)}
    {L : α → List (List ℕ)} (hm : Unary m) (hPS : PolyT PS) (hL : PolyT L) :
    PolyT fun x => extendL (m x) (PS x) (L x) := by
  unfold extendL
  have hoi : PolyT fun q : (α × List ℕ) × ℕ => q.1.2.orderedInsert (· ≤ ·) q.2 :=
    (PMSt_oi_polyT (r := fun (_ : α × List ℕ) (a b : ℕ) => a ≤ b)
      (decide_le (by fun_prop) (by fun_prop))).comp
      (g := fun q : (α × List ℕ) × ℕ => (q.1, q.2, q.1.2)) (by fun_prop)
  have hu : PolyT fun q : (α × List ℕ) × ℕ => uniL (PS q.1.1) q.1.2 :=
    PMSt_uniL_polyT (by fun_prop) (by fun_prop)
  have hfl : PolyT fun q : (α × List ℕ) × ℕ =>
      !q.1.2.contains q.2 && disjL ((PS q.1.1).getD q.2 []) (uniL (PS q.1.1) q.1.2) :=
    and' (not' (contains (by fun_prop) (by fun_prop)))
      (PMSt_disjL_polyT (getD (by fun_prop) (by fun_prop) (const [])) hu)
  have hf : PolyT fun p : α × List ℕ => ((List.range (m p.1)).filter fun a =>
      !p.2.contains a && disjL ((PS p.1).getD a []) (uniL (PS p.1) p.2)).map
        fun a => p.2.orderedInsert (· ≤ ·) a :=
    map (f := fun (p : α × List ℕ) a => p.2.orderedInsert (· ≤ ·) a) hoi
      (filter (f := fun (p : α × List ℕ) a =>
        !p.2.contains a && disjL ((PS p.1).getD a []) (uniL (PS p.1) p.2)) hfl
        (range (Unary.comp hm (by fun_prop))))
  exact flatMap hf hL

/-- `decide (Q < R)` on lists of numbers, through the first difference. -/
private def PMSt_ltL (Q R : List ℕ) : Bool :=
  ((List.zip Q R).find? fun p => p.1 != p.2).elim (decide (Q.length < R.length))
    fun p => decide (p.1 < p.2)

private theorem PMSt_ltL_eq : ∀ Q R : List ℕ, PMSt_ltL Q R = decide (Q < R)
  | [], [] => by simp [PMSt_ltL]
  | [], b :: R => by simp [PMSt_ltL, List.nil_lt_cons]
  | a :: Q, [] => by simp [PMSt_ltL, List.not_lt_nil]
  | a :: Q, b :: R => by
    have ih := PMSt_ltL_eq Q R
    unfold PMSt_ltL at ih ⊢
    rw [List.zip_cons_cons, List.find?_cons]
    by_cases hab : a = b
    · subst hab
      simp only [bne_self_eq_false, List.length_cons, Nat.add_lt_add_iff_right]
      rw [ih]
      simp
    · have : (a != b) = true := by simpa using hab
      simp only [this, Option.elim_some]
      simp [List.cons_lt_cons_iff, hab]

private theorem PMSt_ltL_polyT {α : Type} [Enc α] {Q R : α → List ℕ} (hQ : PolyT Q)
    (hR : PolyT R) : PolyT fun x => PMSt_ltL (Q x) (R x) := by
  unfold PMSt_ltL
  refine optionElim (find? (f := fun _ (p : ℕ × ℕ) => p.1 != p.2) (bne' (by fun_prop)
    (by fun_prop)) (zip hQ hR)) (decide_lt (length hQ) (length hR)) ?_
  exact decide_lt (by fun_prop) (by fun_prop)

private theorem PMSt_prefLeL_polyT {α : Type} [Enc α] {w : α → List ℕ} {Q R : α → List ℕ}
    (hw : PolyT w) (hQ : PolyT Q) (hR : PolyT R) : PolyT fun x => prefLeL (w x) (Q x) (R x) := by
  have hl : PolyT fun x => lexLtL (Q x) (R x) := by
    unfold lexLtL
    refine or' (decide_lt (length hQ) (length hR)) (and' (decide_eq (length hQ) (length hR)) ?_)
    exact (PMSt_ltL_polyT hQ hR).congr fun x => PMSt_ltL_eq _ _
  unfold prefLeL
  exact or' (decide_lt (PMSt_wtL_polyT hw hR) (PMSt_wtL_polyT hw hQ))
    (and' (decide_eq (PMSt_wtL_polyT hw hQ) (PMSt_wtL_polyT hw hR)) (or' hl (beq' hQ hR)))

/-- The key of the order `prefLeL`. -/
private def PMSt_key (w : List ℕ) (Q : List ℕ) : Lex (ℕᵒᵈ × Lex (ℕ × List ℕ)) :=
  toLex (OrderDual.toDual (wtL w Q), toLex (Q.length, Q))

private theorem PMSt_prefLeL_key (w Q R : List ℕ) :
    prefLeL w Q R = decide (PMSt_key w Q ≤ PMSt_key w R) := by
  unfold prefLeL lexLtL PMSt_key
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex]
  simp only [OrderDual.toDual_lt_toDual, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, OrderDual.toDual_inj]
  rw [le_iff_lt_or_eq (a := Q)]
  constructor
  · rintro (h | ⟨h1, (h2 | ⟨h2, h3⟩) | h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨h1, Or.inr ⟨h2, Or.inl h3⟩⟩
    · subst h2; exact Or.inr ⟨h1, Or.inr ⟨rfl, Or.inr rfl⟩⟩
  · rintro (h | ⟨h1, h2 | ⟨h2, h3 | h3⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl (Or.inl h2)⟩
    · exact Or.inr ⟨h1, Or.inl (Or.inr ⟨h2, h3⟩)⟩
    · subst h3; exact Or.inr ⟨h1, Or.inr rfl⟩

private theorem PMSt_sortPrefL_isort (w : List ℕ) (L : List (List ℕ)) :
    sortPrefL w L = L.insertionSort fun Q R => PMSt_key w Q ≤ PMSt_key w R := by
  have : Std.Total fun Q R : List ℕ => PMSt_key w Q ≤ PMSt_key w R :=
    ⟨fun a b => le_total _ _⟩
  have : IsTrans (List ℕ) fun Q R => PMSt_key w Q ≤ PMSt_key w R :=
    ⟨fun _ _ _ => le_trans⟩
  have : Std.Antisymm fun Q R : List ℕ => PMSt_key w Q ≤ PMSt_key w R :=
    ⟨fun a b h1 h2 => by
      have := congrArg (fun k => (ofLex (ofLex k).2).2) (le_antisymm h1 h2)
      simpa [PMSt_key] using this⟩
  rw [← List.mergeSort_eq_insertionSort]
  unfold sortPrefL
  congr 1
  funext Q R
  exact PMSt_prefLeL_key w Q R

private theorem PMSt_sortPrefL_polyT {α : Type} [Enc α] {w : α → List ℕ} {L : α → List (List ℕ)}
    (hw : PolyT w) (hL : PolyT L) : PolyT fun x => sortPrefL (w x) (L x) := by
  have h := PMSt_isort_polyT (r := fun x Q R => PMSt_key (w x) Q ≤ PMSt_key (w x) R)
    ((PMSt_prefLeL_polyT (w := fun p : α × List ℕ × List ℕ => w p.1) (by fun_prop) (by fun_prop)
      (by fun_prop)).congr fun p => PMSt_prefLeL_key _ _ _) hL
  exact h.congr fun x => (PMSt_sortPrefL_isort _ _).symm

private theorem PMSt_fpu_sub (PS : List (List ℕ)) : ∀ (l kept : List (List ℕ)),
    (l.foldl (fun kept Q => if kept.any (fun R => uniL PS R == uniL PS Q) then kept else kept ++ [Q])
      kept).Sublist (kept ++ l)
  | [], kept => by simp
  | Q :: l, kept => by
    rw [List.foldl_cons]
    split_ifs
    · exact (PMSt_fpu_sub PS l kept).trans (by simp)
    · simpa using PMSt_fpu_sub PS l (kept ++ [Q])

private theorem PMSt_fpu_polyT {α : Type} [Enc α] {PS : α → List (List ℕ)} {L : α → List (List ℕ)}
    (hPS : PolyT PS) (hL : PolyT L) : PolyT fun x => firstPerUnionL (PS x) (L x) := by
  unfold firstPerUnionL
  obtain ⟨s, hs, _, hls⟩ := len_bound hL
  have hu : PolyT fun q : (α × List (List ℕ) × List ℕ) × List ℕ =>
      uniL (PS q.1.1) q.2 == uniL (PS q.1.1) q.1.2.2 :=
    beq' (PMSt_uniL_polyT (by fun_prop) (by fun_prop)) (PMSt_uniL_polyT (by fun_prop) (by fun_prop))
  refine foldl (g := fun x kept Q => if kept.any (fun R => uniL (PS x) R == uniL (PS x) Q) then kept
    else kept ++ [Q]) hL (const []) ?_ ⟨s, hs, fun x k => ?_⟩
  · exact ite' (decide_eq_true (any (f := fun (p : α × List (List ℕ) × List ℕ) R =>
      uniL (PS p.1) R == uniL (PS p.1) p.2.2) hu (by fun_prop))) (by fun_prop) (by fun_prop)
  · refine (PMSt_len_sublist ((PMSt_fpu_sub _ _ _).trans ?_)).trans (hls x)
    simpa using List.take_sublist k (L x)

/-! ## Monomials and the vectors of `Φ` -/

private theorem PMSt_len_nat_le (n : ℕ) : len n ≤ 3 * n + 2 := by
  rw [len_nat]
  have : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  omega

/-- One step of the table `[monos k 0, …, monos k p]`. -/
private def PMSt_mStep (p : ℕ) (T : List (List (List ℕ))) : List (List (List ℕ)) :=
  (List.range (p + 1)).map fun p' =>
    (List.range (min p' p + 1)).flatMap fun a => (T.getD (min p' p - a) []).map (a :: ·)

/-- The table for `k = 0`. -/
private def PMSt_mT0 (p : ℕ) : List (List (List ℕ)) :=
  (List.range (p + 1)).map fun p' => if p' = 0 then [[]] else []

private theorem PMSt_mT (p : ℕ) : ∀ k : ℕ,
    (List.replicate k ()).foldl (fun T _ => PMSt_mStep p T) (PMSt_mT0 p) =
      (List.range (p + 1)).map (monos k)
  | 0 => by
    simp only [List.replicate_zero, List.foldl_nil, PMSt_mT0]
    rfl
  | k + 1 => by
    rw [List.replicate_succ', List.foldl_append, PMSt_mT p k]
    simp only [List.foldl_cons, List.foldl_nil, PMSt_mStep]
    refine List.map_congr_left fun p' hp' => ?_
    have hp : p' ≤ p := by simpa [Nat.lt_succ_iff] using hp'
    rw [min_eq_left hp]
    show _ = (List.range (p' + 1)).flatMap fun a => (monos k (p' - a)).map (a :: ·)
    refine List.flatMap_congr fun a ha => ?_
    have : p' - a < ((List.range (p + 1)).map (monos k)).length := by simp; omega
    rw [List.getD_eq_getElem _ _ this]
    simp

private theorem PMSt_monos_len_le {q p k p' : ℕ} (hk : k ≤ q + 1) (hp : p' ≤ p) :
    (monos k p').length ≤ (p + q).choose q + 1 := by
  cases k with
  | zero => unfold monos; split_ifs <;> simp
  | succ k =>
    rw [monos_length]
    have h1 : (p' + k).choose k ≤ (p + k).choose k := Nat.choose_le_choose _ (by omega)
    have h2 : (p + k).choose k ≤ (p + q).choose q :=
      calc (p + k).choose k = (p + k).choose p := Nat.choose_symm_add.symm
        _ ≤ (p + q).choose p := Nat.choose_le_choose _ (by omega)
        _ = (p + q).choose q := Nat.choose_symm_add
    omega

private theorem PMSt_len_mono_le {k p' : ℕ} {μ : List ℕ} (h : μ ∈ monos k p') :
    len μ ≤ k * (3 * p' + 4) + 2 := by
  rw [mem_monos] at h
  refine (PMSt_len_list_le μ (3 * p' + 2) fun e he => ?_).trans ?_
  · have : e ≤ p' := h.2 ▸ List.le_sum_of_mem he
    exact (len_nat_mono this).trans (PMSt_len_nat_le _)
  · rw [h.1]

private theorem PMSt_len_table_le {q p k : ℕ} (hk : k ≤ q + 1) :
    len ((List.range (p + 1)).map (monos k)) ≤
      (p + 1) * (((p + q).choose q + 1) * ((q + 1) * (3 * p + 4) + 2 + 2) + 2 + 2) + 2 := by
  refine (PMSt_len_list_le _ (((p + q).choose q + 1) * ((q + 1) * (3 * p + 4) + 2 + 2) + 2)
    fun T hT => ?_).trans (by simp)
  obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hT
  have hp : p' ≤ p := by simpa [Nat.lt_succ_iff] using hp'
  refine (PMSt_len_list_le _ ((q + 1) * (3 * p + 4) + 2) fun μ hμ => ?_).trans ?_
  · refine (PMSt_len_mono_le hμ).trans ?_
    have : k * (3 * p' + 4) ≤ (q + 1) * (3 * p + 4) := Nat.mul_le_mul hk (by omega)
    omega
  · have := Nat.mul_le_mul_right ((q + 1) * (3 * p + 4) + 2 + 2) (PMSt_monos_len_le hk hp)
    omega

private theorem PMSt_mStep_polyT {α : Type} [Enc α] {p : α → ℕ} {T : α → List (List (List ℕ))}
    (hp : Unary p) (hT : PolyT T) : PolyT fun x => PMSt_mStep (p x) (T x) := by
  unfold PMSt_mStep
  have hmin : Unary fun z : α × ℕ => min z.2 (p z.1) :=
    (unary_min_length (q := fun z : α × ℕ => z.2) (l := fun z : α × ℕ => List.replicate (p z.1) ())
      (by fun_prop) (Unary.comp hp (by fun_prop))).congr fun z => by simp
  have hin : PolyT fun w : (α × ℕ) × ℕ => (T w.1.1).getD (min w.1.2 (p w.1.1) - w.2) [] :=
    getD (by fun_prop) (sub ((Unary.poly hmin).comp (g := fun w : (α × ℕ) × ℕ => w.1)
      (by fun_prop)) (by fun_prop)) (const [])
  have hf : PolyT fun z : α × ℕ => (List.range (min z.2 (p z.1) + 1)).flatMap fun a =>
      ((T z.1).getD (min z.2 (p z.1) - a) []).map (a :: ·) :=
    flatMap (f := fun (z : α × ℕ) a => ((T z.1).getD (min z.2 (p z.1) - a) []).map (a :: ·))
      (map (f := fun (w : (α × ℕ) × ℕ) (μ : List ℕ) => w.2 :: μ) (by fun_prop) hin)
      (range (Unary.add hmin (Unary.const 1)))
  exact map hf (range (Unary.add hp (Unary.const 1)))

private theorem PMSt_monos_polyT {α : Type} [Enc α] {q p : α → ℕ} (hq : Unary q) (hp : Unary p)
    {B : ℕ → ℕ} (hB : PB B) (hb : ∀ x, (p x + q x).choose (q x) ≤ B (len x)) :
    PolyT fun x => monos (q x + 1) (p x) := by
  obtain ⟨tq, htq, -, hlq⟩ := len_bound hq
  obtain ⟨tp, htp, -, hlp⟩ := len_bound hp
  have hq' : ∀ x, q x ≤ tq (len x) := fun x => by
    have := hlq x; rw [len_units, List.length_replicate] at this; omega
  have hp' : ∀ x, p x ≤ tp (len x) := fun x => by
    have := hlp x; rw [len_units, List.length_replicate] at this; omega
  have h0 : PolyT fun x => PMSt_mT0 (p x) := by
    unfold PMSt_mT0
    exact map (f := fun _ (p' : ℕ) => if p' = 0 then [[]] else [])
      (ite' (decide_eq (by fun_prop) (const 0)) (const _) (const _))
      (range (Unary.add hp (Unary.const 1)))
  have hA := (htq.add (PB.const 1)).mul (((PB.const 3).mul htp).add (PB.const 4))
  have hBm := (hB.add (PB.const 1)).mul ((hA.add (PB.const 2)).add (PB.const 2))
  have hPB : PB fun n => (tp n + 1) * ((B n + 1) * ((tq n + 1) * (3 * tp n + 4) + 2 + 2) + 2 + 2)
      + 2 := ((htp.add (PB.const 1)).mul ((hBm.add (PB.const 2)).add (PB.const 2))).add (PB.const 2)
  have hT : PolyT fun x => (List.replicate (q x + 1) ()).foldl (fun T _ => PMSt_mStep (p x) T)
      (PMSt_mT0 (p x)) := by
    refine foldl (g := fun x T _ => PMSt_mStep (p x) T) (Unary.add hq (Unary.const 1)) h0
      (PMSt_mStep_polyT (Unary.comp hp (by fun_prop)) (by fun_prop))
      ⟨_, hPB, fun x k => ?_⟩
    rw [List.take_replicate, PMSt_mT]
    refine (PMSt_len_table_le (q := q x) (by omega)).trans ?_
    have h1 := hp' x
    have h2 := hq' x
    have h3 := hb x
    gcongr
  refine (getD hT (Unary.poly hp) (const [])).congr fun x => ?_
  rw [PMSt_mT, List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem PMSt_set_polyT {α : Type} [Enc α] {l : α → List ℕ} {j a : α → ℕ} (hl : PolyT l)
    (hj : PolyT j) (ha : PolyT a) : PolyT fun x => (l x).set (j x) (a x) :=
  (ite' (decide_lt hj (length hl)) (append (take hj hl) (cons' ha (drop (add hj (const 1)) hl)))
    hl).congr fun _ => List.set_eq_take_append_cons_drop.symm

private theorem PMSt_mulLin_polyT {α : Type} [Enc α] {P q s : α → ℕ} {v c : α → List ℕ}
    (hP : PolyT P) (hq : Unary q) (hs : Unary s) (hv : PolyT v) (hc : PolyT c) {B : ℕ → ℕ}
    (hB : PB B) (hb : ∀ x, (s x + 1 + q x).choose (q x) ≤ B (len x)) :
    PolyT fun x => mulLin (P x) (q x + 1) (s x) (v x) (c x) := by
  unfold mulLin
  have hm1 : PolyT fun x => monos (q x + 1) (s x + 1) :=
    PMSt_monos_polyT hq (Unary.add hs (Unary.const 1)) hB hb
  have hm0 : PolyT fun x => monos (q x + 1) (s x) :=
    PMSt_monos_polyT hq hs hB fun x =>
      (Nat.choose_le_choose _ (by omega)).trans (hb x)
  have hin : PolyT fun w : (α × List ℕ) × ℕ => if w.1.2.getD w.2 0 = 0 then 0 else
      (c w.1.1).getD w.2 0 * (v w.1.1).getD ((monos (q w.1.1 + 1) (s w.1.1)).idxOf
        (w.1.2.set w.2 (w.1.2.getD w.2 0 - 1))) 0 := by
    refine ite' (decide_eq (getD (by fun_prop) (by fun_prop) (const 0)) (const 0)) (const 0) ?_
    refine mul (getD (by fun_prop) (by fun_prop) (const 0)) (getD (by fun_prop) ?_ (const 0))
    refine idxOf (PMSt_set_polyT (by fun_prop) (by fun_prop)
      (sub (getD (by fun_prop) (by fun_prop) (const 0)) (const 1)))
      (hm0.comp (g := fun w : (α × List ℕ) × ℕ => w.1.1) (by fun_prop))
  have hf : PolyT fun z : α × List ℕ => ((List.range (q z.1 + 1)).map fun j =>
      if z.2.getD j 0 = 0 then 0 else (c z.1).getD j 0 * (v z.1).getD
        ((monos (q z.1 + 1) (s z.1)).idxOf (z.2.set j (z.2.getD j 0 - 1))) 0).sum % P z.1 :=
    mod (sum (map hin (range (Unary.add (Unary.comp hq (by fun_prop)) (Unary.const 1)))))
      (by fun_prop)
  exact map hf hm1

private theorem PMSt_linCoeffs_polyT {α : Type} [Enc α] {P q a : α → ℕ} (hP : PolyT P)
    (hq : Unary q) (ha : PolyT a) : PolyT fun x => linCoeffs (P x) (q x) (a x) := by
  unfold linCoeffs
  have hmin : Unary fun z : α × ℕ => min z.2 (List.replicate (q z.1) ()).length :=
    unary_min_length (by fun_prop) (Unary.comp hq (by fun_prop))
  have h : PolyT fun x => (List.range (q x + 1)).map fun j =>
      a x ^ (min j (List.replicate (q x) ()).length) % P x :=
    map (f := fun x (j : ℕ) => a x ^ (min j (List.replicate (q x) ()).length) % P x)
      (mod (pow_unary (by fun_prop) hmin) (by fun_prop)) (range (Unary.add hq (Unary.const 1)))
  refine h.congr fun x => List.map_congr_left fun j hj => ?_
  have : j ≤ q x := by simpa [Nat.lt_succ_iff] using hj
  simp [min_eq_left this]

/-- The fold step of `phiVec`. -/
private def PMSt_pStep (P q : ℕ) (st : ℕ × List ℕ) (a : ℕ) : ℕ × List ℕ :=
  (st.1 + 1, mulLin P (q + 1) st.1 st.2 (linCoeffs P q a))

/-- The fold step of `phiVec` with the degree cut at `r`. -/
private def PMSt_pStep' (P q r : ℕ) (st : ℕ × List ℕ) (a : ℕ) : ℕ × List ℕ :=
  (st.1 + 1, mulLin P (q + 1) (min st.1 r) st.2 (linCoeffs P q a))

private theorem PMSt_pfold_eq (P q r : ℕ) : ∀ (l : List ℕ) (st : ℕ × List ℕ),
    st.1 + l.length ≤ r + 1 → l.foldl (PMSt_pStep' P q r) st = l.foldl (PMSt_pStep P q) st
  | [], _, _ => rfl
  | a :: l, st, h => by
    simp only [List.foldl_cons]
    have hm : min st.1 r = st.1 := min_eq_left (by simp at h; omega)
    rw [show PMSt_pStep' P q r st a = PMSt_pStep P q st a by simp [PMSt_pStep', PMSt_pStep, hm]]
    exact PMSt_pfold_eq P q r l _ (by simp [PMSt_pStep] at h ⊢; omega)

private theorem PMSt_pfold_inv (P q : ℕ) (hP : 0 < P) : ∀ (l : List ℕ) (st : ℕ × List ℕ),
    st.2.length = (st.1 + q).choose q → (∀ e ∈ st.2, e < P) →
    (l.foldl (PMSt_pStep P q) st).1 = st.1 + l.length ∧
    (l.foldl (PMSt_pStep P q) st).2.length = ((st.1 + l.length) + q).choose q ∧
    ∀ e ∈ (l.foldl (PMSt_pStep P q) st).2, e < P
  | [], st, h1, h2 => ⟨rfl, by simpa using h1, h2⟩
  | a :: l, st, h1, h2 => by
    have ih := PMSt_pfold_inv P q hP l (PMSt_pStep P q st a) (by
      simp only [PMSt_pStep, mulLin, List.length_map, monos_length]) (by
      intro e he
      simp only [PMSt_pStep, mulLin, List.mem_map] at he
      obtain ⟨μ, -, rfl⟩ := he
      exact Nat.mod_lt _ hP)
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨?_, ?_, ih.2.2⟩
    · rw [ih.1]; simp [PMSt_pStep]; omega
    · rw [ih.2.1]; simp only [PMSt_pStep]; congr 2; omega

private theorem PMSt_phiVec_polyT {α : Type} [Enc α] {P q : α → ℕ} {U : α → List ℕ}
    (hP : PolyT P) (hP0 : ∀ x, 0 < P x) (hq : Unary q) (hU : PolyT U) {B : ℕ → ℕ} (hB : PB B)
    (hBm : Monotone B) (hb : ∀ x, ((U x).length + q x).choose (q x) ≤ B (len x)) :
    PolyT fun x => phiVec (P x) (q x) (U x) := by
  obtain ⟨tq, htq, htqm, hlq⟩ := len_bound hq
  obtain ⟨tP, htP, -, hlP⟩ := len_bound hP
  obtain ⟨tU, htU, -, hlU⟩ := len_bound hU
  have hq' : ∀ x, q x ≤ tq (len x) := fun x => by
    have := hlq x; rw [len_units, List.length_replicate] at this; omega
  have hg : PolyT fun y : α × (ℕ × List ℕ) × ℕ =>
      PMSt_pStep' (P y.1) (q y.1) (U y.1).tail.length y.2.1 y.2.2 := by
    unfold PMSt_pStep'
    refine prodMk (add (by fun_prop) (const 1)) ?_
    have hs : Unary fun y : α × (ℕ × List ℕ) × ℕ => min y.2.1.1 (U y.1).tail.length :=
      unary_min_length (by fun_prop) (tail (hU.comp (g := fun y : α × (ℕ × List ℕ) × ℕ => y.1)
        (by fun_prop)))
    have hP' : PolyT fun y : α × (ℕ × List ℕ) × ℕ => P y.1 := hP.comp (by fun_prop)
    have hq2 : Unary fun y : α × (ℕ × List ℕ) × ℕ => q y.1 := Unary.comp hq (by fun_prop)
    refine PMSt_mulLin_polyT hP' hq2 hs (by fun_prop) (PMSt_linCoeffs_polyT hP' hq2 (by fun_prop))
      (B := fun n => B n + tq n + 1) ((hB.add htq).add (PB.const 1)) fun y => ?_
    have hy : len y.1 ≤ len y := by
      have : len y = len y.1 + len y.2 + 2 := len_pair y.1 y.2
      omega
    have h1 := hb y.1
    have h2 := hBm hy
    have h3 := hq' y.1
    have h4 := htqm hy
    rcases Nat.eq_zero_or_pos (U y.1).length with h0 | h0
    · have ht : (U y.1).tail.length = 0 := by simp [h0]
      rw [ht, Nat.min_zero, zero_add, add_comm 1, Nat.choose_succ_self_right]
      omega
    · have : min y.2.1.1 (U y.1).tail.length + 1 ≤ (U y.1).length := by simp; omega
      have := Nat.choose_le_choose (q y.1)
        (show min y.2.1.1 (U y.1).tail.length + 1 + q y.1 ≤ (U y.1).length + q y.1 by omega)
      omega
  have ht : PB fun n => 3 * tU n + 2 + (B n * (tP n + 2) + 2) + 2 :=
    ((((PB.const 3).mul htU).add (PB.const 2)).add ((hB.mul (htP.add (PB.const 2))).add
      (PB.const 2))).add (PB.const 2)
  have h : PolyT fun x => ((U x).foldl (PMSt_pStep' (P x) (q x) (U x).tail.length)
      (0, [1 % P x])).2 := by
    refine snd (foldl (g := fun x st a => PMSt_pStep' (P x) (q x) (U x).tail.length st a) hU
      (by fun_prop) hg ⟨_, ht, fun x k => ?_⟩)
    have hk := List.length_take_le k (U x)
    rw [PMSt_pfold_eq _ _ _ _ _ (by simp; omega)]
    obtain ⟨e1, e2, e3⟩ := PMSt_pfold_inv (P x) (q x) (hP0 x) ((U x).take k) (0, [1 % P x])
      (by simp) (by simpa using Nat.mod_lt _ (hP0 x))
    have hk' := List.length_take_le' k (U x)
    generalize ((U x).take k).foldl (PMSt_pStep (P x) (q x)) (0, [1 % P x]) = r at e1 e2 e3
    have er : len r = len r.1 + len r.2 + 2 := len_pair r.1 r.2
    have e2' : r.2.length = (((U x).take k).length + q x).choose (q x) := by rw [e2]; simp
    have l1 : len r.1 ≤ 3 * tU (len x) + 2 := by
      refine (PMSt_len_nat_le _).trans ?_
      rw [e1]
      have := (length_le_len (U x)).trans (hlU x)
      simp only [zero_add]; omega
    have l2 : len r.2 ≤ B (len x) * (tP (len x) + 2) + 2 := by
      refine (PMSt_len_list_le _ (tP (len x)) fun e he => ?_).trans ?_
      · exact (len_nat_mono (e3 e he).le).trans (hlP x)
      · rw [e2']
        have := (Nat.choose_le_choose (q x) (show ((U x).take k).length + q x ≤
          (U x).length + q x by omega)).trans (hb x)
        have := Nat.mul_le_mul_right (tP (len x) + 2) this
        omega
    omega
  refine h.congr fun x => ?_
  rw [PMSt_pfold_eq _ _ _ _ _ (by simp; omega)]
  rfl

/-- The largest `s ≤ |U|` whose dimension fits the pad. -/
private def PMSt_tU (q' : ℕ) (lpad : List Unit) (U : List ℕ) : ℕ :=
  ((List.range (U.length + 1)).filter fun s =>
    decide ((min s U.length + q').choose q' ≤ lpad.length)).getLast?.getD 0

private theorem PMSt_vecG_eq (P q : ℕ) (lpad : List Unit) (U : List ℕ) :
    vecG P q lpad U = if vdimOK q lpad U then
      phiVec P (min q lpad.length) (U.take (PMSt_tU (min q lpad.length) lpad U)) else [] := by
  unfold vecG
  split_ifs with h
  · simp only [vdimOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [min_eq_left h.1]
    have ht : PMSt_tU q lpad U = U.length := by
      unfold PMSt_tU
      rw [List.filter_eq_self.2, List.getLast?_range]
      · simp
      · intro s hs
        have : s ≤ U.length := by simpa [Nat.lt_succ_iff] using hs
        rw [min_eq_left this]
        simpa using (Nat.choose_le_choose q (by omega)).trans h.2
    rw [ht, List.take_length]
  · rfl

private theorem PMSt_tU_bound (q' : ℕ) (lpad : List Unit) (U : List ℕ) :
    ((U.take (PMSt_tU q' lpad U)).length + q').choose q' ≤ lpad.length + 1 := by
  unfold PMSt_tU
  cases h : ((List.range (U.length + 1)).filter fun s =>
      decide ((min s U.length + q').choose q' ≤ lpad.length)).getLast? with
  | none => simp
  | some t =>
    have hm := List.mem_of_getLast? h
    rw [List.mem_filter] at hm
    simp only [Option.getD_some, List.length_take]
    have := hm.2
    simp only [decide_eq_true_eq] at this
    omega

private theorem PMSt_vdimOK_eq (q : ℕ) (lpad : List Unit) (U : List ℕ) :
    vdimOK q lpad U = (decide (q ≤ lpad.length) &&
      decide ((U.length + min q lpad.length).choose (min q lpad.length) ≤ lpad.length)) := by
  unfold vdimOK
  by_cases h : q ≤ lpad.length
  · rw [min_eq_left h]
  · simp [h]

private theorem PMSt_vecG_polyT {α : Type} [Enc α] {P q : α → ℕ} {lpad : α → List Unit}
    {U : α → List ℕ} (hP : PolyT P) (hP0 : ∀ x, 0 < P x) (hq : PolyT q) (hlpad : PolyT lpad)
    (hU : PolyT U) : PolyT fun x => vecG (P x) (q x) (lpad x) (U x) := by
  have hq' : Unary fun x => min (q x) (lpad x).length := unary_min_length hq hlpad
  have hq'' : Unary fun z : α × ℕ => min (q z.1) (lpad z.1).length := Unary.comp hq' (by fun_prop)
  have htU : PolyT fun x => PMSt_tU (min (q x) (lpad x).length) (lpad x) (U x) := by
    unfold PMSt_tU
    refine optionGetD (getLast? (filter (f := fun x s => decide ((min s (U x).length +
      min (q x) (lpad x).length).choose (min (q x) (lpad x).length) ≤ (lpad x).length)) ?_
      (range (Unary.add (Unary.of_length hU) (Unary.const 1))))) (const 0)
    refine decide_le (PMSt_choose_polyT (Unary.add (unary_min_length (by fun_prop)
      (hU.comp (g := fun z : α × ℕ => z.1) (by fun_prop))) hq'') (Unary.poly hq''))
      (length (hlpad.comp (g := fun z : α × ℕ => z.1) (by fun_prop)))
  obtain ⟨tl, htl, htlm, hll⟩ := len_bound hlpad
  have hphi : PolyT fun x => phiVec (P x) (min (q x) (lpad x).length)
      ((U x).take (PMSt_tU (min (q x) (lpad x).length) (lpad x) (U x))) :=
    PMSt_phiVec_polyT hP hP0 hq' (take htU hU) (B := fun n => tl n + 1) (htl.add (PB.const 1))
      (fun a b hab => by have := htlm hab; dsimp only; omega) fun x =>
        (PMSt_tU_bound _ _ _).trans (by have := hll x; rw [len_units] at this; omega)
  have hvd : PolyT fun x => vdimOK (q x) (lpad x) (U x) := by
    refine (and' (decide_le hq (length hlpad)) (decide_le (PMSt_choose_polyT
      (Unary.add (Unary.of_length hU) hq') (Unary.poly hq')) (length hlpad))).congr fun x => ?_
    exact (PMSt_vdimOK_eq _ _ _).symm
  exact (ite' (decide_eq_true hvd) hphi (const [])).congr fun x => (PMSt_vecG_eq _ _ _ _).symm

/-! ## Gaussian elimination -/

private theorem PMSt_findIdx_eq (p : ℕ → Bool) : ∀ l : List ℕ,
    l.findIdx? p = (List.range l.length).find? fun i => p (l.getD i 0)
  | [] => rfl
  | a :: l => by
    rw [List.findIdx?_cons, List.length_cons, List.range_succ_eq_map, List.find?_cons,
      List.find?_map, PMSt_findIdx_eq p l]
    cases h : p a <;> simp [h]

private theorem PMSt_firstNZ_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => firstNZ (l x) := by
  refine (find? (f := fun x (i : ℕ) => decide ((l x).getD i 0 ≠ 0))
    (decide_ne (getD (by fun_prop) (by fun_prop) (const 0)) (const 0))
    (range (Unary.of_length hl))).congr fun x => ?_
  unfold firstNZ
  rw [PMSt_findIdx_eq]

private theorem PMSt_firstNZ_lt {l : List ℕ} {p : ℕ} (h : firstNZ l = some p) : p < l.length := by
  unfold firstNZ at h
  rw [PMSt_findIdx_eq] at h
  simpa using List.mem_of_find?_eq_some h

private theorem PMSt_lcomb_polyT {α : Type} [Enc α] {P a b : α → ℕ} {u v : α → List ℕ}
    (hP : PolyT P) (ha : PolyT a) (hb : PolyT b) (hu : PolyT u) (hv : PolyT v) :
    PolyT fun x => lcomb (P x) (a x) (u x) (b x) (v x) := by
  unfold lcomb
  have hf : PolyT fun z : α × ℕ × ℕ => (a z.1 * z.2.1 + (P z.1 - b z.1 % P z.1) * z.2.2) % P z.1 := by
    have hP' : PolyT fun z : α × ℕ × ℕ => P z.1 := hP.comp (by fun_prop)
    exact mod (add (mul (ha.comp (by fun_prop)) (by fun_prop))
      (mul (sub hP' (mod (hb.comp (by fun_prop)) hP')) (by fun_prop))) hP'
  refine (map (f := fun x (z : ℕ × ℕ) => (a x * z.1 + (P x - b x % P x) * z.2) % P x) hf
    (zip hu hv)).congr fun x => ?_
  rw [← List.map_uncurry_zip_eq_zipWith]
  rfl

/-- One reduction step. -/
private def PMSt_rStep (P : ℕ) (v : List ℕ) (r : ℕ × List ℕ) : List ℕ :=
  if v.getD r.1 0 = 0 then v else lcomb P (r.2.getD r.1 0) v (v.getD r.1 0) r.2

private theorem PMSt_lcomb_len (P a b : ℕ) (u v : List ℕ) : (lcomb P a u b v).length ≤ u.length := by
  unfold lcomb; simp

private theorem PMSt_lcomb_lt {P : ℕ} (hP : 0 < P) (a b : ℕ) (u v : List ℕ) :
    ∀ e ∈ lcomb P a u b v, e < P := by
  intro e he
  unfold lcomb at he
  rw [List.mem_iff_getElem] at he
  obtain ⟨i, hi, rfl⟩ := he
  rw [List.getElem_zipWith]
  exact Nat.mod_lt _ hP

private theorem PMSt_reduce_inv {P : ℕ} (hP : 0 < P) (v0 : List ℕ) : ∀ (rows : List (ℕ × List ℕ))
    (v : List ℕ), v.length ≤ v0.length → (v = v0 ∨ ∀ e ∈ v, e < P) →
    (rows.foldl (PMSt_rStep P) v).length ≤ v0.length ∧
      (rows.foldl (PMSt_rStep P) v = v0 ∨ ∀ e ∈ rows.foldl (PMSt_rStep P) v, e < P)
  | [], v, h1, h2 => ⟨h1, h2⟩
  | r :: rows, v, h1, h2 => by
    rw [List.foldl_cons]
    refine PMSt_reduce_inv hP v0 rows _ ?_ ?_
    · unfold PMSt_rStep; split_ifs
      · exact h1
      · exact (PMSt_lcomb_len _ _ _ _ _).trans h1
    · unfold PMSt_rStep; split_ifs
      · exact h2
      · exact Or.inr (PMSt_lcomb_lt hP _ _ _ _)

private theorem PMSt_reduceV_polyT {α : Type} [Enc α] {P : α → ℕ} {rows : α → List (ℕ × List ℕ)}
    {v : α → List ℕ} (hP : PolyT P) (hP0 : ∀ x, 0 < P x) (hr : PolyT rows) (hv : PolyT v) :
    PolyT fun x => reduceV (P x) (rows x) (v x) := by
  obtain ⟨tP, htP, -, hlP⟩ := len_bound hP
  obtain ⟨tv, htv, -, hlv⟩ := len_bound hv
  have hg : PolyT fun y : α × List ℕ × (ℕ × List ℕ) => PMSt_rStep (P y.1) y.2.1 y.2.2 := by
    unfold PMSt_rStep
    exact ite' (decide_eq (getD (by fun_prop) (by fun_prop) (const 0)) (const 0)) (by fun_prop)
      (PMSt_lcomb_polyT (hP.comp (by fun_prop)) (getD (by fun_prop) (by fun_prop) (const 0))
        (getD (by fun_prop) (by fun_prop) (const 0)) (by fun_prop) (by fun_prop))
  have ht : PB fun n => tv n + (tv n * (tP n + 2) + 2) := htv.add ((htv.mul (htP.add (PB.const 2))).add
    (PB.const 2))
  refine (foldl (g := fun x v r => PMSt_rStep (P x) v r) hr hv hg ⟨_, ht, fun x k => ?_⟩).congr
    fun x => rfl
  obtain ⟨-, h2⟩ := PMSt_reduce_inv (hP0 x) (v x) ((rows x).take k) (v x) le_rfl (Or.inl rfl)
  have h1 := (PMSt_reduce_inv (hP0 x) (v x) ((rows x).take k) (v x) le_rfl (Or.inl rfl)).1
  have hl0 := (length_le_len (v x)).trans (hlv x)
  rcases h2 with h2 | h2
  · rw [h2]; have := hlv x; omega
  · refine (PMSt_len_list_le _ (tP (len x)) fun e he => (len_nat_mono (h2 e he).le).trans
      (hlP x)).trans ?_
    have := Nat.mul_le_mul_right (tP (len x) + 2) (h1.trans hl0)
    omega

private theorem PMSt_gaussStep_eq {β : Type} (P : ℕ) (vec : β → List ℕ)
    (st : List β × List (ℕ × List ℕ)) (x : β) :
    gaussStep P vec st x = (firstNZ (reduceV P st.2 ((vec x).map (· % P)))).elim st
      fun p => (st.1 ++ [x], st.2 ++ [(p, reduceV P st.2 ((vec x).map (· % P)))]) := by
  unfold gaussStep
  cases firstNZ (reduceV P st.2 ((vec x).map (· % P))) <;> rfl

/-- The invariant of Gaussian elimination: kept members of `C`, at most `n` rows of length
`≤ V` with entries `< P` and pivots inside. -/
private def PMSt_GInv {β : Type} (P V n : ℕ) (C : List β) (st : List β × List (ℕ × List ℕ)) :
    Prop :=
  (∀ a ∈ st.1, a ∈ C) ∧ st.1.length ≤ n ∧ st.2.length ≤ n ∧
    ∀ r ∈ st.2, r.1 < r.2.length ∧ r.2.length ≤ V ∧ ∀ e ∈ r.2, e < P

private theorem PMSt_gauss_inv {β : Type} {P : ℕ} (hP : 0 < P) (vec : β → List ℕ) (V : ℕ)
    (hV : ∀ b, (vec b).length ≤ V) (C : List β) : ∀ (l : List β) (n : ℕ)
    (st : List β × List (ℕ × List ℕ)), (∀ a ∈ l, a ∈ C) → PMSt_GInv P V n C st →
    PMSt_GInv P V (n + l.length) C (l.foldl (gaussStep P vec) st)
  | [], n, st, _, h => h
  | x :: l, n, st, hl, h => by
    rw [List.foldl_cons, List.length_cons, show n + (l.length + 1) = n + 1 + l.length by omega]
    refine PMSt_gauss_inv hP vec V hV C l (n + 1) _ (fun a ha => hl a (by simp [ha])) ?_
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [PMSt_gaussStep_eq]
    cases hf : firstNZ (reduceV P st.2 ((vec x).map (· % P))) with
    | none => exact ⟨h1, show st.1.length ≤ n + 1 by omega, show st.2.length ≤ n + 1 by omega, h4⟩
    | some p =>
      refine ⟨?_, by simp; omega, by simp; omega, ?_⟩
      · intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact h1 a ha
        · rw [List.mem_singleton.1 ha]; exact hl x (by simp)
      · intro r hr
        rcases List.mem_append.1 hr with hr | hr
        · exact h4 r hr
        · rw [List.mem_singleton.1 hr]
          obtain ⟨i1, i2⟩ := PMSt_reduce_inv hP ((vec x).map (· % P)) st.2 _ le_rfl (Or.inl rfl)
          refine ⟨PMSt_firstNZ_lt hf, i1.trans (by simpa using hV x), ?_⟩
          rcases i2 with i2 | i2
          · intro e he
            unfold reduceV at he
            change e ∈ st.2.foldl (PMSt_rStep P) _ at he
            rw [i2] at he
            obtain ⟨y, -, rfl⟩ := List.mem_map.1 he
            exact Nat.mod_lt _ hP
          · exact i2

private theorem PMSt_gaussSel_polyT {α β : Type} [Enc α] [Enc β] {P : α → ℕ}
    {vec : α → β → List ℕ} {C : α → List β} (hP : PolyT P) (hP0 : ∀ x, 0 < P x)
    (hvec : PolyT fun p : α × β => vec p.1 p.2) {V : ℕ → ℕ} (hVp : PB V)
    (hV : ∀ x b, (vec x b).length ≤ V (len x)) (hC : PolyT C) :
    PolyT fun x => gaussSel (P x) (vec x) (C x) := by
  obtain ⟨tP, htP, -, hlP⟩ := len_bound hP
  obtain ⟨tC, htC, -, hlC⟩ := len_bound hC
  have hP' : PolyT fun y : α × (List β × List (ℕ × List ℕ)) × β => P y.1 := hP.comp (by fun_prop)
  have hred : PolyT fun y : α × (List β × List (ℕ × List ℕ)) × β =>
      reduceV (P y.1) y.2.1.2 ((vec y.1 y.2.2).map (· % P y.1)) :=
    PMSt_reduceV_polyT hP' (fun y => hP0 y.1) (by fun_prop)
      (map (f := fun (y : α × (List β × List (ℕ × List ℕ)) × β) (e : ℕ) => e % P y.1)
        (mod (by fun_prop) (hP.comp (by fun_prop)))
        (hvec.comp (g := fun y : α × (List β × List (ℕ × List ℕ)) × β => (y.1, y.2.2))
          (by fun_prop)))
  have hg : PolyT fun y : α × (List β × List (ℕ × List ℕ)) × β =>
      gaussStep (P y.1) (vec y.1) y.2.1 y.2.2 := by
    refine (optionElim (PMSt_firstNZ_polyT hred) (by fun_prop) ?_).congr
      fun y => (PMSt_gaussStep_eq _ _ _ _).symm
    exact prodMk (append (by fun_prop) (by fun_prop)) (append (by fun_prop) (cons' (prodMk
      (by fun_prop) (hred.comp (g := fun z : (α × (List β × List (ℕ × List ℕ)) × β) × ℕ => z.1)
        (by fun_prop))) (const [])))
  have hR : PB fun n => 3 * V n + 2 + (V n * (tP n + 2) + 2) + 2 :=
    (((((PB.const 3).mul hVp).add (PB.const 2)).add ((hVp.mul (htP.add (PB.const 2))).add
      (PB.const 2)))).add (PB.const 2)
  have ht : PB fun n => (tC n * (tC n + 2) + 2) +
      (tC n * ((3 * V n + 2 + (V n * (tP n + 2) + 2) + 2) + 2) + 2) + 2 :=
    (((htC.mul (htC.add (PB.const 2))).add (PB.const 2)).add
      ((htC.mul (hR.add (PB.const 2))).add (PB.const 2))).add (PB.const 2)
  refine fst (foldl (g := fun x st b => gaussStep (P x) (vec x) st b) hC (const ([], [])) hg
    ⟨_, ht, fun x k => ?_⟩)
  have hI := PMSt_gauss_inv (hP0 x) (vec x) (V (len x)) (hV x) (C x) ((C x).take k) 0 ([], [])
    (fun a ha => List.mem_of_mem_take ha) ⟨by simp, by simp, by simp, by simp⟩
  generalize ((C x).take k).foldl (gaussStep (P x) (vec x)) ([], []) = st at hI
  obtain ⟨h1, h2, h3, h4⟩ := hI
  have hk : (0 + ((C x).take k).length) ≤ tC (len x) := by
    have := (length_le_len (C x)).trans (hlC x)
    have := List.length_take_le' k (C x)
    omega
  have es : len st = len st.1 + len st.2 + 2 := len_pair st.1 st.2
  have l1 : len st.1 ≤ tC (len x) * (tC (len x) + 2) + 2 := by
    refine (PMSt_len_list_le _ (tC (len x)) fun a ha => (len_le_of_mem (h1 a ha)).trans
      (hlC x)).trans ?_
    have := Nat.mul_le_mul_right (tC (len x) + 2) (h2.trans hk)
    omega
  have l2 : len st.2 ≤ tC (len x) * ((3 * V (len x) + 2 + (V (len x) * (tP (len x) + 2) + 2) + 2)
      + 2) + 2 := by
    refine (PMSt_len_list_le _ (3 * V (len x) + 2 + (V (len x) * (tP (len x) + 2) + 2) + 2)
      fun r hr => ?_).trans ?_
    · obtain ⟨r1, r2, r3⟩ := h4 r hr
      have er : len r = len r.1 + len r.2 + 2 := len_pair r.1 r.2
      have a1 : len r.1 ≤ 3 * V (len x) + 2 :=
        (len_nat_mono (show r.1 ≤ V (len x) by omega)).trans (PMSt_len_nat_le _)
      have a2 : len r.2 ≤ V (len x) * (tP (len x) + 2) + 2 := by
        refine (PMSt_len_list_le _ (tP (len x)) fun e he => (len_nat_mono (r3 e he).le).trans
          (hlP x)).trans ?_
        have := Nat.mul_le_mul_right (tP (len x) + 2) r2
        omega
      omega
    · have := Nat.mul_le_mul_right ((3 * V (len x) + 2 + (V (len x) * (tP (len x) + 2) + 2) + 2)
        + 2) (h3.trans hk)
      omega
  omega

private theorem PMSt_vecG_len (P q : ℕ) (lpad : List Unit) (U : List ℕ) :
    (vecG P q lpad U).length ≤ lpad.length := by
  unfold vecG
  split_ifs with h
  · simp only [vdimOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [phiVec_length]
    exact h.2
  · simp

/-- The input of a level step. -/
private abbrev PMSt_LI : Type := List (List ℕ) × ℕ × ((PkC × ℕ) × List Unit)

theorem levG_polyT (d : ℕ) :
    PolyT fun p : List (List ℕ) × ℕ × ((PkC × ℕ) × List Unit) => levG d p.1 p.2.1 p.2.2 := by
  have hP : PolyT fun p : PMSt_LI => primeTD p.2.2.1.1.2 (pbound d p.2.2.1.1.1.2.2.1) :=
    PMSt_primeTD_polyT (by fun_prop) (PMSt_pbound_polyT d (by fun_prop))
  have hPS : PolyT fun p : PMSt_LI => psetsL d p.2.2.1.1.1.2.2.1 :=
    PMSt_psetsL_polyT d (by fun_prop)
  have hq : PolyT fun p : PMSt_LI => d * (p.2.2.1.2 - (p.2.1 + 1)) :=
    mul (const d) (sub (by fun_prop) (add (by fun_prop) (const 1)))
  have hC : PolyT fun p : PMSt_LI => firstPerUnionL (psetsL d p.2.2.1.1.1.2.2.1)
      (sortPrefL p.2.2.1.1.1.2.2.2 (extendL p.2.2.1.1.1.2.2.1.length (psetsL d p.2.2.1.1.1.2.2.1)
        p.1)) :=
    PMSt_fpu_polyT hPS (PMSt_sortPrefL_polyT (by fun_prop)
      (PMSt_extendL_polyT (Unary.of_length (by fun_prop)) hPS (by fun_prop)))
  have hvec : PolyT fun z : PMSt_LI × List ℕ =>
      vecG (primeTD z.1.2.2.1.1.2 (pbound d z.1.2.2.1.1.1.2.2.1)) (d * (z.1.2.2.1.2 - (z.1.2.1 + 1)))
        z.1.2.2.2 (uniL (psetsL d z.1.2.2.1.1.1.2.2.1) z.2) :=
    PMSt_vecG_polyT (hP.comp (g := fun z : PMSt_LI × List ℕ => z.1) (by fun_prop))
      (fun _ => PMSt_primeTD_pos _ _) (hq.comp (g := fun z : PMSt_LI × List ℕ => z.1) (by fun_prop))
      (by fun_prop) (PMSt_uniL_polyT (hPS.comp (g := fun z : PMSt_LI × List ℕ => z.1)
        (by fun_prop)) (by fun_prop))
  have h := PMSt_gaussSel_polyT (vec := fun (p : PMSt_LI) (Q : List ℕ) =>
      vecG (primeTD p.2.2.1.1.2 (pbound d p.2.2.1.1.1.2.2.1)) (d * (p.2.2.1.2 - (p.2.1 + 1)))
        p.2.2.2 (uniL (psetsL d p.2.2.1.1.1.2.2.1) Q)) hP (fun _ => PMSt_primeTD_pos _ _) hvec
    (V := fun n => n) PB.id' (fun p Q => by
      refine (PMSt_vecG_len _ _ _ _).trans ((length_le_len _).trans ?_)
      have e1 : len p = len p.1 + len p.2 + 2 := len_pair p.1 p.2
      have e2 : len p.2 = len p.2.1 + len p.2.2 + 2 := len_pair p.2.1 p.2.2
      have e3 : len p.2.2 = len p.2.2.1 + len p.2.2.2 + 2 := len_pair p.2.2.1 p.2.2.2
      omega) hC
  exact h.congr fun p => rfl

theorem rOfN_polyT (d : ℕ) : PolyT fun y : (PkC × ℕ) × List Unit => rOf d y.1.1.1 y.1.2 :=
  PMSt_rOf_polyT d (by fun_prop) (by fun_prop)

private theorem PMSt_lpadLen_polyT (d : ℕ) {α : Type} [Enc α] {j r : α → ℕ} (hj : Unary j)
    (hr : PolyT r) (hrj : ∀ x, r x ≤ j x) : PolyT fun x => lpadLen d (j x) (r x) := by
  unfold lpadLen
  have hE : Unary fun x => d * j x := Unary.mul (Unary.const d) hj
  have hr1 : Unary fun x => r x + 1 :=
    Unary.of_le (Unary.add hj (Unary.const 1)) (add hr (const 1)) fun x => by have := hrj x; omega
  have hc : PolyT fun p : α × ℕ => (d * j p.1).choose (d * p.2) :=
    PMSt_choose_polyT (E := fun p : α × ℕ => d * j p.1) (Unary.comp hE (by fun_prop))
      (by fun_prop)
  exact add (Unary.poly hE) (PMSt_foldr_max_polyT (map hc (range hr1)))

theorem lpadN_polyT (d : ℕ) : PolyT (lpadN d) := by
  have hj : Unary fun x : PkC × ℕ => min x.2 x.1.1.2.2.1.length :=
    PMSt_min_unary (by fun_prop) (by fun_prop)
  have h : PolyT fun x : PkC × ℕ => if x.2 ≤ x.1.1.2.2.1.length then
      lpadLen d (min x.2 x.1.1.2.2.1.length) (rOf d x.1.1 (min x.2 x.1.1.2.2.1.length)) else 0 :=
    ite' (decide_le (by fun_prop) (by fun_prop))
      (PMSt_lpadLen_polyT d hj (PMSt_rOf_polyT d (by fun_prop) (Unary.poly hj))
        fun x => PMSt_rOf_le d _ _) (const 0)
  refine h.congr fun x => ?_
  unfold lpadN
  split_ifs with h1
  · rw [min_eq_left h1]
  · rfl

theorem gLen_polyT (d : ℕ) : PolyT (gLen d) := by
  unfold gLen
  have hw := PMSt_wmax_polyT (t := fun t : SCT => t) id'
  have hp := PMSt_pbound_polyT d (S := fun t : SCT => t.2.2.1) (by fun_prop)
  exact add (add (mul (add (min' (by fun_prop) (by fun_prop)) (const 1))
    (add (mul (by fun_prop) hw) (const 1))) (mul (const 2) hp)) (const 2)

theorem jSel_polyT (d : ℕ) : PolyT (jSel d) := by
  unfold jSel
  exact ite' (decide_lt (by fun_prop) (PMSt_bParL_polyT d (by fun_prop))) (by fun_prop)
    (by fun_prop)

theorem localF_polyT : PolyT fun z : PkL => (z.2.map (wtL z.1.1.1.1.2.2.2)).max? :=
  PMSt_max?_polyT (map (f := fun (z : PkL) Q => wtL z.1.1.1.1.2.2.2 Q)
    (PMSt_wtL_polyT (by fun_prop) (by fun_prop)) (by fun_prop))

private theorem PMSt_dPar_polyT (d : ℕ) {α : Type} [Enc α] {j b : α → ℕ} (hj : PolyT j)
    (hb : PolyT b) : PolyT fun x => dPar d (j x) (b x) := by
  unfold dPar
  have hq : PolyT fun x => j x / b x := div hj hb
  exact pow_const (mul (const 3) (div (sub (add hj hq) (const 1)) hq)) d

private theorem PMSt_freqSetL_polyT {α : Type} [Enc α] {m D : α → ℕ} {L : α → List (List ℕ)}
    {Z : α → List ℕ} (hm : Unary m) (hD : PolyT D) (hL : PolyT L) (hZ : PolyT Z) :
    PolyT fun x => freqSetL (m x) (D x) (L x) (Z x) := by
  unfold freqSetL subLL
  have hs : PolyT fun x => (L x).filter fun Q => (Z x).all Q.contains :=
    filter (f := fun x (Q : List ℕ) => (Z x).all Q.contains)
      (all (f := fun (p : α × List ℕ) (a : ℕ) => p.2.contains a) (contains (by fun_prop)
        (by fun_prop)) (by fun_prop)) hL
  have hs' : PolyT fun p : α × ℕ => (L p.1).filter fun Q => (Z p.1).all Q.contains :=
    hs.comp (g := fun p : α × ℕ => p.1) (by fun_prop)
  refine filter (f := fun x (a : ℕ) => decide (((L x).filter fun Q => (Z x).all Q.contains).length ≤
    D x * (((L x).filter fun Q => (Z x).all Q.contains).filter fun Q => Q.contains a).length))
    ?_ (range hm)
  refine decide_le (length hs') (mul (hD.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
    (length (filter (f := fun (p : α × ℕ) (Q : List ℕ) => Q.contains p.2) ?_ hs')))
  exact contains (by fun_prop) (by fun_prop)

private theorem PMSt_capL_polyT {α : Type} [Enc α] {n : α → ℕ} {L : α → List (List ℕ)}
    (hn : PolyT n) (hL : PolyT L) : PolyT fun x => capL (n x) (L x) := by
  unfold capL
  exact filter (f := fun x (Q : List ℕ) => decide (2 ^ Q.length ≤ n x))
    (decide_le (two_pow (Unary.of_length (by fun_prop))) (by fun_prop)) hL

private theorem PMSt_len_le_log2 {a n : ℕ} (h : 2 ^ a ≤ n) : a ≤ Nat.log2 n := by
  have hn : n ≠ 0 := by have := Nat.one_le_two_pow (n := a); omega
  exact (Nat.le_log2 hn).2 h

theorem sparseIn_polyT (d : ℕ) : PolyT (sparseIn d) := by
  have hL : PolyT fun z : PkL => capL z.1.2.length z.2 := PMSt_capL_polyT (by fun_prop) (by fun_prop)
  have hD : PolyT fun z : PkL => dPar d z.1.1.2 (bParL d z.1.1.1.1.1) :=
    PMSt_dPar_polyT d (by fun_prop) (PMSt_bParL_polyT d (by fun_prop))
  have hfs : PolyT fun p : (PkL × List ℕ) × List ℕ => freqSetL p.1.1.1.1.1.1.2.2.1.length
      (dPar d p.1.1.1.1.2 (bParL d p.1.1.1.1.1.1.1)) (capL p.1.1.1.2.length p.1.1.2) p.2 :=
    PMSt_freqSetL_polyT (Unary.of_length (by fun_prop))
      (hD.comp (g := fun p : (PkL × List ℕ) × List ℕ => p.1.1) (by fun_prop))
      (hL.comp (g := fun p : (PkL × List ℕ) × List ℕ => p.1.1) (by fun_prop)) (by fun_prop)
  have hsub : PolyT fun p : PkL × List ℕ => (p.2.take (Nat.log2 p.1.1.2.length)).sublists := by
    refine PMSt_sublists_polyT (l := fun p : PkL × List ℕ => p.2.take (Nat.log2 p.1.1.2.length))
      (by fun_prop) (PB.id'.add (PB.const 1)) fun p => ?_
    have h1 : 2 ^ (p.2.take (Nat.log2 p.1.1.2.length)).length ≤ 2 ^ Nat.log2 p.1.1.2.length :=
      Nat.pow_le_pow_right (by norm_num) (List.length_take_le _ _)
    have h2 : 2 ^ Nat.log2 p.1.1.2.length ≤ p.1.1.2.length + 1 := by
      rcases Nat.eq_zero_or_pos p.1.1.2.length with h | h
      · rw [h]; simp
      · have := Nat.log2_self_le (n := p.1.1.2.length) (by omega); omega
    have h3 : p.1.1.2.length ≤ len p := by
      have e1 : len p = len p.1 + len p.2 + 2 := len_pair p.1 p.2
      have e2 : len p.1 = len p.1.1 + len p.1.2 + 2 := len_pair p.1.1 p.1.2
      have e3 : len p.1.1 = len p.1.1.1 + len p.1.1.2 + 2 := len_pair p.1.1.1 p.1.1.2
      have := length_le_len p.1.1.2
      omega
    omega
  have hf : PolyT fun p : PkL × List ℕ =>
      (((p.2.take (Nat.log2 p.1.1.2.length)).sublists.filter fun s =>
        decide (s.length < p.2.length)).map fun s => freqSetL p.1.1.1.1.1.2.2.1.length
          (dPar d p.1.1.1.2 (bParL d p.1.1.1.1.1.1)) (capL p.1.1.2.length p.1.2) s) := by
    refine map (f := fun (p : PkL × List ℕ) s => freqSetL p.1.1.1.1.1.2.2.1.length
      (dPar d p.1.1.1.2 (bParL d p.1.1.1.1.1.1)) (capL p.1.1.2.length p.1.2) s) hfs ?_
    exact filter (f := fun (p : PkL × List ℕ) (s : List ℕ) => decide (s.length < p.2.length))
      (decide_lt (by fun_prop) (by fun_prop)) hsub
  have hF := flatMap (f := fun (z : PkL) (Q : List ℕ) =>
      (((Q.take (Nat.log2 z.1.2.length)).sublists.filter fun s =>
        decide (s.length < Q.length)).map fun s => freqSetL z.1.1.1.1.2.2.1.length
          (dPar d z.1.1.2 (bParL d z.1.1.1.1.1)) (capL z.1.2.length z.2) s)) hf hL
  refine (prodMk (f := fun z : PkL => z.1.1) (by fun_prop) hF).congr fun z => ?_
  unfold sparseIn freqOutL
  congr 1
  refine List.flatMap_congr fun Q hQ => ?_
  have hQ' : 2 ^ Q.length ≤ z.1.2.length := by
    unfold capL at hQ
    simpa using (List.mem_filter.1 hQ).2
  rw [List.take_of_length_le (PMSt_len_le_log2 hQ')]

/-! ## The engine instance of a family -/

/-- A kind as a pair of numbers. -/
private def PMSt_pkc : PKind → ℕ × ℕ
  | .wt a => (0, a)
  | .first => (1, 0)
  | .chain => (2, 0)

/-- The arity of a kind. -/
private def PMSt_ar : PKind → ℕ
  | .wt _ => 1
  | .first => 2
  | .chain => 3

/-- The kind of a pair. -/
private def PMSt_dec (c : ℕ × ℕ) : PKind := if c.1 = 0 then .wt c.2 else if c.1 = 1 then .first else .chain

private theorem PMSt_dec_pkc (κ : PKind) : PMSt_dec (PMSt_pkc κ) = κ := by
  cases κ <;> rfl

/-- The table entry of a kind (with its arity). -/
private def PMSt_tabD (c : ℕ × ℕ) : List ℕ :=
  (kindTab (PMSt_dec c) (PMSt_ar (PMSt_dec c))).length :: kindTab (PMSt_dec c) (PMSt_ar (PMSt_dec c))

private theorem PMSt_tabD_polyT : PolyT PMSt_tabD := by
  have h : PolyT fun c : ℕ × ℕ => if c.1 = 0 then [2, 1, c.2 + 1] else
      if c.1 = 1 then (kindTab .first 2).length :: kindTab .first 2
      else (kindTab .chain 3).length :: kindTab .chain 3 :=
    ite' (decide_eq (by fun_prop) (const 0)) (by fun_prop)
      (ite' (decide_eq (by fun_prop) (const 1)) (const _) (const _))
  refine h.congr fun c => ?_
  unfold PMSt_tabD PMSt_dec
  split_ifs
  · simp [PMSt_ar, kindTab, kindEv, bitsOf, optCode, List.range_succ]
  · rfl
  · rfl

/-- Constraints with encoded kinds. -/
private def PMSt_encC (c : List ℕ × PKind) : List ℕ × ℕ × ℕ := (c.1, PMSt_pkc c.2)

/-- `chainCons` with encoded kinds, by index. -/
private def PMSt_chE (base : ℕ) (occ : List ℕ) : List (List ℕ × ℕ × ℕ) :=
  (List.range occ.length).map fun i =>
    if i = 0 then ([occ.getD 0 0, base], (1, 0)) else ([base + i - 1, occ.getD i 0, base + i], (2, 0))

private theorem PMSt_chainCons_map (base : ℕ) (occ : List ℕ) :
    (chainCons base occ).map PMSt_encC = PMSt_chE base occ := by
  cases occ with
  | nil => rfl
  | cons o os =>
    simp only [chainCons, PMSt_chE, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    refine congrArg₂ _ rfl (List.ext_getElem (by simp) fun k h1 h2 => ?_)
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Function.comp_apply,
      PMSt_encC, PMSt_pkc]
    have hk : k < os.length := by simpa using h1
    have e2 : base + (1 + k) = base + (k + 1) := by omega
    simp [e2, List.getElem?_eq_getElem hk]

/-- `elemConsL` with encoded kinds, by index. -/
private def PMSt_elE (sets : List (List ℕ)) (F : List ℕ) (base : ℕ) (vs : List ℕ) :
    List (List ℕ × ℕ × ℕ) :=
  (List.range vs.length).flatMap fun i => PMSt_chE
    (base + ((vs.take i).map fun v => (occOfL sets F v).length).sum) (occOfL sets F (vs.getD i 0))

private theorem PMSt_elemConsL_map (sets : List (List ℕ)) (F : List ℕ) :
    ∀ (base : ℕ) (vs : List ℕ),
      (elemConsL sets F base vs).map PMSt_encC = PMSt_elE sets F base vs := by
  intro base vs
  induction vs generalizing base with
  | nil => rfl
  | cons v vs ih =>
    rw [elemConsL, List.map_append, PMSt_chainCons_map, ih]
    simp only [PMSt_elE, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, List.take_zero, List.map_nil, List.sum_nil, add_zero, List.getD_cons_zero,
      List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ, add_assoc]

/-- The constraints of `pkCspL` with encoded kinds. -/
private def PMSt_consE (sets : List (List ℕ)) (w : List ℕ) (B : ℕ) (F : List ℕ) :
    List (List ℕ × ℕ × ℕ) :=
  ((List.range F.length).map fun i => ([i], (0, w.getD (F.getD i 0) 0 + B))) ++
    PMSt_elE sets F F.length (elemsOfL sets F)

private theorem PMSt_consE_eq (sets : List (List ℕ)) (w : List ℕ) (B : ℕ) (F : List ℕ) :
    (pkCspL sets w B F).cons.map PMSt_encC = PMSt_consE sets w B F := by
  simp only [pkCspL, List.map_append, List.map_map, PMSt_elemConsL_map, PMSt_consE]
  rfl

private theorem PMSt_consE_ar (sets : List (List ℕ)) (w : List ℕ) (B : ℕ) (F : List ℕ) :
    ∀ e ∈ PMSt_consE sets w B F, e.1.length = PMSt_ar (PMSt_dec e.2) := by
  intro e he
  simp only [PMSt_consE, PMSt_elE, PMSt_chE, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range] at he
  rcases he with ⟨i, -, rfl⟩ | ⟨i, -, k, -, rfl⟩
  · rfl
  · split_ifs <;> rfl

private theorem PMSt_cons_ar (sets : List (List ℕ)) (w : List ℕ) (B : ℕ) (F : List ℕ) :
    ∀ c ∈ (pkCspL sets w B F).cons, c.1.length = PMSt_ar c.2 := by
  intro c hc
  have := PMSt_consE_ar sets w B F (PMSt_encC c) (by
    rw [← PMSt_consE_eq]; exact List.mem_map_of_mem hc)
  simpa [PMSt_encC, PMSt_dec_pkc] using this

private theorem PMSt_toBCspU_eq (sets : List (List ℕ)) (w : List ℕ) (B : ℕ) (F : List ℕ)
    (deg : List Unit) :
    toBCspU (pkCspL sets w B F) deg =
      (((PMSt_consE sets w B F).map fun e => PMSt_tabD e.2).flatten,
        (List.replicate (pkCspL sets w B F).nv ()).map (fun _ => 2),
        (PMSt_consE sets w B F).map Prod.fst, deg) := by
  rw [← PMSt_consE_eq, List.map_map, List.map_map, List.map_replicate]
  unfold toBCspU
  congr 2
  refine List.map_congr_left fun c hc => ?_
  simp only [Function.comp_apply, PMSt_encC, PMSt_tabD, PMSt_dec_pkc, PMSt_cons_ar sets w B F c hc]

private theorem PMSt_occOfL_polyT {α : Type} [Enc α] {S : α → List (List ℕ)} {F : α → List ℕ}
    {v : α → ℕ} (hS : PolyT S) (hF : PolyT F) (hv : PolyT v) :
    PolyT fun x => occOfL (S x) (F x) (v x) := by
  unfold occOfL
  exact filter (f := fun x (i : ℕ) => ((S x).getD ((F x).getD i 0) []).contains (v x))
    (contains (by fun_prop) (getD (by fun_prop) (getD (by fun_prop) (by fun_prop) (const 0))
      (const []))) (range (Unary.of_length hF))

private theorem PMSt_elemsOfL_polyT {α : Type} [Enc α] {S : α → List (List ℕ)} {F : α → List ℕ}
    (hS : PolyT S) (hF : PolyT F) : PolyT fun x => elemsOfL (S x) (F x) := by
  unfold elemsOfL
  exact PMSt_sortN_polyT (dedup (flatMap (f := fun x (i : ℕ) => (S x).getD i [])
    (getD (by fun_prop) (by fun_prop) (const [])) hF))

private theorem PMSt_chE_polyT {α : Type} [Enc α] {b : α → ℕ} {o : α → List ℕ} (hb : PolyT b)
    (ho : PolyT o) : PolyT fun x => PMSt_chE (b x) (o x) := by
  unfold PMSt_chE
  refine map (f := fun x (i : ℕ) => if i = 0 then ([(o x).getD 0 0, b x], (1, 0)) else
    ([b x + i - 1, (o x).getD i 0, b x + i], (2, 0))) ?_ (range (Unary.of_length ho))
  exact ite' (decide_eq (by fun_prop) (const 0)) (by fun_prop)
    (prodMk (cons' (sub (add (by fun_prop) (by fun_prop)) (const 1))
      (cons' (getD (by fun_prop) (by fun_prop) (const 0)) (by fun_prop))) (const _))

/-- The tuple `(sets, w, B, F)`. -/
private abbrev PMSt_X : Type := List (List ℕ) × List ℕ × ℕ × List ℕ

private theorem PMSt_consE_polyT :
    PolyT fun X : PMSt_X => PMSt_consE X.1 X.2.1 X.2.2.1 X.2.2.2 := by
  unfold PMSt_consE PMSt_elE
  have hvs : PolyT fun X : PMSt_X => elemsOfL X.1 X.2.2.2 :=
    PMSt_elemsOfL_polyT (by fun_prop) (by fun_prop)
  have hvs' : PolyT fun p : PMSt_X × ℕ => elemsOfL p.1.1 p.1.2.2.2 :=
    hvs.comp (g := fun p : PMSt_X × ℕ => p.1) (by fun_prop)
  have hoc : PolyT fun q : (PMSt_X × ℕ) × ℕ => (occOfL q.1.1.1 q.1.1.2.2.2 q.2).length :=
    length (PMSt_occOfL_polyT (by fun_prop) (by fun_prop) (by fun_prop))
  have hbase : PolyT fun p : PMSt_X × ℕ => p.1.2.2.2.length +
      (((elemsOfL p.1.1 p.1.2.2.2).take p.2).map fun v => (occOfL p.1.1 p.1.2.2.2 v).length).sum :=
    add (by fun_prop) (sum (map (f := fun (p : PMSt_X × ℕ) v => (occOfL p.1.1 p.1.2.2.2 v).length)
      hoc (take (by fun_prop) hvs')))
  have hocc : PolyT fun p : PMSt_X × ℕ =>
      occOfL p.1.1 p.1.2.2.2 ((elemsOfL p.1.1 p.1.2.2.2).getD p.2 0) :=
    PMSt_occOfL_polyT (by fun_prop) (by fun_prop) (getD hvs' (by fun_prop) (const 0))
  have h2 := flatMap (f := fun (X : PMSt_X) (i : ℕ) => PMSt_chE (X.2.2.2.length +
      (((elemsOfL X.1 X.2.2.2).take i).map fun v => (occOfL X.1 X.2.2.2 v).length).sum)
      (occOfL X.1 X.2.2.2 ((elemsOfL X.1 X.2.2.2).getD i 0))) (PMSt_chE_polyT hbase hocc)
    (range (Unary.of_length hvs))
  have h1 : PolyT fun X : PMSt_X => (List.range X.2.2.2.length).map
      fun i => ([i], (0, X.2.1.getD (X.2.2.2.getD i 0) 0 + X.2.2.1)) :=
    map (f := fun (X : PMSt_X) (i : ℕ) => ([i], (0, X.2.1.getD (X.2.2.2.getD i 0) 0 + X.2.2.1)))
      (by fun_prop) (range (Unary.of_length (by fun_prop)))
  exact append h1 h2

private theorem PMSt_nv_unary :
    Unary fun X : PMSt_X => (pkCspL X.1 X.2.1 X.2.2.1 X.2.2.2).nv := by
  have hvs : PolyT fun X : PMSt_X => elemsOfL X.1 X.2.2.2 :=
    PMSt_elemsOfL_polyT (by fun_prop) (by fun_prop)
  have hF : Unary fun X : PMSt_X => X.2.2.2.length := Unary.of_length (by fun_prop)
  have hp : PolyT fun X : PMSt_X => (pkCspL X.1 X.2.1 X.2.2.1 X.2.2.2).nv := by
    show PolyT fun X : PMSt_X => X.2.2.2.length +
      ((elemsOfL X.1 X.2.2.2).map fun v => (occOfL X.1 X.2.2.2 v).length).sum
    exact add (by fun_prop) (sum (map (f := fun (X : PMSt_X) v => (occOfL X.1 X.2.2.2 v).length)
      (length (PMSt_occOfL_polyT (by fun_prop) (by fun_prop) (by fun_prop))) hvs))
  refine Unary.of_le (Unary.add hF (Unary.mul (Unary.of_length hvs) hF)) hp fun X => ?_
  show X.2.2.2.length + ((elemsOfL X.1 X.2.2.2).map fun v => (occOfL X.1 X.2.2.2 v).length).sum ≤ _
  have : ((elemsOfL X.1 X.2.2.2).map fun v => (occOfL X.1 X.2.2.2 v).length).sum ≤
      (elemsOfL X.1 X.2.2.2).length * X.2.2.2.length := by
    have := List.sum_le_length_nsmul ((elemsOfL X.1 X.2.2.2).map fun v =>
      (occOfL X.1 X.2.2.2 v).length) X.2.2.2.length (by
        intro y hy
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy
        unfold occOfL
        exact (List.length_filter_le _ _).trans (by simp))
    simpa using this
  omega

theorem famB_polyT : PolyT famB := by
  have hX : PolyT fun X : PMSt_X => toBCspU (pkCspL X.1 X.2.1 X.2.2.1 X.2.2.2) [] := by
    have h : PolyT fun X : PMSt_X =>
        (((PMSt_consE X.1 X.2.1 X.2.2.1 X.2.2.2).map fun e => PMSt_tabD e.2).flatten,
          (List.replicate (pkCspL X.1 X.2.1 X.2.2.1 X.2.2.2).nv ()).map (fun _ => 2),
          (PMSt_consE X.1 X.2.1 X.2.2.1 X.2.2.2).map Prod.fst, ([] : List Unit)) :=
      prodMk (flatten (map (f := fun _ (e : List ℕ × ℕ × ℕ) => PMSt_tabD e.2)
          (PMSt_tabD_polyT.comp (by fun_prop)) PMSt_consE_polyT))
        (prodMk (map (f := fun _ (_ : Unit) => 2) (const 2) PMSt_nv_unary)
          (prodMk (map (f := fun _ (e : List ℕ × ℕ × ℕ) => e.1) (by fun_prop) PMSt_consE_polyT)
            (const [])))
    exact h.congr fun X => (PMSt_toBCspU_eq _ _ _ _ _).symm
  have hB : PolyT fun z : PkF × ℕ => bigBL z.1.1.1.1.2.2.2 (z.1.2.getD z.2 []) := by
    unfold bigBL
    exact add (PMSt_wtL_polyT (by fun_prop) (getD (by fun_prop) (by fun_prop) (const [])))
      (const 1)
  have hT : PolyT fun z : PkF × ℕ => ((z.1.1.1.1.2.2.1, z.1.1.1.1.2.2.2,
      bigBL z.1.1.1.1.2.2.2 (z.1.2.getD z.2 []), z.1.2.getD z.2 []) : PMSt_X) :=
    prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk hB
      (getD (by fun_prop) (by fun_prop) (const []))))
  have hd : PolyT fun z : PkF × ℕ =>
      z.1.1.1.2.take ((z.1.1.2 + 1) * bigBL z.1.1.1.1.2.2.2 (z.1.2.getD z.2 [])) :=
    take (mul (add (by fun_prop) (const 1)) hB) (by fun_prop)
  have h := prodMk (fst (hX.comp hT)) (prodMk (fst (snd (hX.comp hT)))
    (prodMk (fst (snd (snd (hX.comp hT)))) hd))
  refine h.congr fun z => ?_
  rfl

theorem famPost_polyT : PolyT famPost := by
  unfold famPost bigBL
  exact PMSt_famBestOf_polyT (add (PMSt_wtL_polyT (by fun_prop) (by fun_prop)) (const 1))
    (by fun_prop) (by fun_prop)

theorem optMax_polyT : PolyT fun p : Option ℕ × ℕ × Option ℕ => optMax p.1 p.2.2 := by
  have h : PolyT fun p : Option ℕ × ℕ × Option ℕ =>
      p.1.elim p.2.2 (fun a => some (p.2.2.elim a (fun b => max a b))) := by
    refine optionElim (by fun_prop) (by fun_prop) ?_
    exact some' (optionElim (by fun_prop) (by fun_prop) (by fun_prop))
  refine h.congr fun p => ?_
  rcases p with ⟨_ | a, _, _ | b⟩ <;> rfl

theorem pkPrep_decSC_polyT : PolyT fun x : List Bool => pkPrep (decSC x) :=
  PMSt_pkPrep_polyT.comp decSC_polyT

theorem covPrep_polyT (d : ℕ) : PolyT (covPrep d) :=
  ((PMSt_pkPrep_polyT.comp (PMSt_covG_polyT d)).comp decCov_polyT).congr fun x => by
    simp only [covPrep, PMSt_covG_eq]

end RingCSP.Cont.Pack
