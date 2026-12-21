module

public import RingCSP.Cont.SCEngAdapt
public import RingCSP.Cont.ERuns
public import RingCSP.Cont.EExtract
public import RingCSP.Cont.SCGen

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Unif Groundwork

/-! ### Orbits with an end point -/

/-- Following `f` from `o` visits `l` and then reaches `e`. -/
private def OrbE {τ : Type} (f : τ → Option τ) : Option τ → List τ → Option τ → Prop
  | o, [], e => o = e
  | o, x :: l, e => o = some x ∧ OrbE f (f x) l e

private theorem orbE_append {τ : Type} (f : τ → Option τ) {o m e : Option τ} {l₁ l₂ : List τ}
    (h₁ : OrbE f o l₁ m) (h₂ : OrbE f m l₂ e) : OrbE f o (l₁ ++ l₂) e := by
  induction l₁ generalizing o with
  | nil => simp only [OrbE] at h₁; subst h₁; exact h₂
  | cons x l ih => exact ⟨h₁.1, ih h₁.2⟩

private theorem orbit_of_orbE {τ : Type} (f : τ → Option τ) {o : Option τ} {l : List τ}
    (h : OrbE f o l none) : Stepped.Orbit f o l := by
  induction l generalizing o with
  | nil => simp only [OrbE] at h; subst h; exact .nil
  | cons x l ih => obtain ⟨rfl, h⟩ := h; exact .cons (ih h)

/-- Transport along `g`, the end `none` becoming `E`. -/
private theorem orbE_map {τ τ' : Type} (f : τ → Option τ) (F : τ' → Option τ') (g : τ → τ') (E : Option τ')
    (hF : ∀ r, F (g r) = (f r).elim E fun t => some (g t)) :
    ∀ (l : List τ) (a : τ), OrbE f (f a) l none → OrbE F (F (g a)) (l.map g) E := by
  intro l
  induction l with
  | nil => intro a h; simp only [OrbE] at h; simp only [List.map_nil, OrbE, hF, h, Option.elim]
  | cons x l ih =>
    intro a h
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [hF, h1]; rfl, ih x h2⟩

private theorem nextBL_cons (b : ℕ) (bs : List ℕ) (x : ℕ) (r : List ℕ) :
    nextBL (b :: bs) (x :: r) = (nextBL bs r).elim
      (if x < b then some ((x + 1) :: bs.map fun _ => 0) else none) fun t => some (x :: t) := by
  simp only [nextBL, List.tail_cons, List.headD_cons]
  cases nextBL bs r <;> rfl

private theorem orbE_boundedLists (bs : List ℕ) :
    OrbE (nextBL bs) (some (bs.map fun _ => 0)) (boundedLists bs) none := by
  induction bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    -- blocks
    obtain ⟨l', hl'⟩ : ∃ l', boundedLists bs = (bs.map fun _ => 0) :: l' := by
      cases h : boundedLists bs with
      | nil => rw [h] at ih; simp [OrbE] at ih
      | cons y l' => rw [h] at ih; exact ⟨l', by rw [Option.some.inj ih.1]⟩
    have hblk : ∀ x, OrbE (nextBL (b :: bs)) (some (x :: bs.map fun _ => 0))
        ((boundedLists bs).map (x :: ·))
        (if x < b then some ((x + 1) :: bs.map fun _ => 0) else none) := by
      intro x
      rw [hl'] at ih ⊢
      refine ⟨rfl, ?_⟩
      have := orbE_map (nextBL bs) (nextBL (b :: bs)) (x :: ·)
        (if x < b then some ((x + 1) :: bs.map fun _ => 0) else none)
        (fun r => nextBL_cons b bs x r) l' (bs.map fun _ => 0) ih.2
      exact this
    have key : ∀ k x, x + k = b + 1 → 0 < k →
        OrbE (nextBL (b :: bs)) (some (x :: bs.map fun _ => 0))
          ((List.range' x k).flatMap fun x => (boundedLists bs).map (x :: ·)) none := by
      intro k
      induction k with
      | zero => intro x _ h; omega
      | succ k ihk =>
        intro x hx _
        rw [List.range'_succ, List.flatMap_cons]
        refine orbE_append _ (hblk x) ?_
        by_cases hxb : x < b
        · rw [if_pos hxb]; exact ihk (x + 1) (by omega) (by omega)
        · rw [if_neg hxb]
          have : k = 0 := by omega
          subst this
          exact rfl
    have := key (b + 1) 0 (by omega) (by omega)
    rw [← List.range_eq_range'] at this
    exact this

private theorem orbE_map' {τ τ' : Type} (f : τ → Option τ) (F : τ' → Option τ') (g : τ → τ')
    (hF : ∀ r, F (g r) = (f r).map g) :
    ∀ (l : List τ) (o e : Option τ), OrbE f o l e → OrbE F (o.map g) (l.map g) (e.map g) := by
  intro l
  induction l with
  | nil => intro o e h; simp only [OrbE] at h; subst h; rfl
  | cons x l ih =>
    intro o e h
    obtain ⟨rfl, h2⟩ := h
    refine ⟨rfl, ?_⟩
    rw [hF]; exact ih _ _ h2

private theorem firstNZ_map_range (f : ℕ → ℕ) (D : ℕ) :
    firstNZ ((List.range (D + 1)).map f) = (List.range (D + 1)).find? (fun e => f e ≠ 0) := by
  unfold firstNZ
  induction D with
  | zero => simp [List.findIdx?_cons]
  | succ D ih =>
    rw [List.range_succ, List.map_append, List.findIdx?_append, List.find?_append, ih]
    cases h : List.find? (fun e => decide (f e ≠ 0)) (List.range (D + 1)) <;> simp
    split_ifs <;> simp

private theorem wtOf_le {I : SCInst} (hwf : I.WellFormed) (i : ℕ) : I.wtOf i ≤ I.W := by
  unfold SCInst.wtOf
  rw [List.getD_eq_getElem?_getD]
  cases h : I.wt[i]? with
  | none => simp
  | some v => exact hwf.2.2 v (List.mem_of_getElem? h)

private theorem getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => right; rfl
  | some v => left; exact List.mem_of_getElem? h

private theorem subInst_wf' {I : SCInst} (hwf : I.WellFormed) (C : Finset ℕ) :
    (subInst I C).WellFormed := by
  refine ⟨by simp [subInst], ?_, ?_⟩
  · intro F hF u hu
    simp only [subInst, List.mem_map] at hF
    obtain ⟨i, -, rfl⟩ := hF
    rcases getD_mem_or I.sets i [] with h | h
    · exact hwf.2.1 _ h u hu
    · rw [h] at hu; simp at hu
  · intro w hw
    simp only [subInst, List.mem_map] at hw
    obtain ⟨i, -, rfl⟩ := hw
    exact wtOf_le hwf i

private theorem sum_range_getD_length (l : List (List ℕ)) :
    ∑ i ∈ range l.length, (l.getD i []).length = (l.map List.length).sum := by
  induction l with
  | nil => simp
  | cons F l ih =>
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    ring

private theorem no_semi (J : SCInst) (hn : ¬ J.n ≤ (J.sets.map List.length).sum)
    (σ : Fin J.n → Fin J.m) : ¬ IsSemi J σ := by
  intro hs
  apply hn
  have hsub : range J.n ⊆ (range J.m).biUnion J.setOf := by
    intro u hu
    rw [mem_range] at hu
    rw [mem_biUnion]
    exact ⟨σ ⟨u, hu⟩, mem_range.2 (σ ⟨u, hu⟩).2, hs ⟨u, hu⟩⟩
  calc J.n = (range J.n).card := (card_range _).symm
    _ ≤ ((range J.m).biUnion J.setOf).card := card_le_card hsub
    _ ≤ ∑ i ∈ range J.m, (J.setOf i).card := card_biUnion_le
    _ ≤ ∑ i ∈ range J.m, (J.sets.getD i []).length :=
        sum_le_sum fun i _ => List.toFinset_card_le _
    _ = _ := sum_range_getD_length J.sets

private theorem lowestCoeff_none (J : SCInst) (hwf : J.WellFormed)
    (hn : ¬ J.n ≤ (J.sets.map List.length).sum) (r : List ℕ) (hr : r.length = scZ J * scZ J) (D : ℕ) :
    lowestCoeff (scCsp J r) D = none := by
  unfold lowestCoeff
  rw [List.find?_eq_none]
  intro e _
  simp only [ne_eq, decide_eq_true_eq, not_not]
  rw [scCsp_coeff J hwf r hr e]
  simp only [card_eq_zero, filter_eq_empty_iff]
  intro σ _ h
  exact no_semi J hn σ h.1

private theorem mem_boundedLists {bs r : List ℕ} (h : r ∈ boundedLists bs) :
    r.length = bs.length ∧ ∀ i, r.getD i 0 ≤ bs.getD i 0 := by
  induction bs generalizing r with
  | nil => simp only [boundedLists, List.mem_singleton] at h; subst h; simp
  | cons b bs ih =>
    simp only [boundedLists, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨x, hx, r', hr', rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih hr'
    refine ⟨by simp [h1], fun i => ?_⟩
    cases i with
    | zero => simp; omega
    | succ i => simpa using h2 i

private theorem optMin_none (a : Option ℕ) : optMin a none = a := by cases a <;> rfl

private theorem foldl_filter_optMin (p : List ℕ → Bool) (h : List ℕ → Option ℕ) (l : List (List ℕ))
    (a0 : Option ℕ) :
    (l.filter p).foldl (fun a r => optMin a (h r)) a0 =
      l.foldl (fun a r => optMin a (if p r then h r else none)) a0 := by
  induction l generalizing a0 with
  | nil => rfl
  | cons x l ih =>
    by_cases hp : p x
    · simp [hp, ih]
    · simp [hp, ih, optMin_none]

private theorem foldl_optMin_none (l : List (List ℕ)) (h : List ℕ → Option ℕ) (hl : ∀ r ∈ l, h r = none) :
    l.foldl (fun a r => optMin a (h r)) none = none := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, hl x List.mem_cons_self, optMin_none]
    exact ih fun r hr => hl r (List.mem_cons_of_mem _ hr)

private theorem fold_value (J : SCInst) (hwf : J.WellFormed) (pad : List Unit) (hpad : J.n ≤ pad.length) :
    (scBL J).foldl (fun a r => optMin a (if scValidP J pad r then lowestCoeff (scCsp J r) (J.n * J.W)
      else none)) none = scSparse J := by
  unfold scSparse scGuesses
  rw [foldl_filter_optMin]
  by_cases hn : J.n ≤ (J.sets.map List.length).sum
  · have : ∀ r, scValidP J pad r = scValid J r := by
      intro r; simp [scValidP, hpad, hn]
    simp only [this]
    rfl
  · have h1 : ∀ r, scValidP J pad r = false := by
      intro r; simp [scValidP, hn]
    simp only [h1]
    rw [foldl_optMin_none _ _ (fun _ _ => by simp)]
    symm
    apply foldl_optMin_none
    intro r hr
    split_ifs
    · apply lowestCoeff_none J hwf hn
      rw [(mem_boundedLists hr).1]; simp
    · rfl

/-! ### Sizes -/

private theorem size_cons {α : Type} [HasSize α] (x : α) (l : List α) :
    size (x :: l) = size x + 1 + size l := by
  simp only [size_list, List.map_cons, List.sum_cons]; omega

private theorem size_append {α : Type} [HasSize α] (l l' : List α) :
    size (l ++ l') + 1 = size l + size l' := by
  simp only [size_list, List.map_append, List.sum_append]; omega

private theorem size_flatten_le {α : Type} [HasSize α] (L : List (List α)) :
    size L.flatten ≤ (L.map size).sum + 1 := by
  induction L with
  | nil => simp [size_list]
  | cons l L ih =>
    rw [List.flatten_cons]
    have := size_append l L.flatten
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem length_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  rw [size_list]
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem size_mem_le {α : Type} [HasSize α] {l : List α} {x : α} (h : x ∈ l) :
    size x + 1 ≤ size l := by
  rw [size_list]
  have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := fun x => size x + 1) h)
  omega

private theorem size_list_le {α : Type} [HasSize α] {l : List α} {s : ℕ} (h : ∀ x ∈ l, size x ≤ s) :
    size l ≤ l.length * (s + 1) + 1 := by
  rw [size_list]
  have : (l.map fun x => size x + 1).sum ≤ l.length * (s + 1) := by
    have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (s + 1) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact Nat.add_le_add_right (h x hx) 1)
    simpa using this
  omega

private theorem sum_size_le {α : Type} [HasSize α] (l : List α) : (l.map size).sum + 1 ≤ size l := by
  rw [size_list]
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem size_nat_le_self (x : ℕ) : size x ≤ x + 1 := by
  rw [size_nat]; have := Nat.size_le.2 (Nat.lt_two_pow_self (n := x)); omega

private theorem size_replicate {α : Type} [HasSize α] (n : ℕ) (a : α) :
    size (List.replicate n a) = n * (size a + 1) + 1 := by
  rw [size_list]; simp

private theorem size_t (t : SCT) : size t = size t.1 + size t.2.1 + size t.2.2.1 + size t.2.2.2 := by
  simp only [size_prod]; ring

private theorem size_getD_sets (t : SCT) (i : ℕ) : size ((toSC t).sets.getD i []) ≤ size t := by
  have ht := size_t t
  rcases getD_mem_or (toSC t).sets i [] with h | h
  · have := size_mem_le h
    show _ ≤ _
    have : size ((toSC t).sets.getD i []) + 1 ≤ size t.2.2.1 := this
    omega
  · rw [h]; have : size t.1 ≥ 1 := by simp
    have : size ([] : List ℕ) = 1 := rfl
    omega

private theorem size_wtOf (t : SCT) (i : ℕ) : size ((toSC t).wtOf i) ≤ size t := by
  have ht := size_t t
  unfold SCInst.wtOf
  rcases getD_mem_or (toSC t).wt i 0 with h | h
  · have := size_mem_le h
    have : size ((toSC t).wt.getD i 0) + 1 ≤ size t.2.2.2 := this
    omega
  · rw [h]; have : size t.1 ≥ 1 := by simp
    simp; omega

private theorem sum_map_range' (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ y ∈ range n, f y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

private theorem scPairs_length_le (J : SCInst) (p q : ℕ) :
    (scPairs J p q).length ≤ (J.sets.map List.length).sum := by
  unfold scPairs
  rw [List.length_flatMap]
  calc _ ≤ ((List.range J.m).map fun i => (J.sets.getD i []).length).sum := by
        refine le_trans (List.Sublist.sum_le_sum ((List.filter_sublist).map _) (fun _ _ => Nat.zero_le _)) ?_
        apply List.sum_le_sum
        intro i _
        simp only [List.length_map]
        refine (List.length_filter_le _ _).trans ?_
        rw [length_sort]
        exact List.toFinset_card_le _
    _ = _ := by rw [sum_map_range']; exact sum_range_getD_length J.sets

private theorem nv_le (J : SCInst) (r : List ℕ) :
    (scCsp J r).nv ≤ scZ J * scZ J * (J.sets.map List.length).sum := by
  show ((List.range (scZ J * scZ J)).map (scBits J r)).sum ≤ _
  have := List.sum_le_length_nsmul ((List.range (scZ J * scZ J)).map (scBits J r))
    ((J.sets.map List.length).sum) (by
      intro y hy
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
      unfold scBits blkBits
      exact (Nat.clog_le_of_le_pow (Nat.choose_le_two_pow _ _)).trans (scPairs_length_le _ _ _))
  simpa using this

private theorem scZ_le (J : SCInst) : scZ J ≤ J.n + 1 := by
  unfold scZ
  have := Nat.sqrt_le_self (Nat.sqrt J.n)
  have := Nat.sqrt_le_self J.n
  omega

private theorem sumL_le_size (L : List (List ℕ)) : (L.map List.length).sum + 1 ≤ size L := by
  have := sum_size_le L
  have : (L.map List.length).sum ≤ (L.map size).sum :=
    List.sum_le_sum fun F _ => length_le_size F
  omega

private theorem J_bounds (t : SCT) (K : List ℕ) :
    let J := subInst (toSC t) K.toFinset
    let Y := size t + scPadLen t + size K + 2
    size J.sets ≤ Y * Y ∧ size J.wt ≤ Y * Y ∧ (J.sets.map List.length).sum ≤ Y * Y ∧
      size J.nats ≤ 5 * (Y * Y) ∧ J.n + 1 ≤ Y ∧ size J.n ≤ Y ∧ size J.W ≤ Y := by
  intro J Y
  have hYdef : Y = size t + scPadLen t + size K + 2 := rfl
  have ht := size_t t
  have hKl : J.sets.length ≤ size K := by
    show ((K.toFinset.sort (· ≤ ·)).map _).length ≤ _
    rw [List.length_map, length_sort]
    exact (List.toFinset_card_le K).trans (length_le_size K)
  have hKw : J.wt.length ≤ size K := by
    show ((K.toFinset.sort (· ≤ ·)).map _).length ≤ _
    rw [List.length_map, length_sort]
    exact (List.toFinset_card_le K).trans (length_le_size K)
  have hS : size J.sets ≤ size K * (size t + 1) + 1 := by
    refine (size_list_le (s := size t) ?_).trans ?_
    · intro F hF
      simp only [J, subInst, List.mem_map] at hF
      obtain ⟨i, -, rfl⟩ := hF
      exact size_getD_sets t i
    · have := Nat.mul_le_mul_right (size t + 1) hKl; omega
  have hW : size J.wt ≤ size K * (size t + 1) + 1 := by
    refine (size_list_le (s := size t) ?_).trans ?_
    · intro w hw
      simp only [J, subInst, List.mem_map] at hw
      obtain ⟨i, -, rfl⟩ := hw
      exact size_wtOf t i
    · have := Nat.mul_le_mul_right (size t + 1) hKw; omega
  have hY : size K * (size t + 1) + 1 ≤ Y * Y := by
    have := Nat.mul_le_mul (show size K + 1 ≤ Y by omega) (show size t + 1 ≤ Y by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hpad : t.1 ≤ scPadLen t := by
    unfold scPadLen
    calc t.1 ≤ t.1 + 1 := by omega
      _ ≤ (t.1 + 1) * ((t.2.2.1.length + 1) * (t.2.1 + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have hn1 : size t.1 ≤ size t := by omega
  have hn2 : size t.2.1 ≤ size t := by omega
  have hsL := sumL_le_size J.sets
  refine ⟨by omega, by omega, by omega, ?_, by show t.1 + 1 ≤ _; omega, by show size t.1 ≤ _; omega,
    by show size t.2.1 ≤ _; omega⟩
  -- the description
  have hfl : size (J.sets.map fun F => F.length :: F).flatten ≤ 2 * size J.sets + 1 := by
    refine (size_flatten_le _).trans ?_
    rw [List.map_map]
    have h1 : ((J.sets.map (size ∘ fun F => F.length :: F))).sum ≤ (J.sets.map fun F => 2 * (size F + 1)).sum :=
      List.sum_le_sum fun F _ => by
        simp only [Function.comp_apply, size_cons]
        have := size_nat_le_self F.length
        have := length_le_size F
        omega
    have h2 : (J.sets.map fun F => 2 * (size F + 1)).sum = 2 * (J.sets.map fun F => size F + 1).sum := by
      rw [← List.sum_map_mul_left]
    have h3 : size J.sets = (J.sets.map fun F => size F + 1).sum + 1 := size_list _
    omega
  show size ([J.n, J.W, J.sets.length] ++ (J.sets.map fun F => F.length :: F).flatten ++ J.wt) ≤ _
  have e1 := size_append ([J.n, J.W, J.sets.length] ++ (J.sets.map fun F => F.length :: F).flatten) J.wt
  have e2 := size_append [J.n, J.W, J.sets.length] (J.sets.map fun F => F.length :: F).flatten
  have e3 : size [J.n, J.W, J.sets.length] = size J.n + size J.W + size J.sets.length + 4 := by
    simp only [size_list, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have e4 := size_nat_le_self J.sets.length
  have e5 : size J.n = size t.1 := rfl
  have e6 : size J.W = size t.2.1 := rfl
  have hY4 : 4 ≤ Y := by
    have : 1 ≤ size t.1 := by simp
    have : 1 ≤ size t.2.1 := by simp
    omega
  have : 4 * Y ≤ Y * Y := Nat.mul_le_mul_right _ hY4
  omega

private theorem size_take_le {α : Type} [HasSize α] (l : List α) (k : ℕ) : size (l.take k) ≤ size l := by
  have := size_append (l.take k) (l.drop k)
  rw [List.take_append_drop] at this
  have : 1 ≤ size (l.drop k) := by rw [size_list]; omega
  omega

private theorem scope_size (s : List ℕ) (N : ℕ) (hs : s.Nodup ∧ ∀ x ∈ s, x < N) :
    size s ≤ N * (N + 2) + 1 := by
  have hl : s.length ≤ N := by
    rw [← List.toFinset_card_of_nodup hs.1]
    calc s.toFinset.card ≤ (range N).card := card_le_card fun x hx =>
          mem_range.2 (hs.2 x (List.mem_toFinset.1 hx))
      _ = N := card_range N
  show size s ≤ N * (N + 1 + 1) + 1
  refine (size_list_le (s := N + 1) fun x hx => ?_).trans ?_
  · have := size_nat_le_self x; have := hs.2 x hx; omega
  · have := Nat.mul_le_mul_right (N + 1 + 1) hl; omega

private theorem poly_aux (V Y : ℕ) (hYV : Y ≤ V) (hV1 : 256 ≤ V) :
    2 * Y * (V * (V + 2) + 1 + 1) + 1 + 20 * V * V + 30 * V ≤ V * V * V * V := by
  have h1 : 2 * Y * (V * (V + 2) + 1 + 1) ≤ 2 * V * (V * (V + 2) + 1 + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hYV)
  have h2 : V * V * V * 256 ≤ V * V * V * V := Nat.mul_le_mul_left _ hV1
  have h3 : V * V * 256 ≤ V * V * V := Nat.mul_le_mul_left _ hV1
  have h4 : V * 256 ≤ V * V := Nat.mul_le_mul_left _ hV1
  have e : 2 * V * (V * (V + 2) + 1 + 1) = 2 * (V * V * V) + 4 * (V * V) + 4 * V := by ring
  have e2 : 20 * V * V = 20 * (V * V) := by ring
  omega

private theorem poly_aux2 (V Y : ℕ) (hV : V = Y * Y * (Y * Y)) : Y * Y * (Y * Y + 2) ≤ V + 2 * V := by
  have : Y * Y ≤ V := by rw [hV]; exact Nat.le_mul_self _
  rw [Nat.mul_add, ← hV]; omega

/-- The size facts of a guess loop state. -/
private theorem scB_size (t : SCT) (K : List ℕ) (r : List ℕ)
    (hr : r ∈ scBL (subInst (toSC t) K.toFinset)) :
    let J := subInst (toSC t) K.toFinset
    let Y := size t + scPadLen t + size K + 2
    size (scB J (List.replicate (scPadLen t) ()) r) + 1 ≤ Y ^ 16 ∧
      size (((subT t K, List.replicate (scPadLen t) ()), r) : GSt) + 2 ≤ Y ^ 16 := by
  intro J Y
  have hYdef : Y = size t + scPadLen t + size K + 2 := rfl
  have hJdef : J = subInst (toSC t) K.toFinset := rfl
  obtain ⟨hS, hW, hL, hN, hn, hsn, hsW⟩ := J_bounds t K
  simp only [← hYdef, ← hJdef] at hS hW hL hN hn hsn hsW
  have hY4 : 4 ≤ Y := by have : 2 ≤ size t.1 + size t.2.1 := by simp; omega
                         have := size_t t; omega
  have hz : scZ J ≤ Y := (scZ_le J).trans (by omega)
  have hzz : scZ J * scZ J ≤ Y * Y := Nat.mul_le_mul hz hz
  obtain ⟨hrl, hre⟩ := mem_boundedLists hr
  simp only [← hJdef] at hrl hre
  have e0 : subT t K = (J.n, J.W, J.sets, J.wt) := rfl
  clear_value J Y
  have hrl' : r.length ≤ Y * Y := by
    rw [hrl]; unfold scBounds; rw [List.length_map, List.length_range]; exact hzz
  have hbd : ∀ i, (scBounds J).getD i 0 ≤ Y * Y := by
    intro i
    unfold scBounds
    rw [List.getD_eq_getElem?_getD]
    by_cases hi : i < scZ J * scZ J
    · simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
      exact (scPairs_length_le _ _ _).trans hL
    · rw [List.getElem?_eq_none (by simpa using hi)]; simp
  have hrs : size r ≤ Y * Y * (Y * Y + 2) + 1 := by
    show size r ≤ Y * Y * (Y * Y + 1 + 1) + 1
    refine (size_list_le (s := Y * Y + 1) fun x hx => ?_).trans ?_
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have h0 : r.getD i 0 ≤ (scBounds J).getD i 0 := hre i
      rw [List.getD_eq_getElem _ _ hi] at h0
      have := size_nat_le_self r[i]
      have := hbd i
      omega
    · have := Nat.mul_le_mul_right (Y * Y + 1 + 1) hrl'; omega
  have hnv : (scCsp J r).nv ≤ Y * Y * (Y * Y) :=
    (nv_le J r).trans (Nat.mul_le_mul hzz hL)
  obtain ⟨V, hV⟩ : ∃ V, V = Y * Y * (Y * Y) := ⟨_, rfl⟩
  rw [← hV] at hnv
  have hYV : Y * Y ≤ V := by rw [hV]; exact Nat.le_mul_self _
  have hYV' : Y ≤ Y * Y := Nat.le_mul_of_pos_left _ (by omega)
  have hV6 : 6 * 6 * (6 * 6) ≤ V ∨ 4 * 4 * (4 * 4) ≤ V := by
    right; rw [hV]; exact Nat.mul_le_mul (Nat.mul_le_mul hY4 hY4) (Nat.mul_le_mul hY4 hY4)
  have hY16 : Y ^ 16 = V * V * V * V := by rw [hV]; ring
  have hV1 : 256 ≤ V := by rcases hV6 with h | h <;> omega
  have hpad : size (List.replicate (scPadLen t) ()) = 2 * scPadLen t + 1 := by
    rw [size_replicate]; simp; ring
  have hdat : size (scDat J r) ≤ V + Y * Y * (Y * Y + 2) + 7 * V := by
    unfold scDat
    have := size_append (r.length :: r) J.nats
    rw [size_cons] at this
    have := size_nat_le_self r.length
    omega
  have hdom : size (List.replicate (scCsp J r).nv 2) ≤ 4 * V + 1 := by
    rw [size_replicate]
    have : size (2 : ℕ) = 3 := rfl
    rw [this]; omega
  have hsc : size (scCsp J r).scopes ≤ 2 * Y * (V * (V + 2) + 1 + 1) + 1 := by
    refine (size_list_le (s := V * (V + 2) + 1) fun s hs => ?_).trans ?_
    · refine (scope_size s _ (scCsp_scopes_nodup J r s hs)).trans ?_
      have := Nat.mul_le_mul hnv (Nat.add_le_add_right hnv 2)
      omega
    · have hl : (scCsp J r).scopes.length ≤ 2 * Y := by
        show ((List.range (2 * scZ J)).map _).length ≤ _
        rw [List.length_map, List.length_range]; omega
      have := Nat.mul_le_mul_right (V * (V + 2) + 1 + 1) hl
      omega
  have hdeg : size ((List.replicate (scPadLen t) ()).take (J.n * J.W)) ≤ 2 * Y := by
    have := size_take_le (List.replicate (scPadLen t) ()) (J.n * J.W)
    omega
  -- polynomial bounds
  have hpoly := poly_aux V Y (hYV'.trans hYV) hV1
  have hYY2 := poly_aux2 V Y hV
  have h2Y : 2 * Y ≤ V := by
    have := Nat.mul_le_mul_right Y hY4
    omega
  have hVV : V ≤ V * V := Nat.le_mul_of_pos_left _ (by omega)
  have hVV' : 20 * V * V = 20 * (V * V) := Nat.mul_assoc _ _ _
  refine ⟨?_, ?_⟩
  · have e : size (scB J (List.replicate (scPadLen t) ()) r) = size (scDat J r) +
        (size (List.replicate (scCsp J r).nv 2) + (size (scCsp J r).scopes +
          size ((List.replicate (scPadLen t) ()).take (J.n * J.W)))) := by
      unfold scB; simp only [size_prod]
    rw [e, hY16]
    omega
  · have e : size (((subT t K, List.replicate (scPadLen t) ()), r) : GSt) =
        size J.n + (size J.W + (size J.sets + size J.wt)) + size (List.replicate (scPadLen t) ()) +
          size r := by
      rw [e0]; simp only [size_prod]
    rw [e, hY16, hpad]
    omega

private theorem engLam_pos (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) :
    1 ≤ engLam c ev b := by
  unfold engLam
  split
  · exact le_rfl
  · exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by unfold TsqU; positivity)))

private theorem scLamR_pos (c : ℝ) (J : SCInst) (pad : List Unit) (r : List ℕ) : 1 ≤ scLamR c J pad r := by
  unfold scLamR; split
  · exact engLam_pos c _ _
  · exact le_rfl

private theorem fold_bound (D : ℕ) (v : List ℕ → Option ℕ) (hv : ∀ r e, v r = some e → e ≤ D) :
    ∀ (l : List (List ℕ)) (a : Option ℕ), (∀ e, a = some e → e ≤ D) →
      ∀ e, l.foldl (fun a r => optMin a (v r)) a = some e → e ≤ D := by
  intro l
  induction l with
  | nil => intro a ha e h; exact ha e h
  | cons x l ih =>
    intro a ha
    apply ih
    intro e he
    simp only at he
    cases a with
    | none => exact hv x e (by simpa [optMin] using he)
    | some a' =>
      cases hvx : v x with
      | none => rw [hvx] at he; simp [optMin] at he; exact ha e (by rw [he])
      | some b =>
        rw [hvx] at he; simp only [optMin, Option.some.injEq] at he
        have := ha a' rfl; have := hv x b hvx; omega

private theorem lowestCoeff_le (P : SCCsp) (D e : ℕ) (h : lowestCoeff P D = some e) : e ≤ D := by
  unfold lowestCoeff at h
  have := List.mem_of_find?_eq_some h
  rw [List.mem_range] at this; omega

private theorem pow_step (G e' : ℕ) (hG : 2 ≤ G) : G ^ (16 * e') + 1 ≤ G ^ (16 * (e' + 1)) := by
  rw [show 16 * (e' + 1) = 16 * e' + 16 by ring, pow_add]
  have h1 : 1 ≤ G ^ (16 * e') := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 ≤ G ^ 16 := le_trans hG (Nat.le_self_pow (by norm_num) _)
  nlinarith

theorem scBodyM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ (t : SCT) (K : List ℕ), (toSC t).WellFormed →
      (∀ i ∈ K, i < (toSC t).m) →
      ∃ T S : ℕ, (scBodyM c1 cp x0).Runs ((t, List.replicate (scPadLen t) ()), K) T S
          (scSparse (subInst (toSC t) K.toFinset)) ∧
        T ≤ c * ((scBL (subInst (toSC t) K.toFinset)).map fun r =>
          (scLamR c' (subInst (toSC t) K.toFinset) (List.replicate (scPadLen t) ()) r *
            (size t + scPadLen t + size K + 2)) ^ e).sum + c ∧
        S ≤ c * ((scBL (subInst (toSC t) K.toFinset)).map fun r =>
          (scLamR c' (subInst (toSC t) K.toFinset) (List.replicate (scPadLen t) ()) r *
            (size t + scPadLen t + size K + 2)) ^ e).sum + c := by
  obtain ⟨x0, c', hc', e', hE⟩ := engM_runs c1 hc1 cp
  refine ⟨x0, c', hc', 4, 16 * (e' + 1), fun t K hwf _ => ?_⟩
  set J := subInst (toSC t) K.toFinset with hJ
  set pad := List.replicate (scPadLen t) () with hpad
  set Y := size t + scPadLen t + size K + 2 with hY
  set e := 16 * (e' + 1) with he
  set Sg := ((scBL J).map fun r => (scLamR c' J pad r * Y) ^ e).sum with hSg
  have hJsub : toSC (subT t K) = J := rfl
  have hpadl : pad.length = scPadLen t := List.length_replicate
  have hnpad : J.n ≤ pad.length := by
    rw [hpadl]; show t.1 ≤ scPadLen t
    unfold scPadLen
    calc t.1 ≤ t.1 + 1 := by omega
      _ ≤ (t.1 + 1) * ((t.2.2.1.length + 1) * (t.2.1 + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have hnW : J.n * J.W ≤ pad.length := by
    rw [hpadl]; show t.1 * t.2.1 ≤ scPadLen t
    unfold scPadLen
    calc t.1 * t.2.1 ≤ (t.1 + 1) * (t.2.1 + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (t.1 + 1) * (t.2.1 + 1) * (t.2.2.1.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := by ring
  have hbP : scBoundsP J pad = scBounds J := if_pos hnpad
  have hY2 : 2 ≤ Y := by omega
  have he16 : 16 ≤ e := by omega
  clear_value Sg e Y
  have hJwf : J.WellFormed := subInst_wf' hwf _
  -- the orbit
  let g : List ℕ → GSt := fun r => ((subT t K, pad), r)
  have horb : Stepped.Orbit (fun s : GSt => (nextBL (scBoundsP (toSC s.1.1) s.1.2) s.2).map fun r => (s.1, r))
      (some (((subT t K, pad), (scBoundsP (toSC (subT t K)) pad).map fun _ => 0) : GSt))
      ((scBL J).map g) := by
    apply orbit_of_orbE
    have := orbE_map' (nextBL (scBounds J))
      (fun s : GSt => (nextBL (scBoundsP (toSC s.1.1) s.1.2) s.2).map fun r => (s.1, r)) g
      (fun r => by simp only [g, hJsub, hbP]) (boundedLists (scBounds J))
      (some ((scBounds J).map fun _ => 0)) none (orbE_boundedLists _)
    simpa [g, hJsub, hbP, scBL] using this
  -- the body
  let vf : GSt → Option ℕ := fun x => if scValidP (toSC x.1.1) x.1.2 x.2 then
    lowestCoeff (scCsp (toSC x.1.1) x.2) ((toSC x.1.1).n * (toSC x.1.1).W) else none
  have hterm : ∀ r ∈ scBL J, (scLamR c' J pad r * Y) ^ e ≤ Sg := fun r hr => hSg ▸
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hr)
  have hkey : ∀ r, ∃ tx, r ∈ scBL J → tx ≤ (scLamR c' J pad r * Y) ^ e ∧
      (Stepped.mapOut
        (Stepped.branch (fun s : GSt => if scValidP (toSC s.1.1) s.1.2 s.2 then Sum.inl s else Sum.inr s)
          (Stepped.mapIn (fun s : GSt => scBP (toSC s.1.1) s.1.2 s.2) (engM c1 cp x0 scEv))
          (Stepped.ofFun fun _ : GSt => ([] : List ℕ)))
        firstNZ).Runs (g r) tx Sg (vf (g r)) := by
    intro r
    by_cases hr : r ∈ scBL J
    swap
    · exact ⟨0, fun h => absurd h hr⟩
    obtain ⟨hsb, hsg⟩ := scB_size t K r hr
    simp only [← hY, ← hpad, ← hJ] at hsb hsg
    have hlam := scLamR_pos c' J pad r
    have hT := hterm r hr
    generalize hlam_def : scLamR c' J pad r = lam at hlam hT ⊢
    have hG : Y ^ 16 ≤ (lam * Y) ^ e := by
      calc Y ^ 16 ≤ (lam * Y) ^ 16 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) _
        _ ≤ (lam * Y) ^ e := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) he16
    have hlY : 2 ≤ lam * Y := Nat.le_trans hY2 (Nat.le_mul_of_pos_left _ (by omega))
    rcases Bool.eq_false_or_eq_true (scValidP J pad r) with hv | hv
    · obtain ⟨tb, Sz, htb, hSz, hrun⟩ := hE scEv (scB J pad r) (scB_wf J pad r)
      rw [show engLam c' scEv (scB J pad r) = lam from (if_pos hv).symm.trans hlam_def] at htb hSz
      have hb1 : lam * (size (scB J pad r) + 1) ≤ (lam * Y) ^ 16 := by
        calc lam * (size (scB J pad r) + 1) ≤ lam ^ 16 * Y ^ 16 :=
              Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _) hsb
          _ = (lam * Y) ^ 16 := (mul_pow _ _ _).symm
      have hpw : (lam * (size (scB J pad r) + 1)) ^ e' + 1 ≤ (lam * Y) ^ e := by
        calc (lam * (size (scB J pad r) + 1)) ^ e' + 1 ≤ ((lam * Y) ^ 16) ^ e' + 1 :=
              Nat.add_le_add_right (Nat.pow_le_pow_left hb1 _) 1
          _ = (lam * Y) ^ (16 * e') + 1 := by rw [← pow_mul]
          _ ≤ _ := he ▸ pow_step _ _ hlY
      refine ⟨tb, fun _ => ⟨by omega, ?_⟩⟩
      have hval : vf (g r) = firstNZ (gf scEv (scB J pad r)) := by
        have hn : J.n ≤ (J.sets.map List.length).sum := by
          simp only [scValidP, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.2
        show (if scValidP J pad r then lowestCoeff (scCsp J r) (J.n * J.W) else none) = _
        rw [if_pos hv, gf_scB J pad r hnW hn, firstNZ_map_range]
        rfl
      rw [hval]
      apply Stepped.mapOut_runs
      have hrun' := (Stepped.mapIn_runs (f := fun s : GSt => scBP (toSC s.1.1) s.1.2 s.2) (a := g r)
        (show (engM c1 cp x0 scEv).Runs (scBP J pad r) tb Sz _ by
          rw [show scBP J pad r = scB J pad r from if_pos hnpad]; exact hrun))
      exact (Stepped.branch_runs_inl (x := g r) (by simp only [g, hJsub, hv, if_true]) hrun').mono
        le_rfl (by omega)
    · refine ⟨1, fun _ => ⟨Nat.one_le_pow _ _ (by omega), ?_⟩⟩
      have hval : vf (g r) = firstNZ [] := by
        show (if scValidP J pad r then _ else none) = _
        rw [hv]; rfl
      rw [hval]
      apply Stepped.mapOut_runs
      refine (Stepped.branch_runs_inr (y := g r) (by simp only [g, hJsub, hv]; rfl)
        (Stepped.ofFun_runs (fun _ : GSt => ([] : List ℕ)) (g r))).mono le_rfl ?_
      have : size ([] : List ℕ) = 1 := rfl
      rw [this]
      have hgr : size (g r) = size (((subT t K, pad), r) : GSt) := rfl
      have := Nat.le_max_left (size (g r)) 1
      have : 2 ^ 16 ≤ Y ^ 16 := Nat.pow_le_pow_left hY2 16
      have := max_le (show size (g r) ≤ Sg by omega) (show 1 ≤ Sg by omega)
      omega
  choose tf htf using hkey
  have hYS : Y ≤ Sg := by
    obtain ⟨r0, hr0⟩ : ∃ r0, r0 ∈ scBL J := by
      have := orbE_boundedLists (scBounds J)
      unfold scBL
      cases h : boundedLists (scBounds J) with
      | nil => rw [h] at this; exact absurd this (by simp [OrbE])
      | cons y l => exact ⟨y, List.mem_cons_self⟩
    refine le_trans ?_ (hterm r0 hr0)
    have := scLamR_pos c' J pad r0
    calc Y ≤ scLamR c' J pad r0 * Y := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_self_pow (by omega) _
  have hx : ∀ x ∈ (scBL J).map g, size x ≤ Sg := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    obtain ⟨-, hsg⟩ := scB_size t K r hr
    simp only [← hY, ← hpad] at hsg
    have := htf r hr
    have h1 : Y ^ 16 ≤ (scLamR c' J pad r * Y) ^ e := by
      have := scLamR_pos c' J pad r
      calc Y ^ 16 ≤ (scLamR c' J pad r * Y) ^ 16 :=
            Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) _
        _ ≤ _ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) he16
    have := hterm r hr
    show size (((subT t K, pad), r) : GSt) ≤ Sg
    omega
  have hc : ∀ l, l <+: (scBL J).map g →
      size (l.foldl (fun c x => optMin c (vf x)) none) ≤ Y := by
    intro l hl
    obtain ⟨l2, rfl⟩ : ∃ l2 : List (List ℕ), l = l2.map g := by
      rw [List.prefix_iff_eq_take] at hl
      exact ⟨(scBL J).take l.length, by rw [List.map_take]; exact hl⟩
    rw [List.foldl_map]
    have hb := fold_bound (J.n * J.W) (fun r => vf (g r)) (by
      intro r e0 h
      simp only [vf, g, hJsub] at h
      split_ifs at h
      exact lowestCoeff_le _ _ _ h) l2 none (by simp)
    cases hres : l2.foldl (fun a r => optMin a (vf (g r))) none with
    | none => simp; omega
    | some v0 =>
      have := hb v0 hres
      simp only [size_some, size_nat]
      have := Nat.size_le.2 (Nat.lt_two_pow_self (n := v0))
      omega
  have hR := Stepped.foldWhile_runs (a := ((t, pad), K))
    (start := fun q : SCC × List ℕ => some (((subT q.1.1 q.2, q.1.2),
      (scBoundsP (toSC (subT q.1.1 q.2)) q.1.2).map fun _ => 0) : GSt))
    (nxt := fun s : GSt => (nextBL (scBoundsP (toSC s.1.1) s.1.2) s.2).map fun r => (s.1, r))
    (M := Stepped.mapOut
        (Stepped.branch (fun s : GSt => if scValidP (toSC s.1.1) s.1.2 s.2 then Sum.inl s else Sum.inr s)
          (Stepped.mapIn (fun s : GSt => scBP (toSC s.1.1) s.1.2 s.2) (engM c1 cp x0 scEv))
          (Stepped.ofFun fun _ : GSt => ([] : List ℕ)))
        firstNZ)
    (g := fun acc _ v => optMin acc v) (c₀ := fun _ => none) horb (fun x => tf x.2) vf Sg Y Sg
    (by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact (htf r hr).2)
    hx hc
  refine ⟨((scBL J).map g |>.map fun x => tf x.2 + 1).sum, Sg + (Y + Sg) + 1, ?_, ?_, ?_⟩
  · have hv : ((scBL J).map g).foldl (fun c x => optMin c (vf x)) none = scSparse J := by
      rw [List.foldl_map]
      exact fold_value J hJwf pad hnpad
    rw [hv] at hR
    exact hR
  · rw [List.map_map]
    have : ((scBL J).map ((fun x : GSt => tf x.2 + 1) ∘ g)).sum ≤
        ((scBL J).map fun r => 2 * (scLamR c' J pad r * Y) ^ e).sum := by
      apply List.sum_le_sum
      intro r hr
      have := (htf r hr).1
      have := scLamR_pos c' J pad r
      have : 1 ≤ (scLamR c' J pad r * Y) ^ e := Nat.one_le_pow _ _ (by
        have := Nat.mul_pos (show 0 < scLamR c' J pad r by omega) (show 0 < Y by omega)
        omega)
      show tf r + 1 ≤ _
      omega
    rw [List.sum_map_mul_left, ← hSg] at this
    omega
  · omega

end RingCSP.Cont.SC
