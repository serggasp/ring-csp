module

public import RingCSP.SpaceLogW.SCWDefs
public import RingCSP.Unif.UNodeMean
public import RingCSP.WFree.PtRuns
public import RingCSP.WFree.PtSel
public import RingCSP.WFree.WCountVal
public import RingCSP.Cont.SCBodyRuns
public import RingCSP.Cont.SCEngAdapt

@[expose] public section

namespace RingCSP.SpaceLogW

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.SC RingCSP.ContSp RingCSP.WFree RingCSP.Unif

private theorem SCWBody_ptSel_deg (ev : List ℕ → ℕ → List ℕ → Option ℕ) (d o : List ℕ) (s : List (List ℕ))
    (x y : List Unit) (e : ℕ) : ptSel ev ((d, o, s, x), e) = ptSel ev ((d, o, s, y), e) := rfl

private theorem SCWBody_gfCoef_deg (ev : List ℕ → ℕ → List ℕ → Option ℕ) (d o : List ℕ) (s : List (List ℕ))
    (x y : List Unit) (e : ℕ) : gfCoef ev (d, o, s, x) e = gfCoef ev (d, o, s, y) e := rfl

private theorem SCWBody_ptLam_deg (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (d o : List ℕ) (s : List (List ℕ))
    (x y : List Unit) (e : ℕ) : ptLam c ev (d, o, s, x) e = ptLam c ev (d, o, s, y) e := by
  unfold ptLam; rw [SCWBody_ptSel_deg ev d o s x y e]

section SCWBody_helpers

open Finset

/-! ### Orbits with an end point -/

/-- Following `f` from `o` visits `l` and then reaches `e`. -/
private def SCWBody_OrbE {τ : Type} (f : τ → Option τ) : Option τ → List τ → Option τ → Prop
  | o, [], e => o = e
  | o, x :: l, e => o = some x ∧ SCWBody_OrbE f (f x) l e

private theorem SCWBody_orbE_append {τ : Type} (f : τ → Option τ) {o m e : Option τ} {l₁ l₂ : List τ}
    (h₁ : SCWBody_OrbE f o l₁ m) (h₂ : SCWBody_OrbE f m l₂ e) : SCWBody_OrbE f o (l₁ ++ l₂) e := by
  induction l₁ generalizing o with
  | nil => simp only [SCWBody_OrbE] at h₁; subst h₁; exact h₂
  | cons x l ih => exact ⟨h₁.1, ih h₁.2⟩

private theorem SCWBody_orbit_of_orbE {τ : Type} (f : τ → Option τ) {o : Option τ} {l : List τ}
    (h : SCWBody_OrbE f o l none) : Stepped.Orbit f o l := by
  induction l generalizing o with
  | nil => simp only [SCWBody_OrbE] at h; subst h; exact .nil
  | cons x l ih => obtain ⟨rfl, h⟩ := h; exact .cons (ih h)

/-- Transport along `g`, the end `none` becoming `E`. -/
private theorem SCWBody_orbE_map {τ τ' : Type} (f : τ → Option τ) (F : τ' → Option τ') (g : τ → τ') (E : Option τ')
    (hF : ∀ r, F (g r) = (f r).elim E fun t => some (g t)) :
    ∀ (l : List τ) (a : τ), SCWBody_OrbE f (f a) l none → SCWBody_OrbE F (F (g a)) (l.map g) E := by
  intro l
  induction l with
  | nil => intro a h; simp only [SCWBody_OrbE] at h; simp only [List.map_nil, SCWBody_OrbE, hF, h, Option.elim]
  | cons x l ih =>
    intro a h
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [hF, h1]; rfl, ih x h2⟩

private theorem SCWBody_nextBL_cons (b : ℕ) (bs : List ℕ) (x : ℕ) (r : List ℕ) :
    nextBL (b :: bs) (x :: r) = (nextBL bs r).elim
      (if x < b then some ((x + 1) :: bs.map fun _ => 0) else none) fun t => some (x :: t) := by
  simp only [nextBL, List.tail_cons, List.headD_cons]
  cases nextBL bs r <;> rfl

private theorem SCWBody_orbE_boundedLists (bs : List ℕ) :
    SCWBody_OrbE (nextBL bs) (some (bs.map fun _ => 0)) (boundedLists bs) none := by
  induction bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    -- blocks
    obtain ⟨l', hl'⟩ : ∃ l', boundedLists bs = (bs.map fun _ => 0) :: l' := by
      cases h : boundedLists bs with
      | nil => rw [h] at ih; simp [SCWBody_OrbE] at ih
      | cons y l' => rw [h] at ih; exact ⟨l', by rw [Option.some.inj ih.1]⟩
    have hblk : ∀ x, SCWBody_OrbE (nextBL (b :: bs)) (some (x :: bs.map fun _ => 0))
        ((boundedLists bs).map (x :: ·))
        (if x < b then some ((x + 1) :: bs.map fun _ => 0) else none) := by
      intro x
      rw [hl'] at ih ⊢
      refine ⟨rfl, ?_⟩
      have := SCWBody_orbE_map (nextBL bs) (nextBL (b :: bs)) (x :: ·)
        (if x < b then some ((x + 1) :: bs.map fun _ => 0) else none)
        (fun r => SCWBody_nextBL_cons b bs x r) l' (bs.map fun _ => 0) ih.2
      exact this
    have key : ∀ k x, x + k = b + 1 → 0 < k →
        SCWBody_OrbE (nextBL (b :: bs)) (some (x :: bs.map fun _ => 0))
          ((List.range' x k).flatMap fun x => (boundedLists bs).map (x :: ·)) none := by
      intro k
      induction k with
      | zero => intro x _ h; omega
      | succ k ihk =>
        intro x hx _
        rw [List.range'_succ, List.flatMap_cons]
        refine SCWBody_orbE_append _ (hblk x) ?_
        by_cases hxb : x < b
        · rw [if_pos hxb]; exact ihk (x + 1) (by omega) (by omega)
        · rw [if_neg hxb]
          have : k = 0 := by omega
          subst this
          exact rfl
    have := key (b + 1) 0 (by omega) (by omega)
    rw [← List.range_eq_range'] at this
    exact this

private theorem SCWBody_orbE_map' {τ τ' : Type} (f : τ → Option τ) (F : τ' → Option τ') (g : τ → τ')
    (hF : ∀ r, F (g r) = (f r).map g) :
    ∀ (l : List τ) (o e : Option τ), SCWBody_OrbE f o l e → SCWBody_OrbE F (o.map g) (l.map g) (e.map g) := by
  intro l
  induction l with
  | nil => intro o e h; simp only [SCWBody_OrbE] at h; subst h; rfl
  | cons x l ih =>
    intro o e h
    obtain ⟨rfl, h2⟩ := h
    refine ⟨rfl, ?_⟩
    rw [hF]; exact ih _ _ h2

private theorem SCWBody_firstNZ_map_range (f : ℕ → ℕ) (D : ℕ) :
    firstNZ ((List.range (D + 1)).map f) = (List.range (D + 1)).find? (fun e => f e ≠ 0) := by
  unfold firstNZ
  induction D with
  | zero => simp [List.findIdx?_cons]
  | succ D ih =>
    rw [List.range_succ, List.map_append, List.findIdx?_append, List.find?_append, ih]
    cases h : List.find? (fun e => decide (f e ≠ 0)) (List.range (D + 1)) <;> simp
    split_ifs <;> simp

private theorem SCWBody_wtOf_le {I : SCInst} (hwf : I.WellFormed) (i : ℕ) : I.wtOf i ≤ I.W := by
  unfold SCInst.wtOf
  rw [List.getD_eq_getElem?_getD]
  cases h : I.wt[i]? with
  | none => simp
  | some v => exact hwf.2.2 v (List.mem_of_getElem? h)

private theorem SCWBody_getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => right; rfl
  | some v => left; exact List.mem_of_getElem? h

private theorem SCWBody_subInst_wf' {I : SCInst} (hwf : I.WellFormed) (C : Finset ℕ) :
    (subInst I C).WellFormed := by
  refine ⟨by simp [subInst], ?_, ?_⟩
  · intro F hF u hu
    simp only [subInst, List.mem_map] at hF
    obtain ⟨i, -, rfl⟩ := hF
    rcases SCWBody_getD_mem_or I.sets i [] with h | h
    · exact hwf.2.1 _ h u hu
    · rw [h] at hu; simp at hu
  · intro w hw
    simp only [subInst, List.mem_map] at hw
    obtain ⟨i, -, rfl⟩ := hw
    exact SCWBody_wtOf_le hwf i

private theorem SCWBody_sum_range_getD_length (l : List (List ℕ)) :
    ∑ i ∈ range l.length, (l.getD i []).length = (l.map List.length).sum := by
  induction l with
  | nil => simp
  | cons F l ih =>
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    ring

private theorem SCWBody_no_semi (J : SCInst) (hn : ¬ J.n ≤ (J.sets.map List.length).sum)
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
    _ = _ := SCWBody_sum_range_getD_length J.sets

private theorem SCWBody_lowestCoeff_none (J : SCInst) (hwf : J.WellFormed)
    (hn : ¬ J.n ≤ (J.sets.map List.length).sum) (r : List ℕ) (hr : r.length = scZ J * scZ J) (D : ℕ) :
    lowestCoeff (scCsp J r) D = none := by
  unfold lowestCoeff
  rw [List.find?_eq_none]
  intro e _
  simp only [ne_eq, decide_eq_true_eq, not_not]
  rw [scCsp_coeff J hwf r hr e]
  simp only [card_eq_zero, filter_eq_empty_iff]
  intro σ _ h
  exact SCWBody_no_semi J hn σ h.1

private theorem SCWBody_mem_boundedLists {bs r : List ℕ} (h : r ∈ boundedLists bs) :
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

private theorem SCWBody_optMin_none (a : Option ℕ) : optMin a none = a := by cases a <;> rfl

private theorem SCWBody_foldl_filter_optMin (p : List ℕ → Bool) (h : List ℕ → Option ℕ) (l : List (List ℕ))
    (a0 : Option ℕ) :
    (l.filter p).foldl (fun a r => optMin a (h r)) a0 =
      l.foldl (fun a r => optMin a (if p r then h r else none)) a0 := by
  induction l generalizing a0 with
  | nil => rfl
  | cons x l ih =>
    by_cases hp : p x
    · simp [hp, ih]
    · simp [hp, ih, SCWBody_optMin_none]

private theorem SCWBody_foldl_optMin_none (l : List (List ℕ)) (h : List ℕ → Option ℕ) (hl : ∀ r ∈ l, h r = none) :
    l.foldl (fun a r => optMin a (h r)) none = none := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, hl x List.mem_cons_self, SCWBody_optMin_none]
    exact ih fun r hr => hl r (List.mem_cons_of_mem _ hr)

private theorem SCWBody_fold_value (J : SCInst) (hwf : J.WellFormed) (pad : List Unit) (hpad : J.n ≤ pad.length) :
    (scBL J).foldl (fun a r => optMin a (if scValidP J pad r then lowestCoeff (scCsp J r) (J.n * J.W)
      else none)) none = scSparse J := by
  unfold scSparse scGuesses
  rw [SCWBody_foldl_filter_optMin]
  by_cases hn : J.n ≤ (J.sets.map List.length).sum
  · have : ∀ r, scValidP J pad r = scValid J r := by
      intro r; simp [scValidP, hpad, hn]
    simp only [this]
    rfl
  · have h1 : ∀ r, scValidP J pad r = false := by
      intro r; simp [scValidP, hn]
    simp only [h1]
    rw [SCWBody_foldl_optMin_none _ _ (fun _ _ => by simp)]
    symm
    apply SCWBody_foldl_optMin_none
    intro r hr
    split_ifs
    · apply SCWBody_lowestCoeff_none J hwf hn
      rw [(SCWBody_mem_boundedLists hr).1]; simp
    · rfl

/-! ### Sizes -/

private theorem SCWBody_size_cons {α : Type} [HasSize α] (x : α) (l : List α) :
    size (x :: l) = size x + 1 + size l := by
  simp only [size_list, List.map_cons, List.sum_cons]; omega

private theorem SCWBody_size_append {α : Type} [HasSize α] (l l' : List α) :
    size (l ++ l') + 1 = size l + size l' := by
  simp only [size_list, List.map_append, List.sum_append]; omega

private theorem SCWBody_size_flatten_le {α : Type} [HasSize α] (L : List (List α)) :
    size L.flatten ≤ (L.map size).sum + 1 := by
  induction L with
  | nil => simp [size_list]
  | cons l L ih =>
    rw [List.flatten_cons]
    have := SCWBody_size_append l L.flatten
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem SCWBody_length_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  rw [size_list]
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem SCWBody_size_mem_le {α : Type} [HasSize α] {l : List α} {x : α} (h : x ∈ l) :
    size x + 1 ≤ size l := by
  rw [size_list]
  have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := fun x => size x + 1) h)
  omega

private theorem SCWBody_size_list_le {α : Type} [HasSize α] {l : List α} {s : ℕ} (h : ∀ x ∈ l, size x ≤ s) :
    size l ≤ l.length * (s + 1) + 1 := by
  rw [size_list]
  have : (l.map fun x => size x + 1).sum ≤ l.length * (s + 1) := by
    have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (s + 1) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact Nat.add_le_add_right (h x hx) 1)
    simpa using this
  omega

private theorem SCWBody_sum_size_le {α : Type} [HasSize α] (l : List α) : (l.map size).sum + 1 ≤ size l := by
  rw [size_list]
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem SCWBody_size_nat_le_self (x : ℕ) : size x ≤ x + 1 := by
  rw [size_nat]; have := Nat.size_le.2 (Nat.lt_two_pow_self (n := x)); omega

private theorem SCWBody_size_replicate {α : Type} [HasSize α] (n : ℕ) (a : α) :
    size (List.replicate n a) = n * (size a + 1) + 1 := by
  rw [size_list]; simp

private theorem SCWBody_size_t (t : SCT) : size t = size t.1 + size t.2.1 + size t.2.2.1 + size t.2.2.2 := by
  simp only [size_prod]; ring

private theorem SCWBody_size_getD_sets (t : SCT) (i : ℕ) : size ((toSC t).sets.getD i []) ≤ size t := by
  have ht := SCWBody_size_t t
  rcases SCWBody_getD_mem_or (toSC t).sets i [] with h | h
  · have := SCWBody_size_mem_le h
    show _ ≤ _
    have : size ((toSC t).sets.getD i []) + 1 ≤ size t.2.2.1 := this
    omega
  · rw [h]; have : size t.1 ≥ 1 := by simp
    have : size ([] : List ℕ) = 1 := rfl
    omega

private theorem SCWBody_size_wtOf (t : SCT) (i : ℕ) : size ((toSC t).wtOf i) ≤ size t := by
  have ht := SCWBody_size_t t
  unfold SCInst.wtOf
  rcases SCWBody_getD_mem_or (toSC t).wt i 0 with h | h
  · have := SCWBody_size_mem_le h
    have : size ((toSC t).wt.getD i 0) + 1 ≤ size t.2.2.2 := this
    omega
  · rw [h]; have : size t.1 ≥ 1 := by simp
    simp; omega

private theorem SCWBody_sum_map_range' (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ y ∈ range n, f y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

private theorem SCWBody_scPairs_length_le (J : SCInst) (p q : ℕ) :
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
    _ = _ := by rw [SCWBody_sum_map_range']; exact SCWBody_sum_range_getD_length J.sets

private theorem SCWBody_nv_le (J : SCInst) (r : List ℕ) :
    (scCsp J r).nv ≤ scZ J * scZ J * (J.sets.map List.length).sum := by
  show ((List.range (scZ J * scZ J)).map (scBits J r)).sum ≤ _
  have := List.sum_le_length_nsmul ((List.range (scZ J * scZ J)).map (scBits J r))
    ((J.sets.map List.length).sum) (by
      intro y hy
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
      unfold scBits blkBits
      exact (Nat.clog_le_of_le_pow (Nat.choose_le_two_pow _ _)).trans (SCWBody_scPairs_length_le _ _ _))
  simpa using this

private theorem SCWBody_scZ_le (J : SCInst) : scZ J ≤ J.n + 1 := by
  unfold scZ
  have := Nat.sqrt_le_self (Nat.sqrt J.n)
  have := Nat.sqrt_le_self J.n
  omega

private theorem SCWBody_sumL_le_size (L : List (List ℕ)) : (L.map List.length).sum + 1 ≤ size L := by
  have := SCWBody_sum_size_le L
  have : (L.map List.length).sum ≤ (L.map size).sum :=
    List.sum_le_sum fun F _ => SCWBody_length_le_size F
  omega

private theorem SCWBody_J_bounds (t : SCT) (K : List ℕ) (P : ℕ) (hP : t.1 ≤ P) :
    let J := subInst (toSC t) K.toFinset
    let Y := size t + P + size K + 2
    size J.sets ≤ Y * Y ∧ size J.wt ≤ Y * Y ∧ (J.sets.map List.length).sum ≤ Y * Y ∧
      size J.nats ≤ 5 * (Y * Y) ∧ J.n + 1 ≤ Y ∧ size J.n ≤ Y ∧ size J.W ≤ Y := by
  intro J Y
  have hYdef : Y = size t + P + size K + 2 := rfl
  have ht := SCWBody_size_t t
  have hKl : J.sets.length ≤ size K := by
    show ((K.toFinset.sort (· ≤ ·)).map _).length ≤ _
    rw [List.length_map, length_sort]
    exact (List.toFinset_card_le K).trans (SCWBody_length_le_size K)
  have hKw : J.wt.length ≤ size K := by
    show ((K.toFinset.sort (· ≤ ·)).map _).length ≤ _
    rw [List.length_map, length_sort]
    exact (List.toFinset_card_le K).trans (SCWBody_length_le_size K)
  have hS : size J.sets ≤ size K * (size t + 1) + 1 := by
    refine (SCWBody_size_list_le (s := size t) ?_).trans ?_
    · intro F hF
      simp only [J, subInst, List.mem_map] at hF
      obtain ⟨i, -, rfl⟩ := hF
      exact SCWBody_size_getD_sets t i
    · have := Nat.mul_le_mul_right (size t + 1) hKl; omega
  have hW : size J.wt ≤ size K * (size t + 1) + 1 := by
    refine (SCWBody_size_list_le (s := size t) ?_).trans ?_
    · intro w hw
      simp only [J, subInst, List.mem_map] at hw
      obtain ⟨i, -, rfl⟩ := hw
      exact SCWBody_size_wtOf t i
    · have := Nat.mul_le_mul_right (size t + 1) hKw; omega
  have hY : size K * (size t + 1) + 1 ≤ Y * Y := by
    have := Nat.mul_le_mul (show size K + 1 ≤ Y by omega) (show size t + 1 ≤ Y by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hpad : t.1 ≤ P := hP
  have hn1 : size t.1 ≤ size t := by omega
  have hn2 : size t.2.1 ≤ size t := by omega
  have hsL := SCWBody_sumL_le_size J.sets
  refine ⟨by omega, by omega, by omega, ?_, by show t.1 + 1 ≤ _; omega, by show size t.1 ≤ _; omega,
    by show size t.2.1 ≤ _; omega⟩
  -- the description
  have hfl : size (J.sets.map fun F => F.length :: F).flatten ≤ 2 * size J.sets + 1 := by
    refine (SCWBody_size_flatten_le _).trans ?_
    rw [List.map_map]
    have h1 : ((J.sets.map (size ∘ fun F => F.length :: F))).sum ≤ (J.sets.map fun F => 2 * (size F + 1)).sum :=
      List.sum_le_sum fun F _ => by
        simp only [Function.comp_apply, SCWBody_size_cons]
        have := SCWBody_size_nat_le_self F.length
        have := SCWBody_length_le_size F
        omega
    have h2 : (J.sets.map fun F => 2 * (size F + 1)).sum = 2 * (J.sets.map fun F => size F + 1).sum := by
      rw [← List.sum_map_mul_left]
    have h3 : size J.sets = (J.sets.map fun F => size F + 1).sum + 1 := size_list _
    omega
  show size ([J.n, J.W, J.sets.length] ++ (J.sets.map fun F => F.length :: F).flatten ++ J.wt) ≤ _
  have e1 := SCWBody_size_append ([J.n, J.W, J.sets.length] ++ (J.sets.map fun F => F.length :: F).flatten) J.wt
  have e2 := SCWBody_size_append [J.n, J.W, J.sets.length] (J.sets.map fun F => F.length :: F).flatten
  have e3 : size [J.n, J.W, J.sets.length] = size J.n + size J.W + size J.sets.length + 4 := by
    simp only [size_list, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have e4 := SCWBody_size_nat_le_self J.sets.length
  have e5 : size J.n = size t.1 := rfl
  have e6 : size J.W = size t.2.1 := rfl
  have hY4 : 4 ≤ Y := by
    have : 1 ≤ size t.1 := by simp
    have : 1 ≤ size t.2.1 := by simp
    omega
  have : 4 * Y ≤ Y * Y := Nat.mul_le_mul_right _ hY4
  omega

private theorem SCWBody_size_take_le {α : Type} [HasSize α] (l : List α) (k : ℕ) : size (l.take k) ≤ size l := by
  have := SCWBody_size_append (l.take k) (l.drop k)
  rw [List.take_append_drop] at this
  have : 1 ≤ size (l.drop k) := by rw [size_list]; omega
  omega

private theorem SCWBody_scope_size (s : List ℕ) (N : ℕ) (hs : s.Nodup ∧ ∀ x ∈ s, x < N) :
    size s ≤ N * (N + 2) + 1 := by
  have hl : s.length ≤ N := by
    rw [← List.toFinset_card_of_nodup hs.1]
    calc s.toFinset.card ≤ (range N).card := card_le_card fun x hx =>
          mem_range.2 (hs.2 x (List.mem_toFinset.1 hx))
      _ = N := card_range N
  show size s ≤ N * (N + 1 + 1) + 1
  refine (SCWBody_size_list_le (s := N + 1) fun x hx => ?_).trans ?_
  · have := SCWBody_size_nat_le_self x; have := hs.2 x hx; omega
  · have := Nat.mul_le_mul_right (N + 1 + 1) hl; omega

private theorem SCWBody_poly_aux (V Y : ℕ) (hYV : Y ≤ V) (hV1 : 256 ≤ V) :
    2 * Y * (V * (V + 2) + 1 + 1) + 1 + 20 * V * V + 30 * V ≤ V * V * V * V := by
  have h1 : 2 * Y * (V * (V + 2) + 1 + 1) ≤ 2 * V * (V * (V + 2) + 1 + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hYV)
  have h2 : V * V * V * 256 ≤ V * V * V * V := Nat.mul_le_mul_left _ hV1
  have h3 : V * V * 256 ≤ V * V * V := Nat.mul_le_mul_left _ hV1
  have h4 : V * 256 ≤ V * V := Nat.mul_le_mul_left _ hV1
  have e : 2 * V * (V * (V + 2) + 1 + 1) = 2 * (V * V * V) + 4 * (V * V) + 4 * V := by ring
  have e2 : 20 * V * V = 20 * (V * V) := by ring
  omega

private theorem SCWBody_poly_aux2 (V Y : ℕ) (hV : V = Y * Y * (Y * Y)) : Y * Y * (Y * Y + 2) ≤ V + 2 * V := by
  have : Y * Y ≤ V := by rw [hV]; exact Nat.le_mul_self _
  rw [Nat.mul_add, ← hV]; omega

private theorem SCWBody_size_unitList (pad : List Unit) : size pad = 2 * pad.length + 1 := by
  rw [size_list]
  induction pad with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, size_unit] at ih ⊢; omega

/-- The size facts of a guess loop state. -/
private theorem SCWBody_scBW_size (t : SCT) (pad : List Unit) (hP : t.1 ≤ pad.length) (K : List ℕ) (r : List ℕ)
    (hr : r ∈ scBL (subInst (toSC t) K.toFinset)) :
    let J := subInst (toSC t) K.toFinset
    let Y := size t + pad.length + size K + 2
    size (scBW J r) + 1 ≤ Y ^ 16 ∧
      size (((subT t K, pad), r) : GSt) + 2 ≤ Y ^ 16 := by
  intro J Y
  have hYdef : Y = size t + pad.length + size K + 2 := rfl
  have hJdef : J = subInst (toSC t) K.toFinset := rfl
  obtain ⟨hS, hW, hL, hN, hn, hsn, hsW⟩ := SCWBody_J_bounds t K pad.length hP
  simp only [← hYdef, ← hJdef] at hS hW hL hN hn hsn hsW
  have hY4 : 4 ≤ Y := by have : 2 ≤ size t.1 + size t.2.1 := by simp; omega
                         have := SCWBody_size_t t; omega
  have hz : scZ J ≤ Y := (SCWBody_scZ_le J).trans (by omega)
  have hzz : scZ J * scZ J ≤ Y * Y := Nat.mul_le_mul hz hz
  obtain ⟨hrl, hre⟩ := SCWBody_mem_boundedLists hr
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
      exact (SCWBody_scPairs_length_le _ _ _).trans hL
    · rw [List.getElem?_eq_none (by simpa using hi)]; simp
  have hrs : size r ≤ Y * Y * (Y * Y + 2) + 1 := by
    show size r ≤ Y * Y * (Y * Y + 1 + 1) + 1
    refine (SCWBody_size_list_le (s := Y * Y + 1) fun x hx => ?_).trans ?_
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have h0 : r.getD i 0 ≤ (scBounds J).getD i 0 := hre i
      rw [List.getD_eq_getElem _ _ hi] at h0
      have := SCWBody_size_nat_le_self r[i]
      have := hbd i
      omega
    · have := Nat.mul_le_mul_right (Y * Y + 1 + 1) hrl'; omega
  have hnv : (scCsp J r).nv ≤ Y * Y * (Y * Y) :=
    (SCWBody_nv_le J r).trans (Nat.mul_le_mul hzz hL)
  obtain ⟨V, hV⟩ : ∃ V, V = Y * Y * (Y * Y) := ⟨_, rfl⟩
  rw [← hV] at hnv
  have hYV : Y * Y ≤ V := by rw [hV]; exact Nat.le_mul_self _
  have hYV' : Y ≤ Y * Y := Nat.le_mul_of_pos_left _ (by omega)
  have hV6 : 6 * 6 * (6 * 6) ≤ V ∨ 4 * 4 * (4 * 4) ≤ V := by
    right; rw [hV]; exact Nat.mul_le_mul (Nat.mul_le_mul hY4 hY4) (Nat.mul_le_mul hY4 hY4)
  have hY16 : Y ^ 16 = V * V * V * V := by rw [hV]; ring
  have hV1 : 256 ≤ V := by rcases hV6 with h | h <;> omega
  have hpad : size pad = 2 * pad.length + 1 := SCWBody_size_unitList pad
  have hdat : size (scDat J r) ≤ V + Y * Y * (Y * Y + 2) + 7 * V := by
    unfold scDat
    have := SCWBody_size_append (r.length :: r) J.nats
    rw [SCWBody_size_cons] at this
    have := SCWBody_size_nat_le_self r.length
    omega
  have hdom : size (List.replicate (scCsp J r).nv 2) ≤ 4 * V + 1 := by
    rw [SCWBody_size_replicate]
    have : size (2 : ℕ) = 3 := rfl
    rw [this]; omega
  have hsc : size (scCsp J r).scopes ≤ 2 * Y * (V * (V + 2) + 1 + 1) + 1 := by
    refine (SCWBody_size_list_le (s := V * (V + 2) + 1) fun s hs => ?_).trans ?_
    · refine (SCWBody_scope_size s _ (scCsp_scopes_nodup J r s hs)).trans ?_
      have := Nat.mul_le_mul hnv (Nat.add_le_add_right hnv 2)
      omega
    · have hl : (scCsp J r).scopes.length ≤ 2 * Y := by
        show ((List.range (2 * scZ J)).map _).length ≤ _
        rw [List.length_map, List.length_range]; omega
      have := Nat.mul_le_mul_right (V * (V + 2) + 1 + 1) hl
      omega
  have hdeg : size ([] : List Unit) ≤ 2 * Y := by
    have : size ([] : List Unit) = 1 := rfl
    omega
  -- polynomial bounds
  have hpoly := SCWBody_poly_aux V Y (hYV'.trans hYV) hV1
  have hYY2 := SCWBody_poly_aux2 V Y hV
  have h2Y : 2 * Y ≤ V := by
    have := Nat.mul_le_mul_right Y hY4
    omega
  have hVV : V ≤ V * V := Nat.le_mul_of_pos_left _ (by omega)
  have hVV' : 20 * V * V = 20 * (V * V) := Nat.mul_assoc _ _ _
  refine ⟨?_, ?_⟩
  · have e : size (scBW J r) = size (scDat J r) +
        (size (List.replicate (scCsp J r).nv 2) + (size (scCsp J r).scopes +
          size ([] : List Unit))) := by
      unfold scBW; simp only [size_prod]
    rw [e, hY16]
    omega
  · have e : size (((subT t K, pad), r) : GSt) =
        size J.n + (size J.W + (size J.sets + size J.wt)) + size pad +
          size r := by
      rw [e0]; simp only [size_prod]
    rw [e, hY16, hpad]
    omega

private theorem SCWBody_engLam_pos (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) :
    1 ≤ engLam c ev b := by
  unfold engLam
  split
  · exact le_rfl
  · exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by unfold TsqU; positivity)))

private theorem SCWBody_scLamR_pos (c : ℝ) (J : SCInst) (pad : List Unit) (r : List ℕ) : 1 ≤ scLamR c J pad r := by
  unfold scLamR; split
  · exact SCWBody_engLam_pos c _ _
  · exact le_rfl

private theorem SCWBody_fold_bound (D : ℕ) (v : List ℕ → Option ℕ) (hv : ∀ r e, v r = some e → e ≤ D) :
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

private theorem SCWBody_lowestCoeff_le (P : SCCsp) (D e : ℕ) (h : lowestCoeff P D = some e) : e ≤ D := by
  unfold lowestCoeff at h
  have := List.mem_of_find?_eq_some h
  rw [List.mem_range] at this; omega

private theorem SCWBody_pow_step (G e' : ℕ) (hG : 2 ≤ G) : G ^ (16 * e') + 1 ≤ G ^ (16 * (e' + 1)) := by
  rw [show 16 * (e' + 1) = 16 * e' + 16 by ring, pow_add]
  have h1 : 1 ≤ G ^ (16 * e') := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 ≤ G ^ 16 := le_trans hG (Nat.le_self_pow (by norm_num) _)
  nlinarith

end SCWBody_helpers

private theorem SCWBody_fold_bound' (v : ℕ → ℕ) (k : ℕ) :
    ∀ w, (List.range k).foldl (fun c y => firstStep c y (v y)) none = some w → w < k := by
  induction k with
  | zero => intro w h; simp at h
  | succ k ih =>
    intro w h
    rw [List.range_succ, List.foldl_append] at h
    simp only [List.foldl_cons, List.foldl_nil, firstStep] at h
    split at h
    · cases h; omega
    · have := ih w h; omega

private theorem SCWBody_size_mono {x y : ℕ} (h : x ≤ y) : size x ≤ size y := by
  simp only [size_nat]; have := Nat.size_le_size h; omega

private theorem SCWBody_size_mul (a b : ℕ) : size (a * b) ≤ size a + size b := by
  simp only [size_nat]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have : a * b < 2 ^ (a.size + b.size) := by
    rw [pow_add]; exact Nat.mul_lt_mul'' ha hb
  have := Nat.size_le.2 this
  omega

private theorem SCWBody_size_succ (a : ℕ) : size (a + 1) ≤ size a + 1 := by
  simp only [size_nat]
  have ha := Nat.lt_size_self a
  have : a + 1 < 2 ^ (a.size + 1) := by rw [pow_succ]; omega
  have := Nat.size_le.2 this
  omega

private theorem SCWBody_size_N (t : SCT) : size (t.1 * t.2.1) + 2 ≤ size t := by
  have := SCWBody_size_mul t.1 t.2.1
  have := SCWBody_size_t t
  have : 1 ≤ size t.2.2.1 := by rw [size_list]; omega
  have : 1 ≤ size t.2.2.2 := by rw [size_list]; omega
  omega

/-- One guess: the degree loop `scFirstW` computes the least degree with a nonzero coefficient. -/
private theorem SCWBody_guess (c1 cp x0 : ℕ) (c' : ℝ) (e' : ℕ)
    (hE : ∀ (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp), b.WF → ∀ e : ℕ,
        ∃ t Sz : ℕ, t ≤ (ptLam c' ev b e * (size b + e + 2)) ^ e' ∧
          Sz ≤ (size b + size e + 1) ^ e' ∧
          (engPtM c1 cp x0 ev).Runs (b, e) t Sz (gfCoef ev b e))
    (t : SCT) (pad : List Unit) (K : List ℕ) (hP : t.1 ≤ pad.length)
    (r : List ℕ) (hr : r ∈ scBL (subInst (toSC t) K.toFinset))
    (hv : scValidP (subInst (toSC t) K.toFinset) pad r = true) :
    ∃ T S : ℕ, (scFirstW c1 cp x0).Runs (((subT t K, pad), r) : GSt) T S
        (lowestCoeff (scCsp (subInst (toSC t) K.toFinset) r) (t.1 * t.2.1)) ∧
      T ≤ ((scLamR c' (subInst (toSC t) K.toFinset) (List.replicate (scPadLen t) ()) r + 1) *
            (t.1 * t.2.1 + 1) * (size t + pad.length + size K + 2)) ^ (17 * (e' + 1)) ∧
      S + 1 ≤ (size t + pad.length + size K + 2) ^ (17 * (e' + 1)) := by
  obtain ⟨hsb, hsg⟩ := SCWBody_scBW_size t pad hP K r hr
  set J := subInst (toSC t) K.toFinset with hJ
  set pad0 := List.replicate (scPadLen t) () with hpad0
  set Y := size t + pad.length + size K + 2 with hY
  set N := t.1 * t.2.1 with hN
  have hJsub : toSC (subT t K) = J := rfl
  have hJN : J.n * J.W = N := rfl
  have hnpad : J.n ≤ pad.length := hP
  have hpad0l : pad0.length = scPadLen t := List.length_replicate
  have hnpad0 : J.n ≤ pad0.length := by
    rw [hpad0l]; show t.1 ≤ scPadLen t
    unfold scPadLen
    calc t.1 ≤ t.1 + 1 := by omega
      _ ≤ (t.1 + 1) * ((t.2.2.1.length + 1) * (t.2.1 + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have hnW0 : J.n * J.W ≤ pad0.length := by
    rw [hpad0l]; show t.1 * t.2.1 ≤ scPadLen t
    unfold scPadLen
    calc t.1 * t.2.1 ≤ (t.1 + 1) * (t.2.1 + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (t.1 + 1) * (t.2.1 + 1) * (t.2.2.1.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := by ring
  have hn : J.n ≤ (J.sets.map List.length).sum := by
    simp only [scValidP, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.2
  have hv0 : scValidP J pad0 r = true := by
    simp only [scValidP, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢; exact ⟨⟨hnpad0, hv.1.2⟩, hv.2⟩
  set Λ := scLamR c' J pad0 r with hΛ
  have hΛe : Λ = engLam c' scEv (scB J pad0 r) := if_pos hv0
  have hb : (scBW J r).WF := scB_wf J pad0 r
  have hb0 : (scB J pad0 r).WF := scB_wf J pad0 r
  -- the list of coefficients
  set L := gf scEv (scB J pad0 r) with hL
  have hD : (scB J pad0 r).D = N := by
    show (pad0.take (J.n * J.W)).length = _
    rw [List.length_take]; omega
  have hLlen : L.length = N + 1 := by simp [hL, gf, hD]
  have hLget : ∀ y < N + 1, L.getD y 0 = gfCoef scEv (scBW J r) y := by
    intro y hy
    rw [hL, gf, hD]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hy,
      Option.map_some, Option.getD_some]
    rfl
  have hval : lowestCoeff (scCsp J r) N = firstNZ L := by
    rw [hL, gf_scB J pad0 r hnW0 hn, SCWBody_firstNZ_map_range]; rfl
  -- the measure of one degree
  have hlam : ∀ y ≤ N, ptLam c' scEv (scBW J r) y ≤ Λ := by
    intro y hy
    have h1 : ptLam c' scEv (scBW J r) y = ptLam c' scEv (scB J pad0 r) y :=
      SCWBody_ptLam_deg c' scEv _ _ _ _ _ y
    rw [h1]
    refine (ptLam_le c' scEv (scB J pad0 r) hb0 y (by omega)).trans ?_
    rw [hΛe]
    exact max_le (SCWBody_engLam_pos _ _ _) le_rfl
  -- per degree
  have hEy := fun y => hE scEv (scBW J r) hb y
  choose tt St htt hSt hrun using hEy
  have hsN : size N + 3 ≤ Y := by
    have h := SCWBody_size_N t
    have : 1 ≤ size K := by rw [size_list]; omega
    rw [← hN] at h; omega
  set Sb := (size (scBW J r) + size N + 1) ^ e' with hSb
  set a : GSt := ((subT t K, pad), r) with ha
  have hNa : scNDeg a = N + 1 := rfl
  have hM : ∀ y < scNDeg a, (Stepped.mapIn
      (fun z : GSt × ℕ => (scBWP (toSC z.1.1.1) z.1.1.2 z.1.2, z.2))
      (engPtM c1 cp x0 scEv)).Runs (a, y) (tt y) Sb (L.getD y 0) := by
    intro y hy
    rw [hNa] at hy
    apply Stepped.mapIn_runs
    show (engPtM c1 cp x0 scEv).Runs (scBWP J pad r, y) _ _ _
    rw [show scBWP J pad r = scBW J r from if_pos hnpad, hLget y hy]
    refine (hrun y).mono le_rfl ((hSt y).trans (Nat.pow_le_pow_left ?_ _))
    have := SCWBody_size_mono (show y ≤ N by omega)
    omega
  have hc : ∀ k ≤ scNDeg a,
      size ((List.range k).foldl (fun c y => firstStep c y (L.getD y 0)) none) ≤ size N + 1 := by
    intro k hk
    rw [hNa] at hk
    cases h : (List.range k).foldl (fun c y => firstStep c y (L.getD y 0)) none with
    | none => simp
    | some w =>
      have hw := SCWBody_fold_bound' (fun y => L.getD y 0) k w h
      have := SCWBody_size_mono (show w ≤ N by omega)
      simp only [size_some]
      omega
  have hR := Stepped.foldRange_runs (N := scNDeg)
    (M := Stepped.mapIn (fun z : GSt × ℕ => (scBWP (toSC z.1.1.1) z.1.1.2 z.1.2, z.2))
      (engPtM c1 cp x0 scEv)) (g := firstStep)
    (c₀ := fun _ => none) (a := a) tt (fun y => L.getD y 0) (size N + 1) Sb hM hc
  have hfold : (List.range (scNDeg a)).foldl (fun c y => firstStep c y (L.getD y 0)) none =
      lowestCoeff (scCsp J r) N := by
    rw [hval, ← firstStep_fold L, hLlen, hNa]
  rw [hfold] at hR
  clear_value Λ L a Sb Y N J pad0
  refine ⟨_, _, hR, ?_, ?_⟩
  · -- time
    have hY4 : 4 ≤ Y := by
      have h := SCWBody_size_N t
      have : 1 ≤ size K := by rw [size_list]; omega
      omega
    have hQ1 : 1 ≤ Y ^ 16 := Nat.one_le_pow _ _ (by omega)
    have hlen : ∀ y ≤ N, size (scBW J r) + y + 2 ≤ Y ^ 17 * (N + 1) := by
      intro y hy
      have k1 := Nat.mul_le_mul_right (N + 1) hQ1
      have k2 := Nat.mul_le_mul_left (Y ^ 16) (show 1 ≤ N + 1 by omega)
      have h1 : Y ^ 16 + N + 1 ≤ 2 * (Y ^ 16 * (N + 1)) := by omega
      have h2 : 2 * (Y ^ 16 * (N + 1)) ≤ Y ^ 17 * (N + 1) := by
        rw [show Y ^ 17 * (N + 1) = Y * (Y ^ 16 * (N + 1)) by ring]
        exact Nat.mul_le_mul_right _ (show 2 ≤ Y by omega)
      omega
    set A := (Λ + 1) * (N + 1) * Y with hA
    have hA2 : 2 ≤ A := by
      have : 1 ≤ (Λ + 1) * (N + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have := Nat.mul_le_mul this (show 2 ≤ Y by omega)
      rw [one_mul] at this
      exact this
    have hBA : ∀ y ≤ N, tt y ≤ A ^ (17 * e') := by
      intro y hy
      refine (htt y).trans ?_
      rw [pow_mul]
      apply Nat.pow_le_pow_left
      calc ptLam c' scEv (scBW J r) y * (size (scBW J r) + y + 2) ≤ Λ * (Y ^ 17 * (N + 1)) :=
            Nat.mul_le_mul (hlam y hy) (hlen y hy)
        _ ≤ (Λ + 1) ^ 17 * ((N + 1) ^ 17 * Y ^ 17) := by
            have e1 : Λ ≤ (Λ + 1) ^ 17 := (Nat.le_succ Λ).trans (Nat.le_self_pow (by norm_num) _)
            have e2 : N + 1 ≤ (N + 1) ^ 17 := Nat.le_self_pow (by norm_num) _
            rw [mul_comm (Y ^ 17)]
            exact Nat.mul_le_mul e1 (Nat.mul_le_mul_right _ e2)
        _ = A ^ 17 := by rw [hA, mul_pow, mul_pow]; ring
    have hsum : ∑ y ∈ Finset.range (scNDeg a), (tt y + 1) ≤ (N + 1) * (A ^ (17 * e') + 1) := by
      rw [hNa]
      calc ∑ y ∈ Finset.range (N + 1), (tt y + 1) ≤ ∑ _y ∈ Finset.range (N + 1), (A ^ (17 * e') + 1) :=
            Finset.sum_le_sum fun y hy => Nat.add_le_add_right (hBA y (by
              rw [Finset.mem_range] at hy; omega)) 1
        _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hNA : N + 1 ≤ A := by
      have : 0 < (Λ + 1) * Y := Nat.mul_pos (by omega) (by omega)
      calc N + 1 ≤ (N + 1) * ((Λ + 1) * Y) := Nat.le_mul_of_pos_right _ this
        _ = A := by rw [hA]; ring
    have hP1 : 1 ≤ A ^ (17 * e') := Nat.one_le_pow _ _ (by omega)
    calc ∑ y ∈ Finset.range (scNDeg a), (tt y + 1) ≤ (N + 1) * (A ^ (17 * e') + 1) := hsum
      _ ≤ A * (A * A ^ (17 * e')) := Nat.mul_le_mul hNA (by
          have := Nat.mul_le_mul_right (A ^ (17 * e')) hA2
          omega)
      _ = A ^ (17 * e' + 2) := by ring
      _ ≤ A ^ (17 * (e' + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  · -- space
    have hY4 : 4 ≤ Y := by
      have h := SCWBody_size_N t
      have : 1 ≤ size K := by rw [size_list]; omega
      omega
    have hsNd : size (scNDeg a) ≤ size N + 1 := by rw [hNa]; exact SCWBody_size_succ N
    have hQ : Y ≤ Y ^ 16 := Nat.le_self_pow (by norm_num) _
    have hQ17 : Y ^ 17 = Y ^ 16 * Y := pow_succ _ _
    have hb17 : size (scBW J r) + size N + 1 ≤ Y ^ 17 := by
      rw [hQ17]; have := Nat.mul_le_mul_left (Y ^ 16) (show 2 ≤ Y by omega); omega
    have hSb : Sb ≤ Y ^ (17 * e') := by
      rw [hSb, pow_mul]; exact Nat.pow_le_pow_left hb17 _
    have hP1 : 1 ≤ Y ^ (17 * e') := Nat.one_le_pow _ _ (by omega)
    have hsplit : Y ^ (17 * (e' + 1)) = Y ^ (17 * e') * (Y ^ 16 * Y) := by
      rw [← hQ17, ← pow_add]; ring_nf
    rw [hsplit]
    have hsa : size a + 2 ≤ Y ^ 16 := hsg
    have hQ1 : 1 ≤ Y ^ 16 := Nat.one_le_pow _ _ (by omega)
    have h4 : Y ^ (17 * e') * (Y ^ 16 * 4) ≤ Y ^ (17 * e') * (Y ^ 16 * Y) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hY4)
    have h5 : Y ^ (17 * e') * (Y ^ 16 * 4) = 4 * (Y ^ (17 * e') * Y ^ 16) := by ring
    have h6 : 1 * Y ^ 16 ≤ Y ^ (17 * e') * Y ^ 16 := Nat.mul_le_mul_right _ hP1
    have h7 : Y ^ (17 * e') * 1 ≤ Y ^ (17 * e') * Y ^ 16 := Nat.mul_le_mul_left _ hQ1
    omega

/-- **C5.** The W-free sparse solver on a container `K`: `scSparse`, time polynomial in `nW` times
the engine measure (the old measure `scLamR` with the old pad, as a ghost), space polynomial in the
sizes. -/
theorem scBodyW_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ (t : SCT) (pad : List Unit) (K : List ℕ),
      (toSC t).WellFormed → (∀ i ∈ K, i < (toSC t).m) → t.1 ≤ pad.length →
      ∃ T S : ℕ, (scBodyW c1 cp x0).Runs ((t, pad), K) T S
          (scSparse (subInst (toSC t) K.toFinset)) ∧
        T ≤ c * ((scBL (subInst (toSC t) K.toFinset)).map fun r =>
          ((scLamR c' (subInst (toSC t) K.toFinset) (List.replicate (scPadLen t) ()) r + 1) *
            (t.1 * t.2.1 + 1) * (size t + pad.length + size K + 2)) ^ e).sum + c ∧
        S ≤ c * (size t + pad.length + size K + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', e', hE⟩ := engPtM_runs c1 hc1 cp
  refine ⟨x0, hx0, c', hc', 4, 17 * (e' + 1), fun t pad K hwf _ hP => ?_⟩
  set J := subInst (toSC t) K.toFinset with hJ
  set pad0 := List.replicate (scPadLen t) () with hpad0
  set Y := size t + pad.length + size K + 2 with hY
  set e := 17 * (e' + 1) with he
  set Sg := ((scBL J).map fun r => ((scLamR c' J pad0 r + 1) * (t.1 * t.2.1 + 1) * Y) ^ e).sum
    with hSg
  have hJsub : toSC (subT t K) = J := rfl
  have hnpad : J.n ≤ pad.length := hP
  have hbP : scBoundsP J pad = scBounds J := if_pos hnpad
  have hY2 : 2 ≤ Y := by omega
  have hYe : Y ^ 16 ≤ Y ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  have hsN : size (t.1 * t.2.1) + 2 ≤ size t := SCWBody_size_N t
  set Sm := Y ^ e with hSm
  have hJwf : J.WellFormed := SCWBody_subInst_wf' hwf _
  -- the orbit
  let g : List ℕ → GSt := fun r => ((subT t K, pad), r)
  have horb : Stepped.Orbit (fun s : GSt => (nextBL (scBoundsP (toSC s.1.1) s.1.2) s.2).map fun r => (s.1, r))
      (some (((subT t K, pad), (scBoundsP (toSC (subT t K)) pad).map fun _ => 0) : GSt))
      ((scBL J).map g) := by
    apply SCWBody_orbit_of_orbE
    have := SCWBody_orbE_map' (nextBL (scBounds J))
      (fun s : GSt => (nextBL (scBoundsP (toSC s.1.1) s.1.2) s.2).map fun r => (s.1, r)) g
      (fun r => by simp only [g, hJsub, hbP]) (boundedLists (scBounds J))
      (some ((scBounds J).map fun _ => 0)) none (SCWBody_orbE_boundedLists _)
    simpa [g, hJsub, hbP, scBL] using this
  -- the body
  let vf : GSt → Option ℕ := fun x => if scValidP (toSC x.1.1) x.1.2 x.2 then
    lowestCoeff (scCsp (toSC x.1.1) x.2) ((toSC x.1.1).n * (toSC x.1.1).W) else none
  have hkey : ∀ r, ∃ tx, r ∈ scBL J →
      tx ≤ ((scLamR c' J pad0 r + 1) * (t.1 * t.2.1 + 1) * Y) ^ e ∧
      (Stepped.branch (fun s : GSt => if scValidP (toSC s.1.1) s.1.2 s.2 then Sum.inl s else Sum.inr s)
        (scFirstW c1 cp x0)
        (Stepped.ofFun fun _ : GSt => (none : Option ℕ))).Runs (g r) tx Sm (vf (g r)) := by
    intro r
    by_cases hr : r ∈ scBL J
    swap
    · exact ⟨0, fun h => absurd h hr⟩
    obtain ⟨-, hsg⟩ := SCWBody_scBW_size t pad hP K r hr
    simp only [← hY] at hsg
    rcases Bool.eq_false_or_eq_true (scValidP J pad r) with hv | hv
    · obtain ⟨T, S, hrun, hT, hS⟩ := SCWBody_guess c1 cp x0 c' e' hE t pad K hP r hr hv
      refine ⟨T, fun _ => ⟨hT, ?_⟩⟩
      have hval : vf (g r) = lowestCoeff (scCsp J r) (t.1 * t.2.1) := by
        show (if scValidP J pad r then lowestCoeff (scCsp J r) (J.n * J.W) else none) = _
        rw [if_pos hv]; rfl
      rw [hval]
      exact (Stepped.branch_runs_inl (x := g r) (by simp only [g, hJsub, hv, if_true]) hrun).mono
        le_rfl hS
    · refine ⟨1, fun _ => ⟨Nat.one_le_pow _ _ ?_, ?_⟩⟩
      · have := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos (scLamR c' J pad0 r))
          (Nat.succ_pos (t.1 * t.2.1))) (show 0 < Y by omega)
        exact this
      have hval : vf (g r) = none := by
        show (if scValidP J pad r then _ else none) = _
        rw [hv]; rfl
      rw [hval]
      refine (Stepped.branch_runs_inr (y := g r) (by simp only [g, hJsub, hv]; rfl)
        (Stepped.ofFun_runs (fun _ : GSt => (none : Option ℕ)) (g r))).mono le_rfl ?_
      have : size (none : Option ℕ) = 1 := rfl
      rw [this]
      have hgr : size (g r) = size (((subT t K, pad), r) : GSt) := rfl
      have : 2 ^ 16 ≤ Y ^ 16 := Nat.pow_le_pow_left hY2 16
      have := max_le (show size (g r) ≤ Sm - 2 by omega) (show 1 ≤ Sm - 2 by omega)
      omega
  choose tf htf using hkey
  have hx : ∀ x ∈ (scBL J).map g, size x ≤ Sm := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    obtain ⟨-, hsg⟩ := SCWBody_scBW_size t pad hP K r hr
    simp only [← hY] at hsg
    show size (((subT t K, pad), r) : GSt) ≤ Sm
    omega
  have hc : ∀ l, l <+: (scBL J).map g →
      size (l.foldl (fun c x => optMin c (vf x)) none) ≤ Y := by
    intro l hl
    obtain ⟨l2, rfl⟩ : ∃ l2 : List (List ℕ), l = l2.map g := by
      rw [List.prefix_iff_eq_take] at hl
      exact ⟨(scBL J).take l.length, by rw [List.map_take]; exact hl⟩
    rw [List.foldl_map]
    have hb := SCWBody_fold_bound (J.n * J.W) (fun r => vf (g r)) (by
      intro r e0 h
      simp only [vf, g, hJsub] at h
      split_ifs at h
      exact SCWBody_lowestCoeff_le _ _ _ h) l2 none (by simp)
    cases hres : l2.foldl (fun a r => optMin a (vf (g r))) none with
    | none => simp; omega
    | some v0 =>
      have := hb v0 hres
      have := SCWBody_size_mono this
      have : size (J.n * J.W) = size (t.1 * t.2.1) := rfl
      simp only [size_some]
      omega
  have hR := Stepped.foldWhile_runs (a := ((t, pad), K))
    (start := fun q : SCC × List ℕ => some (((subT q.1.1 q.2, q.1.2),
      (scBoundsP (toSC (subT q.1.1 q.2)) q.1.2).map fun _ => 0) : GSt))
    (nxt := fun s : GSt => (nextBL (scBoundsP (toSC s.1.1) s.1.2) s.2).map fun r => (s.1, r))
    (M := Stepped.branch (fun s : GSt => if scValidP (toSC s.1.1) s.1.2 s.2 then Sum.inl s else Sum.inr s)
        (scFirstW c1 cp x0)
        (Stepped.ofFun fun _ : GSt => (none : Option ℕ)))
    (g := fun acc _ v => optMin acc v) (c₀ := fun _ => none) horb (fun x => tf x.2) vf Sm Y Sm
    (by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact (htf r hr).2)
    hx hc
  refine ⟨((scBL J).map g |>.map fun x => tf x.2 + 1).sum, Sm + (Y + Sm) + 1, ?_, ?_, ?_⟩
  · have hv : ((scBL J).map g).foldl (fun c x => optMin c (vf x)) none = scSparse J := by
      rw [List.foldl_map]
      exact SCWBody_fold_value J hJwf pad hnpad
    rw [hv] at hR
    exact hR
  · rw [List.map_map]
    have : ((scBL J).map ((fun x : GSt => tf x.2 + 1) ∘ g)).sum ≤
        ((scBL J).map fun r => 2 * ((scLamR c' J pad0 r + 1) * (t.1 * t.2.1 + 1) * Y) ^ e).sum := by
      apply List.sum_le_sum
      intro r hr
      have := (htf r hr).1
      have : 1 ≤ ((scLamR c' J pad0 r + 1) * (t.1 * t.2.1 + 1) * Y) ^ e := Nat.one_le_pow _ _ (by
        have := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos (scLamR c' J pad0 r))
          (Nat.succ_pos (t.1 * t.2.1))) (show 0 < Y by omega)
        exact this)
      show tf r + 1 ≤ _
      omega
    rw [List.sum_map_mul_left, ← hSg] at this
    omega
  · have hY1 : Y ≤ Sm := (Nat.le_self_pow (by norm_num) _).trans hYe
    omega

end RingCSP.SpaceLogW
