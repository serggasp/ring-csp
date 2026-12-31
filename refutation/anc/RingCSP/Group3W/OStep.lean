module

public import RingCSP.Group3W.WideDefs

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSP.Front

private theorem OStep_simpCl_eq {U cl c} (h : simpCl U cl = some c) :
    c = (cl.filter fun l => !litFixed U l).dedup ∧
      (cl.any (fun l => cl.contains (l.1, !l.2))) = false := by
  unfold simpCl at h
  cases hb : (cl.any (litTrue U) || cl.any (fun l => cl.contains (l.1, !l.2))) <;>
    simp only [hb, Bool.cond_true, Bool.cond_false, reduceCtorEq, Option.some.injEq] at h
  refine ⟨h.symm, ?_⟩
  simp only [Bool.or_eq_false_iff] at hb
  exact hb.2

private theorem OStep_simpCl_sub {U cl c} (h : simpCl U cl = some c) : c.Sublist cl := by
  rw [(OStep_simpCl_eq h).1]
  exact (List.dedup_sublist _).trans List.filter_sublist

private theorem OStep_simpCl_nodup {U cl c} (h : simpCl U cl = some c) :
    (c.map Prod.fst).Nodup := by
  obtain ⟨hc, hn⟩ := OStep_simpCl_eq h
  subst hc
  refine List.Nodup.map_on ?_ (List.nodup_dedup _)
  intro a ha b hb hab
  rw [List.mem_dedup, List.mem_filter] at ha hb
  rcases a with ⟨x, s⟩
  rcases b with ⟨y, t⟩
  simp only at hab
  subst hab
  by_cases hst : s = t
  · rw [hst]
  · exfalso
    have ht : t = !s := by cases s <;> cases t <;> simp_all
    subst ht
    have : cl.any (fun l => cl.contains (l.1, !l.2)) = true := by
      rw [List.any_eq_true]
      exact ⟨(x, s), ha.1, by simpa using hb.1⟩
    rw [this] at hn
    exact Bool.noConfusion hn

private theorem OStep_simpCl_free {U cl c} (h : simpCl U cl = some c) :
    ∀ l ∈ c, List.lookup l.1 U = none := by
  rw [(OStep_simpCl_eq h).1]
  intro l hl
  rw [List.mem_dedup, List.mem_filter] at hl
  have := hl.2
  simp only [litFixed, Bool.not_eq_eq_eq_not, Bool.not_true, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at this
  exact this

private theorem OStep_lookup_none (x : ℕ) (U : List (ℕ × Bool)) :
    List.lookup x U = none ↔ x ∉ U.map Prod.fst := by
  induction U with
  | nil => simp
  | cons a U ih =>
    rcases a with ⟨y, b⟩
    by_cases hxy : x = y
    · subst hxy; simp [List.lookup]
    · have : (x == y) = false := by simpa using hxy
      simp [List.lookup, this, ih, hxy]

private theorem OStep_settle_len (k' : ℕ) (y : ONd) :
    (oSettle k' y).1.length + (oSettle k' y).2.1.length ≤ y.1.length + y.2.1.length := by
  simp only [oSettle, List.length_append]
  set L := y.1.filterMap (simpCl y.2.2)
  have h1 : (L.filter fun c => decide (c.length ≤ k')) =
      L.filter fun c => !decide (k' < c.length) := by
    apply List.filter_congr; intro c _
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_true_iff, decide_eq_false_iff_not]
    omega
  have h2 := List.length_eq_length_filter_add (l := L) (fun c => decide (k' < c.length))
  have h3 : L.length ≤ y.1.length := List.length_filterMap_le _ _
  rw [h1]; omega

private theorem OStep_settle_long_len (k' : ℕ) (y : ONd) :
    (oSettle k' y).1.length ≤ y.1.length := by
  have := OStep_settle_len k' y
  simp only [oSettle, List.length_append] at this ⊢
  omega

private theorem OStep_mem_settle_long {k' : ℕ} {y : ONd} {c} (h : c ∈ (oSettle k' y).1) :
    ∃ cl ∈ y.1, simpCl y.2.2 cl = some c ∧ k' < c.length := by
  simp only [oSettle, List.mem_filter, List.mem_filterMap, decide_eq_true_eq] at h
  obtain ⟨⟨cl, hcl, he⟩, hk⟩ := h
  exact ⟨cl, hcl, he, hk⟩

private theorem OStep_mem_settle_short {k' : ℕ} {y : ONd} {c} (h : c ∈ (oSettle k' y).2.1) :
    c ∈ y.2.1 ∨ ∃ cl ∈ y.1, simpCl y.2.2 cl = some c ∧ c.length ≤ k' := by
  simp only [oSettle, List.mem_append, List.mem_filter, List.mem_filterMap,
    decide_eq_true_eq] at h
  rcases h with h | ⟨⟨cl, hcl, he⟩, hk⟩
  · exact Or.inl h
  · exact Or.inr ⟨cl, hcl, he, hk⟩

private theorem OStep_count_long (k' : ℕ) (U : List (ℕ × Bool)) (L : RCNF) :
    ((L.filterMap (simpCl U)).filter fun c => decide (k' < c.length)).length ≤
      (L.filter fun cl => decide (k' < cl.length)).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases ha : k' < a.length
    · cases hs : simpCl U a with
      | none =>
        simp only [List.filterMap_cons, hs, List.filter_cons, ha, decide_true, ↓reduceIte,
          List.length_cons]; omega
      | some c =>
        have hl := (OStep_simpCl_sub hs).length_le
        by_cases hc : k' < c.length
        · simp only [List.filterMap_cons, hs, List.filter_cons, ha, hc, decide_true, ↓reduceIte,
            List.length_cons]; omega
        · simp only [List.filterMap_cons, hs, List.filter_cons, ha, hc, decide_true,
            decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · cases hs : simpCl U a with
      | none =>
        simp only [List.filterMap_cons, hs, List.filter_cons, ha, decide_false,
          Bool.false_eq_true, ↓reduceIte]; omega
      | some c =>
        have hl := (OStep_simpCl_sub hs).length_le
        have hc : ¬ k' < c.length := by omega
        simp only [List.filterMap_cons, hs, List.filter_cons, ha, hc, decide_false,
          Bool.false_eq_true, ↓reduceIte]; omega

theorem oStepN_eq_none (k' : ℕ) (y : ONd) : oStepN k' y = none ↔ y.1 = [] := by
  rcases y with ⟨L, S, U⟩
  cases L <;> simp [oStepN]

/-- The root satisfies the invariant with `p = t = 0`, `m` the number of clauses of width `> k'`. -/
theorem oInv_root (k' n : ℕ) (hk : 1 ≤ k') (F : RCNF) :
    OInv k' n F (F.filter fun cl => decide (k' < cl.length)).length (oSettle k' (F, [], [])) 0 0 := by
  have hU : (oSettle k' (F, [], [])).2.2 = [] := rfl
  refine ⟨by rw [hU]; rfl, by rw [hU]; exact List.nodup_nil, by rw [hU]; simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨cl, hcl, hs, hk⟩ := OStep_mem_settle_long hc
    exact ⟨hk, OStep_simpCl_nodup hs, by rw [hU]; intro l _; rfl⟩
  · intro c hc
    rcases OStep_mem_settle_short hc with h | ⟨_, _, _, hk⟩
    · simp at h
    · exact hk
  · intro c hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨cl, hcl, hs, _⟩ := OStep_mem_settle_long hc
      exact ⟨cl, hcl, OStep_simpCl_sub hs⟩
    · rcases OStep_mem_settle_short hc with h | ⟨cl, hcl, hs, _⟩
      · simp at h
      · exact ⟨cl, hcl, OStep_simpCl_sub hs⟩
  · have := OStep_settle_len k' (F, [], [])
    simpa using this
  · simp only [Nat.zero_div, add_zero]
    exact OStep_count_long k' [] F

/-- One outer step: the light child uses one step, the heavy child one step and `k'` units. -/
theorem oInv_step (k' n : ℕ) (hk : 1 ≤ k') (F : RCNF) (hF : ∀ cl ∈ F, ∀ l ∈ cl, l.1 < n)
    (m : ℕ) (y l h : ONd) (p t : ℕ) (hy : OInv k' n F m y p t) (hs : oStepN k' y = some (l, h)) :
    OInv k' n F m l (p + 1) t ∧ OInv k' n F m h (p + 1) (t + k') := by
  rcases y with ⟨L, S, U⟩
  obtain ⟨hlen, hnd, hlt, hlong, hshort, hsub, hcnt, hbud⟩ := hy
  dsimp only at hlen hnd hlt hlong hshort hsub hcnt hbud
  cases L with
  | nil => simp [oStepN] at hs
  | cons x r =>
  simp only [oStepN, List.isEmpty_cons, Bool.cond_false, List.headD_cons, List.tail_cons,
    Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  obtain ⟨hxk, hxnd, hxfree⟩ := hlong x (by simp)
  obtain ⟨clx, hclx, hxs⟩ := hsub x (by simp)
  simp only [List.length_cons] at hcnt hbud
  constructor
  · refine ⟨hlen, hnd, hlt, fun c hc => hlong c (by simp [hc]), ?_, ?_, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact List.length_take_le _ _
      · exact hshort c hc
    · intro c hc
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with hc | rfl | hc
      · exact hsub c (by simp [hc])
      · exact ⟨clx, hclx, (List.take_sublist _ _).trans hxs⟩
      · exact hsub c (by simp [hc])
    · dsimp only; simp only [List.length_cons]; omega
    · dsimp only; omega
  · set U' := U ++ negL (x.take k') with hU'
    have hk0 : 0 < k' := hk
    have hmapU' : U'.map Prod.fst = U.map Prod.fst ++ (x.take k').map Prod.fst := by
      simp [hU', negL, List.map_map, Function.comp_def]
    have hfst : ∀ c ∈ x.drop k' :: r, ∃ cl ∈ F, c.Sublist cl := by
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨clx, hclx, (List.drop_sublist _ _).trans hxs⟩
      · exact hsub c (by simp [hc])
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show U'.length = t + k'
      simp only [hU', negL, List.length_append, List.length_map, List.length_take]
      omega
    · show (U'.map Prod.fst).Nodup
      rw [hmapU', List.nodup_append]
      refine ⟨hnd, ?_, ?_⟩
      · rw [List.map_take]
        exact hxnd.sublist (List.take_sublist _ _)
      · intro a ha b hb hab
        subst hab
        obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hb
        have := hxfree l' ((List.take_sublist _ _).subset hl')
        exact (OStep_lookup_none _ _).1 this ha
    · show ∀ l ∈ U', l.1 < n
      intro l hl
      rw [hU', List.mem_append] at hl
      rcases hl with hl | hl
      · exact hlt l hl
      · simp only [negL, List.mem_map] at hl
        obtain ⟨l', hl', rfl⟩ := hl
        exact hF clx hclx l' (hxs.subset ((List.take_sublist _ _).subset hl'))
    · intro c hc
      obtain ⟨cl, _, hs, hkc⟩ := OStep_mem_settle_long hc
      exact ⟨hkc, OStep_simpCl_nodup hs, OStep_simpCl_free hs⟩
    · intro c hc
      rcases OStep_mem_settle_short hc with h | ⟨_, _, _, hkc⟩
      · exact hshort c h
      · exact hkc
    · intro c hc
      rw [List.mem_append] at hc
      rcases hc with hc | hc
      · obtain ⟨cl, hcl, hs, _⟩ := OStep_mem_settle_long hc
        obtain ⟨cl', hcl', hsc⟩ := hfst cl hcl
        exact ⟨cl', hcl', (OStep_simpCl_sub hs).trans hsc⟩
      · rcases OStep_mem_settle_short hc with h | ⟨cl, hcl, hs, _⟩
        · exact hsub c (by simp [h])
        · obtain ⟨cl', hcl', hsc⟩ := hfst cl hcl
          exact ⟨cl', hcl', (OStep_simpCl_sub hs).trans hsc⟩
    · have := OStep_settle_len k' (x.drop k' :: r, S, U')
      simp only [List.length_cons] at this
      omega
    · have := OStep_settle_long_len k' (x.drop k' :: r, S, U')
      simp only [List.length_cons] at this
      rw [Nat.add_div_right t hk0]
      omega

/-- The budget: at most `m + n / k'` steps and `n` fixed literals. -/
theorem oInv_bound (k' n : ℕ) (hk : 1 ≤ k') (F : RCNF) (m : ℕ) (y : ONd) (p t : ℕ)
    (hy : OInv k' n F m y p t) : p ≤ m + n / k' ∧ t ≤ n := by
  obtain ⟨hlen, hnd, hlt, -, -, -, -, hbud⟩ := hy
  have htn : t ≤ n := by
    rw [← hlen, ← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hnd]
    calc (y.2.2.map Prod.fst).toFinset.card ≤ (Finset.range n).card := by
          apply Finset.card_le_card
          intro a ha
          rw [List.mem_toFinset, List.mem_map] at ha
          obtain ⟨l, hl, rfl⟩ := ha
          exact Finset.mem_range.2 (hlt l hl)
      _ = n := Finset.card_range n
  refine ⟨?_, htn⟩
  have := Nat.div_le_div_right (c := k') htn
  omega

end RingCSP.Group3W
