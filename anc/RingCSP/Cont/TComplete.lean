module

public import RingCSP.Cont.TSound

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

/-! ## Generic list facts -/

theorem tC_pair_perm {α β : Type*} (L : List α) (f g : α → β) :
    (L.flatMap fun t => [f t, g t]).Perm (L.map f ++ L.map g) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
    refine List.Perm.cons _ ?_
    refine (List.Perm.cons _ ih).trans ?_
    exact List.perm_middle.symm

theorem tC_pair_nodup {α β : Type*} (L : List α) (f g : α → β)
    (h : (L.flatMap fun t => [f t, g t]).Nodup) :
    (L.map f).Nodup ∧ (L.map g).Nodup ∧ ∀ t ∈ L, ∀ t' ∈ L, f t ≠ g t' := by
  rw [(tC_pair_perm L f g).nodup_iff, List.nodup_append] at h
  refine ⟨h.1, h.2.1, fun t ht t' ht' => h.2.2 _ (List.mem_map_of_mem ht) _
    (List.mem_map_of_mem ht')⟩

theorem tC_pair_count {α : Type*} (L : List α) (f g : α → ℕ) (a : ℕ) :
    (L.flatMap fun t => [f t, g t]).count a =
      L.countP (fun t => decide (f t = a)) + L.countP (fun t => decide (g t = a)) := by
  rw [(tC_pair_perm L f g).count_eq, List.count_append, List.count_eq_countP,
    List.count_eq_countP, List.countP_map, List.countP_map]
  congr 1 <;> apply List.countP_congr <;> intro t _ <;> simp [eq_comm]

theorem tC_nodup_of_card {α : Type*} [DecidableEq α] (l : List α)
    (h : l.length ≤ l.toFinset.card) : l.Nodup := by
  apply List.nodup_iff_length_dedup_eq.mpr
  have h1 := List.card_toFinset l
  have h2 := (List.dedup_sublist l).length_le
  omega

theorem tC_flatMap_ite {α : Type*} (z h : ℕ) (hh : h < z) (F : ℕ → List α) :
    ((List.range z).flatMap fun q => if q = h then F q else []) = F h := by
  induction z with
  | zero => omega
  | succ z ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hh with h1 | h1
    · rw [ih h1, if_neg (by omega), List.append_nil]
    · subst h1
      rw [if_pos rfl]
      have : ((List.range h).flatMap fun q => if q = h then F q else []) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro q hq; simp at hq; simp [show q ≠ h by omega]
      rw [this, List.nil_append]

/-! ## The selected triples of an assignment -/

section Sel

variable (G : Digraph) (r : List ℕ) (φ : ℕ → ℕ)

/-- The selected triples of block `(ℓ, p, q)`. -/
def tC_S (ℓ p q : ℕ) : List (ℕ × ℕ × ℕ) := (bSet G r φ (ℓ, p, q)).getD []

/-- All selected triples of level `ℓ`. -/
def tC_Y (ℓ : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (tZ G.n)).flatMap fun p => (List.range (tZ G.n)).flatMap fun q => tC_S G r φ ℓ p q

/-- The middle and last vertices of the selected triples of level `ℓ`. -/
def tC_ML (ℓ : ℕ) : List ℕ := (tC_Y G r φ ℓ).flatMap fun t => [t.2.1, t.2.2]

/-- The halves (as endpoint pairs) of the selected triples of level `ℓ`. -/
def tC_HL (ℓ : ℕ) : List (ℕ × ℕ) :=
  (tC_Y G r φ ℓ).flatMap fun t => [(t.1, t.2.1), (t.2.1, t.2.2)]

theorem tC_cond (h : ℕ) (hc : (cval G r φ h).isSome) :
    (scBlocks G h).all (fun b => (bSet G r φ b).isSome) ∧
      (∀ ℓ ∈ List.range (tDelta G.n), 1 ≤ ℓ →
        ∀ t ∈ (List.range (tZ G.n)).flatMap (fun p => tC_S G r φ ℓ p h),
        (∃ s ∈ (List.range (tZ G.n)).flatMap (fun q => tC_S G r φ (ℓ - 1) h q),
            s.1 = t.1 ∧ s.2.1 = t.2.2) ∨
          ∃ s ∈ (List.range (tZ G.n)).flatMap (fun p => tC_S G r φ (ℓ - 1) p h),
            s.2.1 = t.1 ∧ s.2.2 = t.2.2) ∧
      (∀ a ∈ List.range G.n, a % tZ G.n = h →
        ((List.range (tZ G.n)).flatMap (fun q => tC_S G r φ (tDelta G.n - 1) h q)).countP
            (fun t => t.2.1 = a) +
          ((List.range (tZ G.n)).flatMap (fun p => tC_S G r φ (tDelta G.n - 1) p h)).countP
            (fun t => t.2.2 = a) = if a = 0 then 0 else 1) := by
  unfold cval at hc
  dsimp only at hc
  split_ifs at hc with hh
  · exact hh
  · simp at hc

end Sel

section Facts

variable {G : Digraph} {r : List ℕ} {φ : ℕ → ℕ}

theorem tC_S_spec (ℓ p q : ℕ) (hs : (bSet G r φ (ℓ, p, q)).isSome) :
    ∃ c < (tDom G ℓ p q).length.choose (rAt (tZ G.n) r ℓ p q),
      tC_S G r φ ℓ p q = (unrankSub (tDom G ℓ p q).length (rAt (tZ G.n) r ℓ p q) c).map
        fun i => (tDom G ℓ p q).getD i (0, 0, 0) := by
  unfold bSet at hs
  unfold tC_S bSet
  split_ifs at hs ⊢ with h1
  · exact ⟨_, h1, rfl⟩
  · simp at hs

theorem tC_S_mem_dom (ℓ p q : ℕ) (t : ℕ × ℕ × ℕ) (ht : t ∈ tC_S G r φ ℓ p q) :
    t ∈ tDom G ℓ p q := by
  by_cases hs : (bSet G r φ (ℓ, p, q)).isSome
  · obtain ⟨c, hc, he⟩ := tC_S_spec ℓ p q hs
    rw [he, List.mem_map] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    have := (SC.unrankSub_spec _ _ _ hc).2.2 i hi
    rw [List.getD_eq_getElem _ _ this]; exact List.getElem_mem _
  · unfold tC_S at ht
    rw [Option.not_isSome_iff_eq_none.1 hs] at ht; simp at ht

theorem tC_S_grp (ℓ p q : ℕ) (t : ℕ × ℕ × ℕ) (ht : t ∈ tC_S G r φ ℓ p q) :
    t.2.1 % tZ G.n = p ∧ t.2.2 % tZ G.n = q :=
  tS_dom_grp ℓ p q t (tC_S_mem_dom ℓ p q t ht)

theorem tC_S_lt (ℓ p q : ℕ) (t : ℕ × ℕ × ℕ) (ht : t ∈ tC_S G r φ ℓ p q) :
    t.1 < G.n ∧ t.2.1 < G.n ∧ t.2.2 < G.n := by
  obtain ⟨u, v, w⟩ := t
  have := (tS_mem_tDom ℓ p q u v w).1 (tC_S_mem_dom ℓ p q _ ht)
  exact ⟨this.1, this.2.1, this.2.2.1⟩

theorem tC_mem_Y (ℓ : ℕ) (t : ℕ × ℕ × ℕ) :
    t ∈ tC_Y G r φ ℓ ↔ ∃ p < tZ G.n, ∃ q < tZ G.n, t ∈ tC_S G r φ ℓ p q := by
  unfold tC_Y; simp

theorem tC_Y_dom (ℓ : ℕ) (t : ℕ × ℕ × ℕ) (ht : t ∈ tC_Y G r φ ℓ) :
    t ∈ tDom G ℓ (t.2.1 % tZ G.n) (t.2.2 % tZ G.n) := by
  obtain ⟨p, -, q, -, h⟩ := (tC_mem_Y ℓ t).1 ht
  have := tC_S_grp ℓ p q t h
  rw [this.1, this.2]; exact tC_S_mem_dom ℓ p q t h

theorem tC_Y_lt (ℓ : ℕ) (t : ℕ × ℕ × ℕ) (ht : t ∈ tC_Y G r φ ℓ) :
    t.1 < G.n ∧ t.2.1 < G.n ∧ t.2.2 < G.n := by
  obtain ⟨p, -, q, -, h⟩ := (tC_mem_Y ℓ t).1 ht
  exact tC_S_lt ℓ p q t h

theorem tC_YL (ℓ h : ℕ) (hh : h < tZ G.n) :
    ((List.range (tZ G.n)).flatMap fun p => tC_S G r φ ℓ p h) =
      (tC_Y G r φ ℓ).filter fun t => decide (t.2.2 % tZ G.n = h) := by
  unfold tC_Y
  rw [List.filter_flatMap]
  apply List.flatMap_congr
  intro p _
  rw [List.filter_flatMap]
  have : ∀ q, (tC_S G r φ ℓ p q).filter (fun t => decide (t.2.2 % tZ G.n = h)) =
      if q = h then tC_S G r φ ℓ p h else [] := by
    intro q
    split_ifs with hq
    · subst hq; rw [List.filter_eq_self]; intro t ht; simpa using (tC_S_grp ℓ p q t ht).2
    · rw [List.filter_eq_nil_iff]; intro t ht; simpa [(tC_S_grp ℓ p q t ht).2] using hq
  simp only [this]
  exact (tC_flatMap_ite _ h hh fun _ => tC_S G r φ ℓ p h).symm

theorem tC_YM (ℓ h : ℕ) (hh : h < tZ G.n) :
    ((List.range (tZ G.n)).flatMap fun q => tC_S G r φ ℓ h q) =
      (tC_Y G r φ ℓ).filter fun t => decide (t.2.1 % tZ G.n = h) := by
  unfold tC_Y
  rw [List.filter_flatMap]
  have : ∀ p, ((List.range (tZ G.n)).flatMap fun q => tC_S G r φ ℓ p q).filter
      (fun t => decide (t.2.1 % tZ G.n = h)) =
      if p = h then (List.range (tZ G.n)).flatMap fun q => tC_S G r φ ℓ h q else [] := by
    intro p
    split_ifs with hq
    · subst hq; rw [List.filter_eq_self]; intro t ht
      rw [List.mem_flatMap] at ht; obtain ⟨q, -, ht⟩ := ht
      simpa using (tC_S_grp ℓ p q t ht).1
    · rw [List.filter_eq_nil_iff]; intro t ht
      rw [List.mem_flatMap] at ht; obtain ⟨q, -, ht⟩ := ht
      simpa [(tC_S_grp ℓ p q t ht).1] using hq
  simp only [this]
  exact (tC_flatMap_ite _ h hh fun _ => _).symm

variable (hp : padN G.n = G.n) (hr : r ∈ tGuesses G) (hc : ∀ h < tZ G.n, (cval G r φ h).isSome)
include hp hr hc

theorem tC_some (ℓ p q : ℕ) (hℓ : ℓ < tDelta G.n) (hpz : p < tZ G.n) (hqz : q < tZ G.n) :
    (bSet G r φ (ℓ, p, q)).isSome := by
  have := (tC_cond G r φ p (hc p hpz)).1
  rw [List.all_eq_true] at this
  have h := this (ℓ, p, q) (List.mem_filter.2 ⟨(tS_mem_bList _ _ _ _ _).2 ⟨hℓ, hpz, hqz⟩,
    by simp⟩)
  simpa using h

theorem tC_S_length (ℓ p q : ℕ) (hℓ : ℓ < tDelta G.n) (hpz : p < tZ G.n) (hqz : q < tZ G.n) :
    (tC_S G r φ ℓ p q).length = rAt (tZ G.n) r ℓ p q := by
  obtain ⟨c, hc', he⟩ := tC_S_spec ℓ p q (tC_some hp hr hc ℓ p q hℓ hpz hqz)
  rw [he, List.length_map, (SC.unrankSub_spec _ _ _ hc').1]

theorem tC_Y_length (ℓ : ℕ) (hℓ : ℓ < tDelta G.n) : (tC_Y G r φ ℓ).length = 2 ^ ℓ := by
  have hg := (List.mem_filter.1 hr).2
  rw [decide_eq_true_eq] at hg
  rw [← (hg ℓ hℓ).1]
  unfold tC_Y
  rw [List.length_flatMap, List.map_congr_left fun p _ => List.length_flatMap, tS_listSum_range]
  apply Finset.sum_congr rfl; intro p hp'
  rw [List.map_congr_left fun q hq => tC_S_length hp hr hc ℓ p q hℓ (by simpa using hp')
    (by simpa using hq), tS_listSum_range]

theorem tC_base :
    (tC_ML G r φ (tDelta G.n - 1)).Nodup ∧ 0 ∉ tC_ML G r φ (tDelta G.n - 1) := by
  have h3 := tS_two_le hp
  have hz := tS_tZ_pos G.n (by omega)
  have key : ∀ a, (tC_ML G r φ (tDelta G.n - 1)).count a ≤ if a = 0 then 0 else 1 := by
    intro a
    unfold tC_ML
    rw [tC_pair_count]
    by_cases ha : a < G.n
    · have := (tC_cond G r φ (a % tZ G.n) (hc _ (Nat.mod_lt _ hz))).2.2 a (by simpa using ha) rfl
      rw [tC_YM _ _ (Nat.mod_lt _ hz), tC_YL _ _ (Nat.mod_lt _ hz), List.countP_filter,
        List.countP_filter] at this
      have c1 : ((tC_Y G r φ (tDelta G.n - 1)).countP fun t =>
          decide (t.2.1 = a) && decide (t.2.1 % tZ G.n = a % tZ G.n)) =
          (tC_Y G r φ (tDelta G.n - 1)).countP fun t => decide (t.2.1 = a) := by
        apply List.countP_congr; intro t _; simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, rfl⟩
      have c2 : ((tC_Y G r φ (tDelta G.n - 1)).countP fun t =>
          decide (t.2.2 = a) && decide (t.2.2 % tZ G.n = a % tZ G.n)) =
          (tC_Y G r φ (tDelta G.n - 1)).countP fun t => decide (t.2.2 = a) := by
        apply List.countP_congr; intro t _; simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, rfl⟩
      rw [c1, c2] at this
      rw [this]
    · have e1 : ((tC_Y G r φ (tDelta G.n - 1)).countP fun t => decide (t.2.1 = a)) = 0 := by
        rw [List.countP_eq_zero]; intro t ht
        have := (tC_Y_lt _ t ht).2.1; simp only [decide_eq_true_eq]; omega
      have e2 : ((tC_Y G r φ (tDelta G.n - 1)).countP fun t => decide (t.2.2 = a)) = 0 := by
        rw [List.countP_eq_zero]; intro t ht
        have := (tC_Y_lt _ t ht).2.2; simp only [decide_eq_true_eq]; omega
      rw [e1, e2]; omega
  refine ⟨List.nodup_iff_count_le_one.2 fun a => (key a).trans (by split_ifs <;> omega), ?_⟩
  intro h0
  have k0 := key 0
  rw [if_pos rfl] at k0
  have := List.count_pos_iff.2 h0
  omega

end Facts

theorem tC_len_pairs {α β : Type*} (L : List α) (f g : α → β) :
    (L.flatMap fun t => [f t, g t]).length = 2 * L.length := by
  rw [(tC_pair_perm L f g).length_eq, List.length_append, List.length_map, List.length_map]; ring

section Step

variable {G : Digraph} {r : List ℕ} {φ : ℕ → ℕ}
variable (hp : padN G.n = G.n) (hr : r ∈ tGuesses G) (hc : ∀ h < tZ G.n, (cval G r φ h).isSome)
include hp hr hc

theorem tC_step (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ < tDelta G.n) (hQ : (tC_ML G r φ ℓ).Nodup) :
    (tC_HL G r φ (ℓ - 1)).Nodup ∧
      (∀ x ∈ tC_HL G r φ (ℓ - 1), ∃ t ∈ tC_Y G r φ ℓ, (t.1, t.2.2) = x) ∧
      (tC_ML G r φ (ℓ - 1)).Nodup := by
  classical
  have h3 := tS_two_le hp
  have hz := tS_tZ_pos G.n (by omega)
  set C := tC_Y G r φ ℓ
  have hlast : (C.map fun t => t.2.2).Nodup := (tC_pair_nodup C _ _ hQ).2.1
  have hep : (C.map fun t => (t.1, t.2.2)).Nodup :=
    List.Nodup.of_map Prod.snd (by rw [List.map_map]; exact hlast)
  have hsub : ∀ t ∈ C, (t.1, t.2.2) ∈ tC_HL G r φ (ℓ - 1) := by
    intro t ht
    have hh := Nat.mod_lt t.2.2 hz
    have hcons := (tC_cond G r φ _ (hc _ hh)).2.1 ℓ (by simpa using hℓ) h1 t
      (by rw [tC_YL _ _ hh, List.mem_filter, decide_eq_true_eq]; exact ⟨ht, rfl⟩)
    rw [tC_YM _ _ hh, tC_YL _ _ hh] at hcons
    unfold tC_HL
    rw [List.mem_flatMap]
    rcases hcons with ⟨s, hs, e1, e2⟩ | ⟨s, hs, e1, e2⟩
    · exact ⟨s, (List.mem_filter.1 hs).1, by simp [e1, e2]⟩
    · exact ⟨s, (List.mem_filter.1 hs).1, by simp [e1, e2]⟩
  have hHlen : (tC_HL G r φ (ℓ - 1)).length = 2 ^ ℓ := by
    unfold tC_HL
    rw [tC_len_pairs, tC_Y_length hp hr hc _ (by omega), ← pow_succ']; congr 1; omega
  have hCcard : (C.map fun t => (t.1, t.2.2)).toFinset.card = 2 ^ ℓ := by
    rw [List.toFinset_card_of_nodup hep, List.length_map, tC_Y_length hp hr hc _ hℓ]
  have hss : (C.map fun t => (t.1, t.2.2)).toFinset ⊆ (tC_HL G r φ (ℓ - 1)).toFinset := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [List.mem_toFinset]; exact hsub t ht
  have hle := Finset.card_le_card hss
  have hle2 : (tC_HL G r φ (ℓ - 1)).toFinset.card ≤ (tC_HL G r φ (ℓ - 1)).length :=
    List.toFinset_card_le _
  have heq := Finset.eq_of_subset_of_card_le hss (by omega)
  have hall : ∀ x ∈ tC_HL G r φ (ℓ - 1), ∃ t ∈ C, (t.1, t.2.2) = x := by
    intro x hx
    have : x ∈ (C.map fun t => (t.1, t.2.2)).toFinset := by rw [heq]; simpa using hx
    simpa using this
  refine ⟨tC_nodup_of_card _ (by omega), hall, ?_⟩
  have hML : tC_ML G r φ (ℓ - 1) = (tC_HL G r φ (ℓ - 1)).map Prod.snd := by
    unfold tC_ML tC_HL; rw [List.map_flatMap]; simp
  rw [hML]
  refine List.Nodup.map_on ?_ (tC_nodup_of_card _ (by omega))
  intro x hx y hy hxy
  obtain ⟨t, ht, rfl⟩ := hall x hx
  obtain ⟨t', ht', rfl⟩ := hall y hy
  simp only at hxy
  rw [List.inj_on_of_nodup_map hlast ht ht' hxy]

theorem tC_allQ (ℓ : ℕ) (hℓ : ℓ < tDelta G.n) : (tC_ML G r φ ℓ).Nodup := by
  have key : ∀ k, k ≤ tDelta G.n - 1 → (tC_ML G r φ (tDelta G.n - 1 - k)).Nodup := by
    intro k
    induction k with
    | zero => intro _; exact (tC_base hp hr hc).1
    | succ k ih =>
      intro hk
      have := (tC_step hp hr hc (tDelta G.n - 1 - k) (by omega) (by omega) (ih (by omega))).2.2
      rwa [show tDelta G.n - 1 - k - 1 = tDelta G.n - 1 - (k + 1) by omega] at this
  have := key (tDelta G.n - 1 - ℓ) (by omega)
  rwa [show tDelta G.n - 1 - (tDelta G.n - 1 - ℓ) = ℓ by omega] at this

theorem tC_Y_nodup (ℓ : ℕ) (hℓ : ℓ < tDelta G.n) : (tC_Y G r φ ℓ).Nodup :=
  List.Nodup.of_map (fun t => t.2.2) (tC_pair_nodup _ _ _ (tC_allQ hp hr hc ℓ hℓ)).2.1

theorem tC_HL_spec (ℓ : ℕ) (hℓ : ℓ + 1 < tDelta G.n) :
    (tC_HL G r φ ℓ).Nodup ∧ ∀ x ∈ tC_HL G r φ ℓ, ∃ t ∈ tC_Y G r φ (ℓ + 1), (t.1, t.2.2) = x := by
  have := tC_step hp hr hc (ℓ + 1) (by omega) hℓ (tC_allQ hp hr hc _ hℓ)
  exact ⟨this.1, this.2.1⟩

end Step

/-! ## The tree of selected triples by positions -/

section Tree

variable (G : Digraph) (r : List ℕ) (φ : ℕ → ℕ)

/-- The half `i % 2` of `t` (as an endpoint pair). -/
def tC_half (t : ℕ × ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  if i % 2 = 0 then (t.1, t.2.1) else (t.2.1, t.2.2)

/-- The selected triple of level `ℓ + 1` with endpoints `x`. -/
def tC_child (ℓ : ℕ) (x : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  ((tC_Y G r φ (ℓ + 1)).find? fun t => decide ((t.1, t.2.2) = x)).getD (0, 0, 0)

/-- The selected triple at position `i` of level `ℓ`. -/
def tC_T : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _ => (tC_Y G r φ 0).headD (0, 0, 0)
  | ℓ + 1, i => tC_child G r φ ℓ (tC_half (tC_T ℓ (i / 2)) i)

/-- The vertex at position `k` (from the bottom level). -/
def tC_v (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k % 2 = 1 then (tC_T G r φ (tDelta G.n - 1) (k / 2)).2.1
  else (tC_T G r φ (tDelta G.n - 1) (k / 2 - 1)).2.2

end Tree

section TreeFacts

variable {G : Digraph} {r : List ℕ} {φ : ℕ → ℕ}

theorem tC_T_lt (ℓ i : ℕ) :
    (tC_T G r φ ℓ i).1 < G.n ∧ (tC_T G r φ ℓ i).2.1 < G.n ∧ (tC_T G r φ ℓ i).2.2 < G.n ∨
      tC_T G r φ ℓ i = (0, 0, 0) := by
  cases ℓ with
  | zero =>
    simp only [tC_T]
    cases h : tC_Y G r φ 0 with
    | nil => right; rfl
    | cons t L => left; exact tC_Y_lt 0 t (by rw [h]; exact List.mem_cons_self)
  | succ ℓ =>
    simp only [tC_T, tC_child]
    cases h : (tC_Y G r φ (ℓ + 1)).find? fun t => decide ((t.1, t.2.2) =
      tC_half (tC_T G r φ ℓ (i / 2)) i) with
    | none => right; rfl
    | some t => left; exact tC_Y_lt _ t (List.mem_of_find?_eq_some h)

variable (hp : padN G.n = G.n) (hr : r ∈ tGuesses G) (hc : ∀ h < tZ G.n, (cval G r φ h).isSome)
include hp hr hc

theorem tC_T_mem (ℓ : ℕ) (hℓ : ℓ < tDelta G.n) : ∀ i < 2 ^ ℓ, tC_T G r φ ℓ i ∈ tC_Y G r φ ℓ ∧
    ∀ ℓ', ℓ = ℓ' + 1 → (tC_T G r φ ℓ i).1 = (tC_half (tC_T G r φ ℓ' (i / 2)) i).1 ∧
      (tC_T G r φ ℓ i).2.2 = (tC_half (tC_T G r φ ℓ' (i / 2)) i).2 := by
  induction ℓ with
  | zero =>
    intro i _
    refine ⟨?_, fun ℓ' h => by omega⟩
    have hl := tC_Y_length hp hr hc 0 hℓ
    simp only [tC_T]
    cases h : tC_Y G r φ 0 with
    | nil => rw [h] at hl; simp at hl
    | cons t L => exact List.mem_cons_self
  | succ ℓ ih =>
    intro i hi
    have hpar := (ih (by omega) (i / 2) (by rw [pow_succ] at hi; omega)).1
    have hhalf : tC_half (tC_T G r φ ℓ (i / 2)) i ∈ tC_HL G r φ ℓ := by
      unfold tC_HL tC_half; rw [List.mem_flatMap]
      refine ⟨_, hpar, ?_⟩
      split_ifs <;> simp
    obtain ⟨t, ht, hte⟩ := (tC_HL_spec hp hr hc ℓ (by omega)).2 _ hhalf
    have hsome : ((tC_Y G r φ (ℓ + 1)).find? fun t => decide ((t.1, t.2.2) =
        tC_half (tC_T G r φ ℓ (i / 2)) i)).isSome :=
      List.find?_isSome.2 ⟨t, ht, by simpa using hte⟩
    obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.1 hsome
    have hmem := List.mem_of_find?_eq_some ht'
    have hp' := List.find?_some ht'
    simp only [decide_eq_true_eq] at hp'
    have hT : tC_T G r φ (ℓ + 1) i = t' := by
      simp only [tC_T, tC_child]; rw [ht']; rfl
    rw [hT]
    refine ⟨hmem, fun ℓ' h => ?_⟩
    have : ℓ' = ℓ := by omega
    subst this
    exact ⟨by rw [← hp'], by rw [← hp']⟩

theorem tC_T_ep (ℓ i : ℕ) (hℓ : ℓ + 1 < tDelta G.n) (hi : i < 2 ^ (ℓ + 1)) :
    (tC_T G r φ (ℓ + 1) i).1 = (tC_half (tC_T G r φ ℓ (i / 2)) i).1 ∧
      (tC_T G r φ (ℓ + 1) i).2.2 = (tC_half (tC_T G r φ ℓ (i / 2)) i).2 :=
  (tC_T_mem hp hr hc (ℓ + 1) hℓ i hi).2 ℓ rfl

theorem tC_T_inj (ℓ : ℕ) (hℓ : ℓ < tDelta G.n) :
    ∀ i < 2 ^ ℓ, ∀ j < 2 ^ ℓ, tC_T G r φ ℓ i = tC_T G r φ ℓ j → i = j := by
  induction ℓ with
  | zero => intro i hi j hj _; simp at hi hj; omega
  | succ ℓ ih =>
    intro i hi j hj he
    have e1 := tC_T_ep hp hr hc ℓ i hℓ hi
    have e2 := tC_T_ep hp hr hc ℓ j hℓ hj
    rw [he] at e1
    have hi2 : i / 2 < 2 ^ ℓ := by rw [pow_succ] at hi; omega
    have hj2 : j / 2 < 2 ^ ℓ := by rw [pow_succ] at hj; omega
    have m1 := (tC_T_mem hp hr hc ℓ (by omega) _ hi2).1
    have m2 := (tC_T_mem hp hr hc ℓ (by omega) _ hj2).1
    have hH := tC_pair_nodup _ (fun t : ℕ × ℕ × ℕ => (t.1, t.2.1))
      (fun t : ℕ × ℕ × ℕ => (t.2.1, t.2.2))
      (tC_HL_spec hp hr hc ℓ hℓ).1
    have hx : tC_half (tC_T G r φ ℓ (i / 2)) i = tC_half (tC_T G r φ ℓ (j / 2)) j :=
      Prod.ext (e1.1.symm.trans e2.1) (e1.2.symm.trans e2.2)
    unfold tC_half at hx
    have key : tC_T G r φ ℓ (i / 2) = tC_T G r φ ℓ (j / 2) ∧ i % 2 = j % 2 := by
      split_ifs at hx with h1 h2 h2
      · exact ⟨List.inj_on_of_nodup_map hH.1 m1 m2 hx, by omega⟩
      · exact absurd hx (hH.2.2 _ m1 _ m2)
      · exact absurd hx.symm (hH.2.2 _ m2 _ m1)
      · exact ⟨List.inj_on_of_nodup_map hH.2.1 m1 m2 hx, by omega⟩
    have := ih (by omega) _ hi2 _ hj2 key.1
    omega

theorem tC_T_surj (ℓ : ℕ) (hℓ : ℓ < tDelta G.n) (t : ℕ × ℕ × ℕ) (ht : t ∈ tC_Y G r φ ℓ) :
    ∃ i < 2 ^ ℓ, tC_T G r φ ℓ i = t := by
  classical
  have hsub : (range (2 ^ ℓ)).image (tC_T G r φ ℓ) ⊆ (tC_Y G r φ ℓ).toFinset := by
    intro x hx; simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.mem_toFinset]; exact (tC_T_mem hp hr hc ℓ hℓ i hi).1
  have hcard : ((range (2 ^ ℓ)).image (tC_T G r φ ℓ)).card = 2 ^ ℓ := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact tC_T_inj hp hr hc ℓ hℓ i (by simpa using hi) j (by simpa using hj) h
  have h2 : (tC_Y G r φ ℓ).toFinset.card = 2 ^ ℓ := by
    rw [List.toFinset_card_of_nodup (tC_Y_nodup hp hr hc ℓ hℓ), tC_Y_length hp hr hc ℓ hℓ]
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have : t ∈ (range (2 ^ ℓ)).image (tC_T G r φ ℓ) := by rw [heq]; simpa using ht
  simpa using this

theorem tC_T_first (ℓ : ℕ) (hℓ : ℓ < tDelta G.n) :
    (tC_T G r φ ℓ 0).1 = 0 ∧ ∀ i, i + 1 < 2 ^ ℓ → (tC_T G r φ ℓ (i + 1)).1 = (tC_T G r φ ℓ i).2.2 := by
  induction ℓ with
  | zero =>
    refine ⟨?_, fun i hi => by simp at hi⟩
    have hm := tC_Y_dom 0 _ (tC_T_mem hp hr hc 0 hℓ 0 (by simp)).1
    generalize tC_T G r φ 0 0 = x at hm ⊢
    obtain ⟨u, v, w⟩ := x
    exact ((tS_mem_tDom _ _ _ u v w).1 hm).2.2.2.2.2.2.2.2.2 rfl |>.1
  | succ ℓ ih =>
    have ih' := ih (by omega)
    refine ⟨?_, fun i hi => ?_⟩
    · have := (tC_T_ep hp hr hc ℓ 0 hℓ (by positivity)).1
      rw [this]; simp [tC_half, ih'.1]
    · have hi' : i < 2 ^ (ℓ + 1) := by omega
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
      · have a1 := (tC_T_ep hp hr hc ℓ (2 * j + 1) hℓ hi).1
        have a2 := (tC_T_ep hp hr hc ℓ (2 * j) hℓ hi').2
        rw [a1, a2]
        have e1 : (2 * j + 1) / 2 = j := by omega
        have e2 : (2 * j) / 2 = j := by omega
        simp [tC_half, e1, e2]
      · have a1 := (tC_T_ep hp hr hc ℓ (2 * j + 1 + 1) hℓ hi).1
        have a2 := (tC_T_ep hp hr hc ℓ (2 * j + 1) hℓ hi').2
        rw [a1, a2]
        have e1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
        have e2 : (2 * j + 1) / 2 = j := by omega
        have e3 : (2 * j + 1 + 1) % 2 = 0 := by omega
        have e4 : (2 * j + 1) % 2 = 1 := by omega
        simp only [tC_half, e1, e2, e3, e4, if_true, one_ne_zero, if_false]
        exact ih'.2 j (by rw [pow_succ] at hi; omega)

end TreeFacts

section Shape

variable {G : Digraph} {r : List ℕ} {φ : ℕ → ℕ}

theorem tC_reach1 (u v : ℕ) (h : v ∈ reachLe G 1 u) (hne : u ≠ v) : G.IsArc u v := by
  simp only [reachLe, Function.iterate_one, Finset.mem_union, Finset.mem_singleton] at h
  rcases h with h | h
  · exact absurd h.symm hne
  · unfold outNbrs at h
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_singleton,
      decide_eq_true_eq] at h
    obtain ⟨⟨a1, a2, a3⟩, ⟨ha, rfl⟩, rfl⟩ := h
    exact ⟨a3, ha⟩

variable (hp : padN G.n = G.n) (hr : r ∈ tGuesses G) (hc : ∀ h < tZ G.n, (cval G r φ h).isSome)
include hp hr hc

theorem tC_v_lt (k : ℕ) : tC_v G r φ k < G.n := by
  have h3 := tS_two_le hp
  unfold tC_v
  split_ifs
  · omega
  · rcases tC_T_lt (G := G) (r := r) (φ := φ) (tDelta G.n - 1) (k / 2) with h | h
    · exact h.2.1
    · rw [h]; show 0 < G.n; omega
  · rcases tC_T_lt (G := G) (r := r) (φ := φ) (tDelta G.n - 1) (k / 2 - 1) with h | h
    · exact h.2.2
    · rw [h]; show 0 < G.n; omega

theorem tC_v_odd (i : ℕ) : tC_v G r φ (2 * i + 1) = (tC_T G r φ (tDelta G.n - 1) i).2.1 := by
  unfold tC_v
  rw [if_neg (by omega), if_pos (by omega), show (2 * i + 1) / 2 = i by omega]

theorem tC_v_even (i : ℕ) : tC_v G r φ (2 * i + 2) = (tC_T G r φ (tDelta G.n - 1) i).2.2 := by
  unfold tC_v
  rw [if_neg (by omega), if_neg (by omega), show (2 * i + 2) / 2 - 1 = i by omega]

theorem tC_shape : ∀ k ℓ, ℓ + k = tDelta G.n - 1 → ∀ i < 2 ^ ℓ,
    tC_T G r φ ℓ i = (tC_v G r φ (2 * i * 2 ^ (tDelta G.n - ℓ - 1)),
      tC_v G r φ ((2 * i + 1) * 2 ^ (tDelta G.n - ℓ - 1)),
      tC_v G r φ ((2 * i + 2) * 2 ^ (tDelta G.n - ℓ - 1))) := by
  have h3 := tS_two_le hp
  have hδ := tS_delta_pos G.n
  intro k
  induction k with
  | zero =>
    intro ℓ hℓ i hi
    have e0 : tDelta G.n - ℓ - 1 = 0 := by omega
    have : ℓ = tDelta G.n - 1 := by omega
    subst this
    rw [e0, pow_zero, mul_one, mul_one, mul_one, tC_v_odd hp hr hc, tC_v_even hp hr hc]
    refine Prod.ext ?_ rfl
    have hF := tC_T_first hp hr hc (tDelta G.n - 1) (by omega)
    rcases i with _ | j
    · simp only [mul_zero]; unfold tC_v; simp [hF.1]
    · rw [show 2 * (j + 1) = 2 * j + 2 by ring, tC_v_even hp hr hc]
      exact hF.2 j hi
  | succ k ih =>
    intro ℓ hℓ i hi
    have hℓ1 : ℓ + 1 < tDelta G.n := by omega
    have hi0 : 2 * i < 2 ^ (ℓ + 1) := by rw [pow_succ]; omega
    have hi1 : 2 * i + 1 < 2 ^ (ℓ + 1) := by rw [pow_succ]; omega
    have A := ih (ℓ + 1) (by omega) _ hi0
    have B := ih (ℓ + 1) (by omega) _ hi1
    have eA := tC_T_ep hp hr hc ℓ (2 * i) hℓ1 hi0
    have eB := tC_T_ep hp hr hc ℓ (2 * i + 1) hℓ1 hi1
    have d0 : 2 * i / 2 = i := by omega
    have d1 : (2 * i + 1) / 2 = i := by omega
    have m0 : 2 * i % 2 = 0 := by omega
    have m1 : (2 * i + 1) % 2 = 1 := by omega
    simp only [tC_half, d0, d1, m0, m1, if_pos, one_ne_zero, if_false] at eA eB
    have hcc : 2 ^ (tDelta G.n - ℓ - 1) = 2 * 2 ^ (tDelta G.n - (ℓ + 1) - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hcc]
    set c := 2 ^ (tDelta G.n - (ℓ + 1) - 1)
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [← eA.1, A]; simp only; congr 1; ring
    · rw [← eA.2, A]; simp only; congr 1; ring
    · rw [← eB.2, B]; simp only; congr 1; ring

theorem tC_shape' (ℓ : ℕ) (hℓ : ℓ < tDelta G.n) (i : ℕ) (hi : i < 2 ^ ℓ) :
    tC_T G r φ ℓ i = (tC_v G r φ (2 * i * 2 ^ (tDelta G.n - ℓ - 1)),
      tC_v G r φ ((2 * i + 1) * 2 ^ (tDelta G.n - ℓ - 1)),
      tC_v G r φ ((2 * i + 2) * 2 ^ (tDelta G.n - ℓ - 1))) :=
  tC_shape hp hr hc (tDelta G.n - 1 - ℓ) ℓ (by omega) i hi

theorem tC_rep (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < G.n) :
    ∃ i < 2 ^ (tDelta G.n - 1), (k = 2 * i + 1 ∧ tC_v G r φ k = (tC_T G r φ (tDelta G.n - 1) i).2.1) ∨
      (k = 2 * i + 2 ∧ tC_v G r φ k = (tC_T G r φ (tDelta G.n - 1) i).2.2) := by
  have hn := tS_n_eq hp
  have hδ := tS_delta_pos G.n
  have hm : 2 ^ tDelta G.n = 2 * 2 ^ (tDelta G.n - 1) := by
    rw [← pow_succ']; congr 1; omega
  obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' (k - 1)
  · refine ⟨i, by omega, Or.inl ⟨by omega, ?_⟩⟩
    rw [show k = 2 * i + 1 by omega, tC_v_odd hp hr hc]
  · refine ⟨i, by omega, Or.inr ⟨by omega, ?_⟩⟩
    rw [show k = 2 * i + 2 by omega, tC_v_even hp hr hc]

theorem tC_v_inj (k k' : ℕ) (hk : k < G.n) (hk' : k' < G.n) (h : tC_v G r φ k = tC_v G r φ k') :
    k = k' := by
  have h3 := tS_two_le hp
  have hδ := tS_delta_pos G.n
  have hL : tDelta G.n - 1 < tDelta G.n := by omega
  have hQ := tC_pair_nodup _ (fun t : ℕ × ℕ × ℕ => t.2.1) (fun t : ℕ × ℕ × ℕ => t.2.2)
    (tC_base hp hr hc).1
  have h0 := (tC_base hp hr hc).2
  have mem : ∀ i < 2 ^ (tDelta G.n - 1), tC_T G r φ (tDelta G.n - 1) i ∈ tC_Y G r φ (tDelta G.n - 1) :=
    fun i hi => (tC_T_mem hp hr hc _ hL i hi).1
  have nz : ∀ j, 1 ≤ j → j < G.n → tC_v G r φ j ≠ 0 := by
    intro j hj1 hjn hz
    obtain ⟨i, hi, ⟨-, he⟩ | ⟨-, he⟩⟩ := tC_rep hp hr hc j hj1 hjn
    · apply h0; unfold tC_ML; rw [List.mem_flatMap]
      exact ⟨_, mem i hi, by rw [← he, hz]; simp⟩
    · apply h0; unfold tC_ML; rw [List.mem_flatMap]
      exact ⟨_, mem i hi, by rw [← he, hz]; simp⟩
  have v0 : tC_v G r φ 0 = 0 := by simp [tC_v]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rcases Nat.eq_zero_or_pos k' with rfl | hk1'
    · rfl
    · exact absurd (h.symm.trans v0) (nz k' hk1' hk')
  rcases Nat.eq_zero_or_pos k' with rfl | hk1'
  · exact absurd (h.trans v0) (nz k hk1 hk)
  obtain ⟨i, hi, ⟨hki, he⟩ | ⟨hki, he⟩⟩ := tC_rep hp hr hc k hk1 hk <;>
  obtain ⟨j, hj, ⟨hkj, he'⟩ | ⟨hkj, he'⟩⟩ := tC_rep hp hr hc k' hk1' hk' <;>
  rw [he, he'] at h
  · have := tC_T_inj hp hr hc _ hL i hi j hj (List.inj_on_of_nodup_map hQ.1 (mem i hi) (mem j hj) h)
    omega
  · exact absurd h (hQ.2.2 _ (mem i hi) _ (mem j hj))
  · exact absurd h.symm (hQ.2.2 _ (mem j hj) _ (mem i hi))
  · have := tC_T_inj hp hr hc _ hL i hi j hj (List.inj_on_of_nodup_map hQ.2.1 (mem i hi) (mem j hj) h)
    omega

theorem tC_arc (k : ℕ) (hk : k < 2 ^ tDelta G.n) : G.IsArc (tC_v G r φ k) (tC_v G r φ (k + 1)) := by
  have h3 := tS_two_le hp
  have hδ := tS_delta_pos G.n
  have hL : tDelta G.n - 1 < tDelta G.n := by omega
  have hm : 2 ^ tDelta G.n = 2 * 2 ^ (tDelta G.n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have e0 : tDelta G.n - (tDelta G.n - 1) - 1 = 0 := by omega
  have key : ∀ i < 2 ^ (tDelta G.n - 1), G.IsArc (tC_v G r φ (2 * i)) (tC_v G r φ (2 * i + 1)) ∧
      G.IsArc (tC_v G r φ (2 * i + 1)) (tC_v G r φ (2 * i + 2)) := by
    intro i hi
    have hm' := tC_Y_dom _ _ (tC_T_mem hp hr hc _ hL i hi).1
    rw [tC_shape' hp hr hc _ hL i hi] at hm'
    simp only [e0, pow_zero, mul_one] at hm'
    have := (tS_mem_tDom _ _ _ _ _ _).1 hm'
    rw [e0, pow_zero] at this
    exact ⟨tC_reach1 _ _ this.2.2.2.2.2.2.2.1 this.2.2.2.2.2.1,
      tC_reach1 _ _ this.2.2.2.2.2.2.2.2.1 this.2.2.2.2.2.2.1⟩
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
  · exact (key i (by omega)).1
  · exact (key i (by omega)).2

theorem tC_close : G.IsArc (tC_v G r φ (2 ^ tDelta G.n)) 0 := by
  have h3 := tS_two_le hp
  have hδ := tS_delta_pos G.n
  have hm' := tC_Y_dom _ _ (tC_T_mem hp hr hc 0 (by omega) 0 (by simp)).1
  rw [tC_shape' hp hr hc 0 (by omega) 0 (by simp)] at hm'
  have := ((tS_mem_tDom _ _ _ _ _ _).1 hm').2.2.2.2.2.2.2.2.2 rfl
  obtain ⟨a, ha, he⟩ := List.mem_map.1 this.2
  have hm : (2 * 0 + 2) * 2 ^ (tDelta G.n - 0 - 1) = 2 ^ tDelta G.n := by
    rw [show tDelta G.n - 0 - 1 = tDelta G.n - 1 by omega, ← pow_succ']
    congr 1; omega
  rw [hm] at he
  obtain ⟨a1, a2, a3⟩ := a
  simp only [Prod.mk.injEq] at he
  rw [← he.1, ← he.2]
  exact ⟨a3, ha⟩

theorem tC_exists_s : ∃ s : Fin G.n → Fin G.n, G.IsHam s ∧ ∀ k < G.n, tourV G s k = tC_v G r φ k := by
  have h3 := tS_two_le hp
  have hn := tS_n_eq hp
  let e : Fin G.n → Fin G.n := fun k => ⟨tC_v G r φ k, tC_v_lt hp hr hc k⟩
  have he : Function.Bijective e := by
    rw [← Finite.injective_iff_bijective]
    intro a b h
    exact Fin.ext (tC_v_inj hp hr hc a b a.isLt b.isLt (congrArg Fin.val h))
  let E := Equiv.ofBijective e he
  have hE : ∀ k, (E k : ℕ) = tC_v G r φ k := fun k => rfl
  let s : Fin G.n → Fin G.n := fun x => E ⟨(E.symm x + 1) % G.n, Nat.mod_lt _ (by omega)⟩
  have hsE : ∀ k : Fin G.n, s (E k) = E ⟨(k + 1) % G.n, Nat.mod_lt _ (by omega)⟩ := by
    intro k; simp only [s, Equiv.symm_apply_apply]
  have hit : ∀ j (k : Fin G.n), s^[j] (E k) = E ⟨(k + j) % G.n, Nat.mod_lt _ (by omega)⟩ := by
    intro j
    induction j with
    | zero => intro k; simp [Nat.mod_eq_of_lt k.isLt]
    | succ j ih =>
      intro k
      rw [Function.iterate_succ_apply, hsE, ih]
      congr 2
      simp only [Nat.mod_add_mod]; congr 1; ring
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨k, rfl⟩ := E.surjective x
    rw [hsE, hE, hE]
    show G.IsArc (tC_v G r φ k) (tC_v G r φ (((k : ℕ) + 1) % G.n))
    by_cases hk : (k : ℕ) + 1 < G.n
    · rw [Nat.mod_eq_of_lt hk]; exact tC_arc hp hr hc k (by omega)
    · have : (k : ℕ) = 2 ^ tDelta G.n := by have := k.isLt; omega
      rw [show ((k : ℕ) + 1) % G.n = 0 by rw [show (k : ℕ) + 1 = G.n by omega, Nat.mod_self]]
      rw [this, show tC_v G r φ 0 = 0 by simp [tC_v]]
      exact tC_close hp hr hc
  · intro x y
    obtain ⟨a, rfl⟩ := E.surjective x
    obtain ⟨b, rfl⟩ := E.surjective y
    refine ⟨b + G.n - a, ?_⟩
    rw [hit]; congr 1; ext; simp only
    rw [show (a : ℕ) + (b + G.n - a) = b + G.n by have := a.isLt; omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt b.isLt]
  · intro k hk
    have hx : (⟨0, by omega⟩ : Fin G.n) = E ⟨0, by omega⟩ := by
      apply Fin.ext; rw [hE]; simp [tC_v]
    rw [tS_tourV_eq s (by omega), hx, hit, hE]
    simp only [zero_add, Nat.mod_eq_of_lt hk]

end Shape

theorem tour_complete (G : Digraph) (hwf : G.WellFormed) (hp : padN G.n = G.n) (r : List ℕ)
    (hr : r ∈ tGuesses G) (φ : ℕ → ℕ) (hφ : ∀ x, φ x ≤ 1) (a : ℕ) (hsat : tSat G r φ a) :
    ∃ s : Fin G.n → Fin G.n, G.IsHam s ∧ G.hamWt s = a ∧ tourGuess G s = r ∧
      ∀ b ∈ bList (tDelta G.n) (tZ G.n), bSet G r φ b = some (tourZ G s b.1 b.2.1 b.2.2) := by
  have hc := hsat.1
  have h3 := tS_two_le hp
  have hδ := tS_delta_pos G.n
  have hz := tS_tZ_pos G.n (by omega)
  obtain ⟨s, hs, hv⟩ := tC_exists_s hp hr hc
  have htt : ∀ ℓ < tDelta G.n, ∀ i < 2 ^ ℓ, tS_tt G s ℓ i = tC_T G r φ ℓ i := by
    intro ℓ hℓ i hi
    rw [tS_tt_eq ℓ i hℓ, tC_shape' hp hr hc ℓ hℓ i hi,
      show 2 * i * 2 ^ (tDelta G.n - ℓ - 1) = (2 * i) * 2 ^ (tDelta G.n - ℓ - 1) from rfl,
      hv _ (tS_pos_lt hp ℓ i (2 * i) hℓ hi (by omega)),
      hv _ (tS_pos_lt hp ℓ i (2 * i + 1) hℓ hi (by omega)),
      hv _ (tS_pos_lt hp ℓ i (2 * i + 2) hℓ hi (by omega))]
  have hTri : ∀ ℓ < tDelta G.n, ∀ t, t ∈ tourTri G s ℓ ↔ t ∈ tC_Y G r φ ℓ := by
    intro ℓ hℓ t
    rw [tS_mem_tourTri ℓ hℓ]
    constructor
    · rintro ⟨i, hi, rfl⟩; rw [htt ℓ hℓ i hi]; exact (tC_T_mem hp hr hc ℓ hℓ i hi).1
    · intro ht
      obtain ⟨i, hi, rfl⟩ := tC_T_surj hp hr hc ℓ hℓ t ht
      exact ⟨i, hi, htt ℓ hℓ i hi⟩
  have hZ : ∀ ℓ p q, ℓ < tDelta G.n → p < tZ G.n → q < tZ G.n →
      tourZ G s ℓ p q = tC_S G r φ ℓ p q := by
    intro ℓ p q hℓ hpz hqz
    obtain ⟨c, hcc, he⟩ := tC_S_spec ℓ p q (tC_some hp hr hc ℓ p q hℓ hpz hqz)
    have hU := SC.unrankSub_spec _ _ _ hcc
    rw [he]
    show (tS_J G s ℓ p q).map _ = _
    congr 1
    apply tS_eq_of_gt _ _ (tS_J_pairwise ℓ p q) hU.2.1
    intro i
    unfold tS_J
    simp only [List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hT⟩
      rw [hTri ℓ hℓ] at hT
      have hD : (tDom G ℓ p q).getD i (0, 0, 0) ∈ tDom G ℓ p q := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      obtain ⟨p', -, q', -, hS⟩ := (tC_mem_Y ℓ _).1 hT
      have g1 := tC_S_grp ℓ p' q' _ hS
      have g2 := tS_dom_grp ℓ p q _ hD
      have : p' = p := g1.1.symm.trans g2.1
      subst this
      have : q' = q := g1.2.symm.trans g2.2
      subst this
      rw [he, List.mem_map] at hS
      obtain ⟨i', hi', he'⟩ := hS
      have hi'' := hU.2.2 i' hi'
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi''] at he'
      have := (List.Nodup.getElem_inj_iff (tDom_nodup G ℓ _ _)).1 he'
      rw [← this]; exact hi'
    · intro hi
      refine ⟨hU.2.2 i hi, ?_⟩
      rw [hTri ℓ hℓ, tC_mem_Y]
      exact ⟨p, hpz, q, hqz, by rw [he]; exact List.mem_map_of_mem hi⟩
  have hB : ∀ b ∈ bList (tDelta G.n) (tZ G.n), bSet G r φ b = some (tourZ G s b.1 b.2.1 b.2.2) := by
    rintro ⟨ℓ, p, q⟩ hb
    obtain ⟨hℓ, hpz, hqz⟩ := (tS_mem_bList _ _ _ _ _).1 hb
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (tC_some hp hr hc ℓ p q hℓ hpz hqz)
    rw [hx, hZ ℓ p q hℓ hpz hqz]
    unfold tC_S; rw [hx]; rfl
  refine ⟨s, hs, ?_, ?_, hB⟩
  · exact (tS_tsat_of_tour hp hs r φ hB).2.symm.trans hsat.2
  · have hrl := ((tS_mem_allLists _ _ r).1 (List.mem_filter.1 hr).1).1
    apply List.ext_getElem (by rw [hrl]; simp [tourGuess, tS_bList_length])
    intro j h1 h2
    have hj : j < tDelta G.n * tZ G.n * tZ G.n := by rw [← hrl]; exact h2
    set z := tZ G.n
    have hℓ : j / (z * z) < tDelta G.n := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [← mul_assoc]; exact hj
    have hpz : j / z % z < z := Nat.mod_lt _ hz
    have hqz : j % z < z := Nat.mod_lt _ hz
    have hidx : bIdx z (j / (z * z)) (j / z % z) (j % z) = j := by
      unfold bIdx
      rw [← Nat.div_div_eq_div_mul, Nat.div_add_mod', Nat.div_add_mod']
    have hb := bList_getD (tDelta G.n) z _ _ _ hℓ hpz hqz
    rw [hidx, List.getD_eq_getElem _ _ (by rw [tS_bList_length]; exact hj)] at hb
    simp only [tourGuess, List.getElem_map]
    rw [hb.2.1]
    simp only
    rw [hZ _ _ _ hℓ hpz hqz, tC_S_length hp hr hc _ _ _ hℓ hpz hqz]
    unfold rAt
    rw [hidx, List.getD_eq_getElem _ _ h2]

theorem tourZ_inj (G : Digraph) (hwf : G.WellFormed) (hp : padN G.n = G.n)
    (s s' : Fin G.n → Fin G.n) (hs : G.IsHam s) (hs' : G.IsHam s')
    (h : ∀ b ∈ bList (tDelta G.n) (tZ G.n),
      tourZ G s b.1 b.2.1 b.2.2 = tourZ G s' b.1 b.2.1 b.2.2) : s = s' := by
  have h3 := tS_two_le hp
  have hn := tS_n_eq hp
  have hδ := tS_delta_pos G.n
  have hz := tS_tZ_pos G.n (by omega)
  have hL : tDelta G.n - 1 < tDelta G.n := by omega
  have hm : 2 ^ tDelta G.n = 2 * 2 ^ (tDelta G.n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have e0 : tDelta G.n - (tDelta G.n - 1) - 1 = 0 := by omega
  have hTri : ∀ t ∈ tourTri G s (tDelta G.n - 1), t ∈ tourTri G s' (tDelta G.n - 1) := by
    intro t ht
    have h1 := (tS_mem_tourZ' hp hs _ (t.2.1 % tZ G.n) (t.2.2 % tZ G.n) hL t).2 ⟨ht, rfl, rfl⟩
    rw [h (_, _, _) ((tS_mem_bList _ _ _ _ _).2 ⟨hL, Nat.mod_lt _ hz, Nat.mod_lt _ hz⟩)] at h1
    exact ((tS_mem_tourZ' hp hs' _ _ _ hL t).1 h1).1
  have ttL : ∀ (σ : Fin G.n → Fin G.n) (i : ℕ), tS_tt G σ (tDelta G.n - 1) i =
      (tourV G σ (2 * i), tourV G σ (2 * i + 1), tourV G σ (2 * i + 2)) := by
    intro σ i; rw [tS_tt_eq _ i hL, e0, pow_zero, mul_one, mul_one, mul_one]
  have step : ∀ i < 2 ^ (tDelta G.n - 1), tourV G s (2 * i) = tourV G s' (2 * i) →
      tourV G s (2 * i + 1) = tourV G s' (2 * i + 1) ∧
        tourV G s (2 * i + 2) = tourV G s' (2 * i + 2) := by
    intro i hi he
    have hm1 := hTri _ ((tS_mem_tourTri _ hL _).2 ⟨i, hi, rfl⟩)
    obtain ⟨j, hj, hje⟩ := (tS_mem_tourTri _ hL _).1 hm1
    rw [ttL, ttL] at hje
    simp only [Prod.mk.injEq] at hje
    have : j = i := by
      have := tS_tourV_inj hp hs' (2 * j) (2 * i) (by omega) (by omega) (hje.1.trans he)
      omega
    subst this
    exact ⟨hje.2.1.symm, hje.2.2.symm⟩
  have even : ∀ i ≤ 2 ^ (tDelta G.n - 1), tourV G s (2 * i) = tourV G s' (2 * i) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have := (step i (by omega) (ih (by omega))).2
      rwa [show 2 * (i + 1) = 2 * i + 2 by ring]
  have all : ∀ k ≤ G.n, tourV G s k = tourV G s' k := by
    intro k hk
    by_cases hkn : k = G.n
    · rw [hkn, tS_tourV_n hp hs, tS_tourV_n hp hs']
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact even i (by omega)
    · exact (step i (by omega) (even i (by omega))).1
  funext x
  obtain ⟨k, hk, hkx⟩ := tS_tourV_surj hp hs x.1 x.isLt
  have hx : x = ⟨tourV G s k, tS_tourV_lt hp k⟩ := Fin.ext hkx.symm
  have hx' : x = ⟨tourV G s' k, tS_tourV_lt hp k⟩ := Fin.ext ((all k (by omega)).symm.trans hkx).symm
  apply Fin.ext
  have a1 : (s x : ℕ) = tourV G s (k + 1) := by
    rw [tS_tourV_succ, hx]; unfold succN; rw [dif_pos (tS_tourV_lt hp k)]
  have a2 : (s' x : ℕ) = tourV G s' (k + 1) := by
    rw [tS_tourV_succ, hx']; unfold succN; rw [dif_pos (tS_tourV_lt hp k)]
  rw [a1, a2, all (k + 1) (by omega)]

end RingCSP.Cont
