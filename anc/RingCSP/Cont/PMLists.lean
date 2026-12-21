module

public import RingCSP.Cont.PMDefs

@[expose] public section

namespace RingCSP.Cont.Pack

open Finset

/-- The Finset sets of a list of lists. -/
abbrev setsF (S : List (List ℕ)) : ℕ → Finset ℕ := fun i => (S.getD i []).toFinset

/-- The weight function of a weight list. -/
abbrev wtF (w : List ℕ) : ℕ → ℕ := fun i => w.getD i 0

theorem mem_sortN (l : List ℕ) (a : ℕ) : a ∈ sortN l ↔ a ∈ l :=
  (List.mergeSort_perm _ _).mem_iff

theorem pw_lt_of_le_nodup {l : List ℕ} (h1 : l.Pairwise (· ≤ ·)) (h2 : l.Nodup) :
    l.Pairwise (· < ·) :=
  (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2

theorem sortN_sorted (l : List ℕ) (h : l.Nodup) : (sortN l).Pairwise (· < ·) := by
  apply pw_lt_of_le_nodup
  · have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) l
    simpa [sortN] using this
  · exact (List.mergeSort_perm _ _).nodup_iff.mpr h

theorem eq_of_toFinset_eq {Q R : List ℕ} (hQ : Q.Pairwise (· < ·)) (hR : R.Pairwise (· < ·))
    (h : Q.toFinset = R.toFinset) : Q = R :=
  hQ.eq_of_mem_iff hR fun a => by
    rw [← List.mem_toFinset, h, List.mem_toFinset]

theorem sort_toFinset_eq {Q : List ℕ} (hQ : Q.Pairwise (· < ·)) :
    Q.toFinset.sort (· ≤ ·) = Q :=
  (List.toFinset_sort _ hQ.nodup).mpr (hQ.imp le_of_lt)

theorem foldr_max_eq (l : List ℕ) : l.foldr max 0 = l.toFinset.sup id := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.toFinset_cons, Finset.sup_insert, ih]

theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  rw [foldr_max_eq]
  exact Finset.le_sup (f := id) (List.mem_toFinset.mpr h)

theorem mem_getD_iff (S : List (List ℕ)) (a : ℕ) :
    a ∈ S.flatten ↔ ∃ i < S.length, a ∈ S.getD i [] := by
  simp only [List.mem_flatten]
  constructor
  · rintro ⟨l, hl, ha⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
    exact ⟨i, hi, by simpa [List.getD_eq_getElem?_getD, hi] using ha⟩
  · rintro ⟨i, hi, ha⟩
    exact ⟨S[i], List.getElem_mem hi, by simpa [List.getD_eq_getElem?_getD, hi] using ha⟩

theorem getD_mem_or (S : List (List ℕ)) (i : ℕ) : S.getD i [] ∈ S ∨ S.getD i [] = [] := by
  by_cases hi : i < S.length
  · left; simp [List.getD_eq_getElem?_getD, hi]
  · right; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : S.length ≤ i)]

theorem uniL_sorted (PS : List (List ℕ)) (Q : List ℕ) : (uniL PS Q).Pairwise (· < ·) := by
  exact sortN_sorted _ (List.nodup_dedup _)

theorem uniL_toFinset (PS : List (List ℕ)) (Q : List ℕ) :
    (uniL PS Q).toFinset = uni (setsF PS) Q.toFinset := by
  ext a
  simp [uniL, uni, mem_sortN]

theorem uniL_mem (PS : List (List ℕ)) (Q : List ℕ) (a : ℕ) :
    a ∈ uniL PS Q ↔ ∃ i ∈ Q, a ∈ PS.getD i [] := by
  simp [uniL, mem_sortN]

theorem wtL_eq (w : List ℕ) (Q : List ℕ) (hQ : Q.Nodup) : wtL w Q = setWt (wtF w) Q.toFinset := by
  unfold wtL setWt
  exact (List.sum_toFinset (fun i => w.getD i 0) hQ).symm

theorem orderedInsert_sorted (a : ℕ) (Q : List ℕ) (hQ : Q.Pairwise (· < ·)) (ha : a ∉ Q) :
    (Q.orderedInsert (· ≤ ·) a).Pairwise (· < ·) := by
  apply pw_lt_of_le_nodup
  · exact (hQ.imp le_of_lt).orderedInsert a Q
  · exact (List.perm_orderedInsert _ a Q).nodup_iff.mpr (List.nodup_cons.mpr ⟨ha, hQ.nodup⟩)

theorem extendL_sorted (m : ℕ) (PS : List (List ℕ)) (L : List (List ℕ))
    (hL : ∀ Q ∈ L, Q.Pairwise (· < ·)) : ∀ Q ∈ extendL m PS L, Q.Pairwise (· < ·) := by
  intro Q hQ
  simp only [extendL, List.mem_flatMap, List.mem_map, List.mem_filter] at hQ
  obtain ⟨Q0, hQ0, a, ⟨_, ha⟩, rfl⟩ := hQ
  apply orderedInsert_sorted _ _ (hL Q0 hQ0)
  simp at ha
  exact ha.1

set_option linter.unusedVariables false in
theorem extendL_map (m : ℕ) (PS : List (List ℕ)) (L : List (List ℕ))
    (hL : ∀ Q ∈ L, Q.Pairwise (· < ·)) :
    (extendL m PS L).map List.toFinset = extend m (setsF PS) (L.map List.toFinset) := by
  rw [extendL, extend, List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro Q _
  rw [List.map_map]
  have : ∀ a, (!Q.contains a && disjL (PS.getD a []) (uniL PS Q)) =
      decide (a ∉ Q.toFinset ∧ Disjoint (setsF PS a) (uni (setsF PS) Q.toFinset)) := by
    intro a
    rw [← uniL_toFinset]
    simp only [disjL, Finset.disjoint_left, List.mem_toFinset, setsF]
    congr 1
    rw [Bool.eq_iff_iff]
    simp [List.all_eq_true]
  simp only [this]
  apply List.map_congr_left
  intro a _
  ext x
  simp [List.mem_orderedInsert]

/-- `LexLt` on equal-length increasing lists, via membership. -/
theorem lex_iff_aux : ∀ (Q R : List ℕ), Q.Pairwise (· < ·) → R.Pairwise (· < ·) →
    Q.length = R.length →
    (Q < R ↔ ∃ i ∈ Q, i ∉ R ∧ ∀ j < i, (j ∈ Q ↔ j ∈ R))
  | [], [], _, _, _ => by simp
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: Q, b :: R, hQ, hR, h => by
    rw [List.pairwise_cons] at hQ hR
    simp only [List.length_cons, add_left_inj] at h
    rw [List.cons_lt_cons_iff]
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp only [hab, true_or, true_iff]
      refine ⟨a, List.mem_cons_self, ?_, ?_⟩
      · intro hm
        rcases List.mem_cons.mp hm with h1 | h1
        · omega
        · have := hR.1 a h1; omega
      · intro j hj
        constructor
        · intro hm
          rcases List.mem_cons.mp hm with h1 | h1
          · omega
          · have := hQ.1 j h1; omega
        · intro hm
          rcases List.mem_cons.mp hm with h1 | h1
          · omega
          · have := hR.1 j h1; omega
    · simp only [lt_irrefl, true_and, false_or]
      rw [lex_iff_aux Q R hQ.2 hR.2 h]
      constructor
      · rintro ⟨i, hi, hiR, hj⟩
        have hai : a < i := hQ.1 i hi
        refine ⟨i, List.mem_cons_of_mem _ hi, ?_, ?_⟩
        · intro hm
          rcases List.mem_cons.mp hm with h1 | h1
          · omega
          · exact hiR h1
        · intro j hji
          by_cases hja : j = a
          · subst hja; simp
          · simp only [List.mem_cons, hja, false_or]
            exact hj j hji
      · rintro ⟨i, hi, hiR, hj⟩
        have hia : i ≠ a := fun h => hiR (h ▸ List.mem_cons_self)
        refine ⟨i, ?_, fun h => hiR (List.mem_cons_of_mem _ h), ?_⟩
        · simpa [hia] using hi
        · intro j hji
          have := hj j hji
          by_cases hja : j = a
          · subst hja
            constructor
            · intro h1; exact absurd (hQ.1 j h1) (lt_irrefl _)
            · intro h1; exact absurd (hR.1 j h1) (lt_irrefl _)
          · simpa [hja] using this
    · have h1 : ¬ (a < b) := by omega
      have h2 : ¬ (a = b) := by omega
      simp only [h1, h2, false_and, or_self, false_iff, not_exists, not_and]
      intro i hi hiR hj
      have hbQ : b ∉ a :: Q := by
        intro hm
        rcases List.mem_cons.mp hm with h3 | h3
        · omega
        · have := hQ.1 b h3; omega
      have hai : a ≤ i := by
        rcases List.mem_cons.mp hi with h3 | h3
        · omega
        · have := hQ.1 i h3; omega
      exact hbQ ((hj b (by omega)).mpr List.mem_cons_self)

theorem lexLtL_iff (Q R : List ℕ) (hQ : Q.Pairwise (· < ·)) (hR : R.Pairwise (· < ·)) :
    lexLtL Q R = true ↔ LexLt Q.toFinset R.toFinset := by
  unfold lexLtL LexLt
  rw [List.toFinset_card_of_nodup hQ.nodup, List.toFinset_card_of_nodup hR.nodup]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.mem_toFinset]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, (lex_iff_aux Q R hQ hR h1).mp h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, (lex_iff_aux Q R hQ hR h1).mpr h2⟩

theorem prefLeL_eq (w : List ℕ) (Q R : List ℕ) (hQ : Q.Pairwise (· < ·)) (hR : R.Pairwise (· < ·)) :
    prefLeL w Q R = decide (PrefLt (wtF w) Q.toFinset R.toFinset ∨ Q.toFinset = R.toFinset) := by
  have hl := lexLtL_iff Q R hQ hR
  have he : Q.toFinset = R.toFinset ↔ Q = R :=
    ⟨eq_of_toFinset_eq hQ hR, fun h => h ▸ rfl⟩
  unfold prefLeL PrefLt
  rw [wtL_eq w Q hQ.nodup, wtL_eq w R hR.nodup]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, hl, he]
  constructor
  · rintro (h | ⟨h1, h2 | h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr h2
  · rintro ((h | ⟨h1, h2⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · subst h; exact Or.inr ⟨rfl, Or.inr rfl⟩

theorem sortPrefL_map (w : List ℕ) (L : List (List ℕ)) (hL : ∀ Q ∈ L, Q.Pairwise (· < ·)) :
    (sortPrefL w L).map List.toFinset = sortPref (wtF w) (L.map List.toFinset) := by
  unfold sortPrefL sortPref
  exact List.map_mergeSort fun a ha b hb => prefLeL_eq w a b (hL a ha) (hL b hb)

theorem uniL_beq (PS : List (List ℕ)) (Q R : List ℕ) :
    (uniL PS R == uniL PS Q) = decide (uni (setsF PS) R.toFinset = uni (setsF PS) Q.toFinset) := by
  rw [← uniL_toFinset, ← uniL_toFinset]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => h ▸ rfl, eq_of_toFinset_eq (uniL_sorted _ _) (uniL_sorted _ _)⟩

theorem firstPerUnionL_fold (PS : List (List ℕ)) (L : List (List ℕ)) (K : List (List ℕ)) :
    (L.foldl (fun kept Q => if kept.any (fun R => uniL PS R == uniL PS Q) then kept
      else kept ++ [Q]) K).map List.toFinset =
    (L.map List.toFinset).foldl (fun kept Q => if kept.any (fun R => decide
      (uni (setsF PS) R = uni (setsF PS) Q)) then kept else kept ++ [Q]) (K.map List.toFinset) := by
  induction L generalizing K with
  | nil => rfl
  | cons Q L ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    congr 1
    simp only [List.any_map, Function.comp_def, uniL_beq]
    split <;> simp

theorem firstPerUnionL_map (PS : List (List ℕ)) (L : List (List ℕ)) :
    (firstPerUnionL PS L).map List.toFinset = firstPerUnion (setsF PS) (L.map List.toFinset) := by
  exact firstPerUnionL_fold PS L []

theorem flatten_toFinset (S : List (List ℕ)) :
    S.flatten.toFinset = (range S.length).biUnion (setsF S) := by
  ext a
  simp only [List.mem_toFinset, mem_getD_iff, Finset.mem_biUnion, Finset.mem_range]

theorem freshL_eq (S : List (List ℕ)) : freshL S = fresh S.length (setsF S) := by
  unfold freshL fresh
  rw [foldr_max_eq, flatten_toFinset]

theorem pbound_eq (d : ℕ) (S : List (List ℕ)) : pbound d S = padBound d S.length (setsF S) := by
  unfold pbound padBound
  rw [freshL_eq]

theorem padL_sorted (d : ℕ) (S : List (List ℕ)) (hS : ∀ A ∈ S, A.Pairwise (· < ·)) (i : ℕ) :
    (padL d S i).Pairwise (· < ·) := by
  unfold padL
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rcases getD_mem_or S i with h | h
    · exact hS _ h
    · rw [h]; exact List.Pairwise.nil
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => by omega
  · intro a ha b hb
    simp only [List.mem_map] at hb
    obtain ⟨t, _, rfl⟩ := hb
    have : a ≤ S.flatten.foldr max 0 := by
      apply le_foldr_max
      rcases getD_mem_or S i with h | h
      · exact List.mem_flatten.mpr ⟨_, h, ha⟩
      · rw [h] at ha; simp at ha
    unfold freshL
    omega

theorem padL_toFinset (d : ℕ) (S : List (List ℕ)) (hS : ∀ A ∈ S, A.Nodup) (i : ℕ) :
    (padL d S i).toFinset = padA d S.length (setsF S) i := by
  have hn : (S.getD i []).Nodup := by
    rcases getD_mem_or S i with h | h
    · exact hS _ h
    · rw [h]; exact List.nodup_nil
  unfold padL padA setsF
  rw [List.toFinset_card_of_nodup hn, ← freshL_eq]
  ext x
  simp

theorem psetsL_getD (d : ℕ) (S : List (List ℕ)) (i : ℕ) (hi : i < S.length) :
    (psetsL d S).getD i [] = padL d S i := by
  simp [psetsL, List.getD_eq_getElem?_getD, hi]

theorem freqOutL_sorted (m D : ℕ) (L : List (List ℕ)) :
    ∀ F ∈ freqOutL m D L, F.Pairwise (· < ·) := by
  intro F hF
  simp only [freqOutL, List.mem_flatMap, List.mem_map] at hF
  obtain ⟨_, _, s, _, rfl⟩ := hF
  exact List.pairwise_lt_range.filter _

theorem subLL_map (L : List (List ℕ)) (Z : List ℕ) :
    subL (L.map List.toFinset) Z.toFinset = (subLL L Z).map List.toFinset := by
  unfold subL subLL
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro Q _
  rw [eq_comm, Bool.eq_iff_iff]
  simp [Finset.subset_iff, List.all_eq_true]

theorem freqSetL_toFinset (m D : ℕ) (L : List (List ℕ)) (Z : List ℕ) :
    (freqSetL m D L Z).toFinset = freqSet m D (L.map List.toFinset) Z.toFinset := by
  unfold freqSetL freqSet
  rw [subLL_map, List.toFinset_filter, List.toFinset_range]
  ext a
  simp [List.filter_map, Function.comp_def]

theorem freqOutL_map (m D : ℕ) (L : List (List ℕ)) (hL : ∀ Q ∈ L, Q.Pairwise (· < ·)) :
    (freqOutL m D L).map List.toFinset = freqOut m D (L.map List.toFinset) := by
  unfold freqOutL freqOut
  rw [List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro Q hQ
  rw [sort_toFinset_eq (hL Q hQ), List.toFinset_card_of_nodup (hL Q hQ).nodup, List.map_map]
  apply List.map_congr_left
  intro s _
  exact freqSetL_toFinset m D L s

end RingCSP.Cont.Pack
