module

public import RingCSP.Cont.KMAlgL
public import RingCSP.Cont.KEnum

@[expose] public section

namespace RingCSP.Cont

open Finset

theorem sortL_length (T : Finset ℕ) : (sortL T).length = T.card := Finset.length_sort _

theorem sortL_toFinset (T : Finset ℕ) : (sortL T).toFinset = T := Finset.sort_toFinset _ _

theorem contsL_dfs (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (hdc : DownClosed u mem) (hℓ : 1 ≤ ℓ) :
    (contsL u ℓ d ((dfsList u ℓ mem).map sortL)).map List.toFinset = contsSpec u ℓ d mem := by
  have hL : ∀ T : Finset ℕ, T ∈ famLe u ℓ mem ↔ ∃ t ∈ (dfsList u ℓ mem).map sortL,
      t.toFinset = T := by
    intro T
    rw [← dfsList_toFinset u ℓ mem hdc, List.mem_toFinset]
    constructor
    · intro h
      exact ⟨sortL T, List.mem_map_of_mem h, sortL_toFinset T⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨T', hT', rfl⟩ := List.mem_map.1 ht
      rw [sortL_toFinset]
      exact hT'
  have hmap : ((dfsList u ℓ mem).map sortL).map List.toFinset = dfsList u ℓ mem := by
    rw [List.map_map]
    exact (List.map_congr_left (fun T _ => sortL_toFinset T)).trans (List.map_id _)
  have hnd : (((dfsList u ℓ mem).map sortL).map List.toFinset).Nodup := by
    rw [hmap]
    exact dfsList_nodup u ℓ mem
  have hk : ∀ T : Finset ℕ, T.card ≤ ℓ - 1 →
      (contOfL u ℓ d ((dfsList u ℓ mem).map sortL) (sortL T)).toFinset = contOf u ℓ d mem T := by
    intro T hT
    have h := contOfL_toFinset u ℓ d mem ((dfsList u ℓ mem).map sortL) hL hnd hℓ (sortL T)
      (by rw [sortL_toFinset]; exact hT)
    rw [h, sortL_toFinset]
  have gen : ∀ l : List (Finset ℕ),
      ((((l.map sortL).filter fun X => decide (X.length ≤ ℓ - 1)).map
          (contOfL u ℓ d ((dfsList u ℓ mem).map sortL))).map List.toFinset) =
        (l.filter fun T => decide (T.card ≤ ℓ - 1)).map (contOf u ℓ d mem) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases h : a.card ≤ ℓ - 1
      · simp [sortL_length, h, hk a h, ih]
      · simp [sortL_length, h, ih]
  unfold contsL contsSpec
  exact gen (dfsList u ℓ mem)

theorem contsSpec_toFinset (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (hdc : DownClosed u mem)
    (hℓ : 1 ≤ ℓ) : (contsSpec u ℓ d mem).toFinset = containers u ℓ d mem := by
  unfold containers contsSpec
  ext T
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_image,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨ha, hc⟩, rfl⟩
    refine ⟨a, ?_, rfl⟩
    rw [← List.mem_toFinset, dfsList_toFinset u ℓ mem hdc] at ha
    simp only [famLe, Finset.mem_filter, Finset.mem_powerset] at ha ⊢
    exact ⟨ha.1, hc, ha.2.2⟩
  · rintro ⟨a, ha, rfl⟩
    simp only [famLe, Finset.mem_filter, Finset.mem_powerset] at ha
    refine ⟨a, ⟨?_, ?_⟩, rfl⟩
    · rw [← List.mem_toFinset, dfsList_toFinset u ℓ mem hdc]
      simp only [famLe, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨ha.1, by omega, ha.2.2⟩
    · exact ha.2.1

theorem contsSpec_length_le (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (hdc : DownClosed u mem) :
    (contsSpec u ℓ d mem).length ≤ (famLe u ℓ mem).card := by
  unfold contsSpec
  rw [List.length_map]
  calc _ ≤ (dfsList u ℓ mem).length := List.length_filter_le _ _
    _ = (dfsList u ℓ mem).toFinset.card := (List.toFinset_card_of_nodup (dfsList_nodup u ℓ mem)).symm
    _ = (famLe u ℓ mem).card := by rw [dfsList_toFinset u ℓ mem hdc]

theorem contsL_lt (u ℓ d : ℕ) (L : List (List ℕ)) :
    ∀ K ∈ contsL u ℓ d L, ∀ x ∈ K, x < u := by
  have hstep : ∀ (S : List ℕ) (st : List ℕ × List ℕ), (∀ x ∈ st.1, x < u) →
      (∀ x ∈ st.2, x < u) →
      (∀ x ∈ (fgStepL u ℓ d L S st).1, x < u) ∧ (∀ x ∈ (fgStepL u ℓ d L S st).2, x < u) := by
    intro S st h1 h2
    unfold fgStepL
    by_cases hc : ℓ * d < (activeL u L st.1 st.2).length
    · rw [if_pos hc]
      cases hch : chooseL u L st.1 st.2 with
      | none => exact ⟨h1, h2⟩
      | some v =>
        have hv : v < u := by
          unfold chooseL at hch
          have := List.mem_of_find?_eq_some hch
          simpa using this
        by_cases hs : S.contains v = true
        · simp only [hch, hs, ite_true]
          refine ⟨?_, h2⟩
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hv
          · exact h1 x hx
        · simp only [hch, hs]
          refine ⟨h1, ?_⟩
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hv
          · exact h2 x hx
    · rw [if_neg hc]
      exact ⟨h1, h2⟩
  have hfold : ∀ (S : List ℕ) (n : ℕ),
      (∀ x ∈ ((List.range n).foldl (fun st _ => fgStepL u ℓ d L S st) ([], [])).1, x < u) ∧
      (∀ x ∈ ((List.range n).foldl (fun st _ => fgStepL u ℓ d L S st) ([], [])).2, x < u) := by
    intro S n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      exact hstep S _ ih.1 ih.2
  intro K hK x hx
  unfold contsL at hK
  obtain ⟨X, -, rfl⟩ := List.mem_map.1 hK
  unfold contOfL at hx
  rcases List.mem_append.1 hx with h | h
  · exact (hfold X u).1 x h
  · unfold activeL at h
    exact List.mem_range.1 (List.mem_filter.1 h).1

theorem contsL_length_le (u ℓ d : ℕ) (L : List (List ℕ)) : (contsL u ℓ d L).length ≤ L.length := by
  unfold contsL
  rw [List.length_map]
  exact List.length_filter_le _ _

end RingCSP.Cont
