module

public import RingCSP.SpaceLogW3.W3Defs
public import RingCSP.SpaceLogW3.CorWideLin

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSPSpecWRate RingCSPSpecSpaceLogW
  RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW3

/-- The clauses of a set cover instance: for each element `e`, the positive clause of the sets
containing it (one Boolean variable per set). -/
def SSetCover_form {m n : ℕ} (Sets : Fin m → Finset (Fin n)) : Clauses m :=
  (List.finRange n).map fun e =>
    ((List.finRange m).filter fun j => e ∈ Sets j).map fun j => (j, true)

theorem SSetCover_form_length {m n : ℕ} (Sets : Fin m → Finset (Fin n)) :
    (SSetCover_form Sets).length = n := by
  simp [SSetCover_form]

theorem SSetCover_form_sat {m n : ℕ} (Sets : Fin m → Finset (Fin n)) (φ : Fin m → Bool) :
    (∀ cl ∈ SSetCover_form Sets, ∃ l ∈ cl, φ l.1 = l.2) ↔
      ∀ e : Fin n, ∃ j, e ∈ Sets j ∧ φ j = true := by
  unfold SSetCover_form
  constructor
  · intro H e
    obtain ⟨l, hl, hφ⟩ := H _ (List.mem_map.2 ⟨e, List.mem_finRange e, rfl⟩)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    obtain ⟨-, hmem⟩ := List.mem_filter.1 hj
    exact ⟨j, by simpa using hmem, hφ⟩
  · intro H cl hcl
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hcl
    obtain ⟨j, hej, hφ⟩ := H e
    exact ⟨(j, true), List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange j, by simpa using hej⟩, rfl⟩, hφ⟩

theorem SSetCover_wSum {m W : ℕ} (w : Fin m → Fin (W + 1)) (φ : Fin m → Bool) :
    wSum w (Finset.univ.filter fun j => φ j = true) = ∑ j, if φ j = true then (w j : ℕ) else 0 := by
  unfold wSum
  rw [Finset.sum_filter]

/-- The satisfying assignments of the clauses of `Sets` are the covers (as sets of indices). -/
theorem SSetCover_count {m n W : ℕ} (Sets : Fin m → Finset (Fin n)) (w : Fin m → Fin (W + 1))
    (a : ℕ) : moCount (SSetCover_form Sets) w a = scCount Sets w a := by
  classical
  unfold moCount scCount
  refine Finset.card_nbij' (fun φ => Finset.univ.filter fun j => φ j = true)
    (fun X j => decide (j ∈ X)) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    refine ⟨?_, ?_⟩
    · intro e
      obtain ⟨j, hej, hφj⟩ := (SSetCover_form_sat Sets φ).1 hφ.1 e
      exact ⟨j, by simpa using hφj, hej⟩
    · rw [SSetCover_wSum]
      exact hφ.2
  · intro X hX
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    refine ⟨(SSetCover_form_sat Sets (fun j => decide (j ∈ X))).2 ?_, ?_⟩
    · intro e
      obtain ⟨j, hj, hej⟩ := hX.1 e
      exact ⟨j, hej, by simpa using hj⟩
    · have key := SSetCover_wSum w (fun j => decide (j ∈ X))
      have hf : Finset.univ.filter (fun j => decide (j ∈ X) = true) = X := by
        ext j; simp
      rw [hf] at key
      rw [← key]
      exact hX.2
  · intro φ _
    funext i
    cases h : φ i <;> simp [h]
  · intro X _
    ext i
    simp

/-- Row (S) Set Cover with at most `A m` elements. -/
theorem tabSSetCoverLogW : TabSSetCoverLogW := by
  unfold TabSSetCoverLogW
  intro A hA δ hδ
  obtain ⟨c, hc, A', hA'⟩ := corWideLinLogW 2 le_rfl A hA δ hδ
  refine ⟨c, hc, fun m _n W Sets a => A' m W (SSetCover_form Sets) a, ?_⟩
  intro m n W Sets hW hn
  have hF : longCount 2 (SSetCover_form Sets) ≤ A * m := by
    unfold longCount
    exact le_trans (List.length_filter_le _ _) (by rw [SSetCover_form_length]; exact hn)
  obtain ⟨hcorr, hsum, hspace⟩ := hA' m W (SSetCover_form Sets) hW hF
  refine ⟨?_, hsum, ?_⟩
  · intro w f hf a ha
    obtain ⟨u, hu1, hu2⟩ := hcorr w f hf a ha
    exact ⟨u, hu1, by rw [hu2]; exact SSetCover_count Sets w a⟩
  · intro a ha
    exact hspace a ha

end RingCSP.SpaceLogW3
