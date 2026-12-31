import PaperII.Proofs.Enc7NodeWord

/-! A node word does not determine its set: adding a vertex far from `S` (not adjacent in `Γ` to
any vertex of `S`) with any record leaves `nodeWord` unchanged. So the existential that defined
`PF.decNode` before 2026-12-29 (without the condition that `S` is connected through `w`) had
several witnesses whenever such a vertex exists. This is why `PF.decNode` now requires every vertex
of `S` to be reachable from `w` in `Γ[S]`: the added far vertex violates it. -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

variable {x : RedInput}

lemma other_adj (e : Fin (M1 x)) (y : Fin (nV x)) (he : e ∈ edgesAt x y) :
    (Γ x).Adj y (other x e y) := by
  unfold edgesAt at he
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at he
  have hadj := Γ_adj_ends x e
  unfold other
  rcases he with h | h
  · rw [if_pos h]; rw [← h]; exact hadj
  · by_cases h1 : (ends x e).1 = y
    · rw [if_pos h1]; rw [← h1]; exact hadj
    · rw [if_neg h1]; rw [← h]; exact hadj.symm

lemma mem_nbrs_adj {y y' : Fin (nV x)} (h : y' ∈ nbrs x y) : (Γ x).Adj y y' := by
  unfold nbrs at h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  exact other_adj e y he

lemma dfs_far (S : Finset (Fin (nV x))) (r : Fin (nV x) → List Bool) (z : Fin (nV x))
    (rz : List Bool) (hz : z ∉ S) (hfar : ∀ y ∈ S, ¬ (Γ x).Adj y z) :
    ∀ fuel (vis : Finset (Fin (nV x))) (y : Fin (nV x)), y ∈ S →
      dfs x (insert z S) (Function.update r z rz) fuel vis y = dfs x S r fuel vis y := by
  intro fuel
  induction fuel with
  | zero => intro vis y _; rfl
  | succ fuel ih =>
    intro vis y hy
    have hyz : y ≠ z := fun h => hz (h ▸ hy)
    simp only [dfs]
    rw [Function.update_of_ne hyz]
    apply List.foldl_ext
    intro acc y' hy'
    have hne : y' ≠ z := by
      rintro rfl; exact hfar y hy (mem_nbrs_adj hy')
    have hmem : (y' ∈ insert z S) ↔ y' ∈ S := by
      simp [Finset.mem_insert, hne]
    by_cases hS : y' ∈ S
    · rw [ih acc.2 y' hS]
      simp only [hmem]
    · simp only [hmem, hS, false_and, if_false]

/-- Adding a far vertex to the set of a node word does not change the word. -/
theorem nodeWord_far (w : Fin (nV x)) (S : Finset (Fin (nV x))) (r : Fin (nV x) → List Bool)
    (hw : w ∈ S) (z : Fin (nV x)) (rz : List Bool) (hz : z ∉ S)
    (hfar : ∀ y ∈ S, ¬ (Γ x).Adj y z) :
    nodeWord x w (insert z S) (Function.update r z rz) = nodeWord x w S r := by
  unfold nodeWord
  rw [dfs_far S r z rz hz hfar _ _ w hw]

/-- Two different witnesses of the existential of `decNode` as it was before 2026-12-29: if `(S, r)` is one and `z` is a far
vertex with a record word `rz`, then `(insert z S, update r z rz)` is another. -/
theorem decNode_spec_far {C : ℕ} (w : Fin (nV x)) (p : List Bool) (S : Finset (Fin (nV x)))
    (r : Fin (nV x) → List Bool)
    (hS : w ∈ S ∧ (∀ y ∈ S, (decRec (C := C) y (r y)).isSome) ∧ (∀ y ∉ S, r y = []) ∧
      nodeWord x w S r = p)
    (z : Fin (nV x)) (rz : List Bool) (hz : z ∉ S) (hfar : ∀ y ∈ S, ¬ (Γ x).Adj y z)
    (hrz : (decRec (C := C) z rz).isSome) :
    insert z S ≠ S ∧
    (w ∈ insert z S ∧ (∀ y ∈ insert z S, (decRec (C := C) y (Function.update r z rz y)).isSome) ∧
      (∀ y ∉ insert z S, Function.update r z rz y = []) ∧
      nodeWord x w (insert z S) (Function.update r z rz) = p) := by
  obtain ⟨hw, hrec, hnil, hword⟩ := hS
  refine ⟨fun h => hz (h ▸ Finset.mem_insert_self z S), Finset.mem_insert_of_mem hw, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [Function.update_self]; exact hrz
    · have : y ≠ z := fun h => hz (h ▸ hy)
      rw [Function.update_of_ne this]; exact hrec y hy
  · intro y hy
    have : y ≠ z := fun h => hy (h ▸ Finset.mem_insert_self z S)
    rw [Function.update_of_ne this]
    exact hnil y fun h => hy (Finset.mem_insert_of_mem h)
  · rw [nodeWord_far w S r hw z rz hz hfar, hword]

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.decNode_spec_far
