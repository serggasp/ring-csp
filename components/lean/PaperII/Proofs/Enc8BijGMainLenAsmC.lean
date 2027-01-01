import PaperII.Proofs.Enc8BijGMainLenAsmA

/-! `enc:bijection` (Part G): **the length of a node word.** The depth-first search writing
`E_v(S, (r_y)_y)` writes, at every vertex `y` it visits, the word `r_y` and one bit per neighbour
listed in `r_y`, and it visits only `v` and vertices of `S`, each once. So
`|E_v(S, r)| ≤ Σ_{y ∈ S ∪ {v}} (|r_y| + |nbrsW y r_y|)`, and as a record lists at most three
neighbours, `|E_v(S, r)| ≤ Σ_{y ∈ S ∪ {v}} (|r_y| + 3)` (`nodeWordG_length_le`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The cost of visiting `y`: its record word and one bit per listed neighbour. -/
def dcost (r : PV x C b → List Bool) (y : PV x C b) : ℕ := (r y).length + (nbrsW y (r y)).length

/-- **The fold over the neighbours of a visited vertex.** -/
lemma dfs_fold (S : Finset (PV x C b)) (r : PV x C b → List Bool) (fuel : ℕ) (W : Finset (PV x C b))
    (IH : ∀ vis y, y ∉ vis → vis ⊆ (dfsG b S r fuel vis y).2 ∧
      (dfsG b S r fuel vis y).2 ⊆ vis ∪ insert y S ∧
      (dfsG b S r fuel vis y).1.length + ∑ a ∈ vis, dcost r a ≤ ∑ a ∈ (dfsG b S r fuel vis y).2, dcost r a)
    (L : List (PV x C b)) (acc : List Bool × Finset (PV x C b)) (base : ℕ)
    (h1 : acc.2 ⊆ W ∪ S) (h2 : acc.1.length + base + L.length ≤ ∑ a ∈ acc.2, dcost r a) :
    let res := L.foldl (fun acc y =>
      if y ∈ S ∧ y ∉ acc.2 then
        (acc.1 ++ true :: (dfsG b S r fuel acc.2 y).1, (dfsG b S r fuel acc.2 y).2)
      else (acc.1 ++ [false], acc.2)) acc
    acc.2 ⊆ res.2 ∧ res.2 ⊆ W ∪ S ∧ res.1.length + base ≤ ∑ a ∈ res.2, dcost r a := by
  induction L generalizing acc with
  | nil => exact ⟨subset_refl _, h1, by simpa using h2⟩
  | cons y L ih =>
    simp only [List.foldl_cons]
    by_cases hy : y ∈ S ∧ y ∉ acc.2
    · rw [if_pos hy]
      obtain ⟨i1, i2, i3⟩ := IH acc.2 y hy.2
      have hsub : (dfsG b S r fuel acc.2 y).2 ⊆ W ∪ S := by
        intro a ha
        rcases mem_union.1 (i2 ha) with h | h
        · exact h1 h
        · rcases mem_insert.1 h with rfl | h
          · exact mem_union_right _ hy.1
          · exact mem_union_right _ h
      obtain ⟨j1, j2, j3⟩ := ih (acc.1 ++ true :: (dfsG b S r fuel acc.2 y).1, (dfsG b S r fuel acc.2 y).2)
        hsub (by
          simp only [List.length_append, List.length_cons] at h2 ⊢
          omega)
      exact ⟨i1.trans j1, j2, j3⟩
    · rw [if_neg hy]
      obtain ⟨j1, j2, j3⟩ := ih (acc.1 ++ [false], acc.2) h1 (by
        simp only [List.length_append, List.length_cons, List.length_nil] at h2 ⊢
        omega)
      exact ⟨j1, j2, j3⟩

/-- **The depth-first search**: from an unvisited vertex `y` it adds only `y` and vertices of `S`
to the visited set and writes at most the cost of the vertices it adds. -/
lemma dfs_len (S : Finset (PV x C b)) (r : PV x C b → List Bool) :
    ∀ fuel vis y, y ∉ vis → vis ⊆ (dfsG b S r fuel vis y).2 ∧
      (dfsG b S r fuel vis y).2 ⊆ vis ∪ insert y S ∧
      (dfsG b S r fuel vis y).1.length + ∑ a ∈ vis, dcost r a ≤
        ∑ a ∈ (dfsG b S r fuel vis y).2, dcost r a := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis y _
    simp only [dfsG]
    exact ⟨subset_refl _, subset_union_left, by simp⟩
  | succ fuel ih =>
    intro vis y hy
    simp only [dfsG]
    have h0 := dfs_fold S r fuel (insert y vis) ih (nbrsW y (r y)) (r y, insert y vis)
      (∑ a ∈ vis, dcost r a) subset_union_left (by
        simp only
        rw [sum_insert hy]
        unfold dcost
        omega)
    obtain ⟨j1, j2, j3⟩ := h0
    refine ⟨(subset_insert y vis).trans j1, ?_, j3⟩
    intro a ha
    rcases mem_union.1 (j2 ha) with h | h
    · rcases mem_insert.1 h with rfl | h
      · exact mem_union_right _ (mem_insert_self _ _)
      · exact mem_union_left _ h
    · exact mem_union_right _ (mem_insert_of_mem h)

lemma nbrsW_length_le (z : PV x C b) (w : List Bool) : (nbrsW z w).length ≤ 3 := by
  unfold nbrsW
  split
  · refine (List.length_filterMap_le _ _).trans ?_
    unfold slotsOf
    split_ifs <;> simp
  · simp

/-- **The length of a node word**: `|E_v(S, r)| ≤ Σ_{y ∈ S ∪ {v}} (|r_y| + 3)`. -/
theorem nodeWordG_length_le (v : PV x C b) (S : Finset (PV x C b)) (r : PV x C b → List Bool) :
    (nodeWordG b v S r).length ≤ ∑ y ∈ insert v S, ((r y).length + 3) := by
  obtain ⟨-, h2, h3⟩ := dfs_len S r (nPV x C b + 1) ∅ v (Finset.notMem_empty v)
  unfold nodeWordG
  simp only [sum_empty, add_zero, empty_union] at h2 h3
  refine h3.trans ((sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ => Nat.zero_le _).trans ?_)
  exact sum_le_sum fun y _ => Nat.add_le_add_left (nbrsW_length_le y (r y)) _

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.nodeWordG_length_le
