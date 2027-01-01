import PaperII.Proofs.Enc7Graph

/-! Length of node words. -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

variable {x : RedInput}

lemma edgesAt_length (y : Fin (nV x)) : (edgesAt x y).length ≤ 3 := by
  have h : (edgesAt x y).length = (inc x y).card := by
    unfold edgesAt inc
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1
    ext e; simp
  rw [h]; exact inc_card x y

lemma nbrs_length (y : Fin (nV x)) : (nbrs x y).length ≤ 3 := by
  unfold nbrs; rw [List.length_map]; exact edgesAt_length y

lemma dfs_len (S : Finset (Fin (nV x))) (r : Fin (nV x) → List Bool) (R : ℕ)
    (hr : ∀ y, (r y).length ≤ R) :
    ∀ fuel (vis : Finset (Fin (nV x))) (z : Fin (nV x)), z ∉ vis →
      vis ⊆ (dfs x S r fuel vis z).2 ∧ (dfs x S r fuel vis z).2 ⊆ insert z (vis ∪ S) ∧
      (dfs x S r fuel vis z).1.length + (R + 4) * vis.card ≤
        (R + 4) * (dfs x S r fuel vis z).2.card := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis z _
    simp only [dfs, le_refl, List.length_nil, zero_add, true_and, and_true]
    exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
  | succ fuel ih =>
    intro vis z hz
    simp only [dfs]
    -- foldl invariant
    have key : ∀ (l : List (Fin (nV x))) (acc : List Bool × Finset (Fin (nV x))) (i : ℕ),
        i + l.length ≤ 3 → insert z vis ⊆ acc.2 → acc.2 ⊆ insert z (vis ∪ S) →
        acc.1.length + 3 + (R + 4) * vis.card ≤ (R + 4) * acc.2.card + i →
        let res := l.foldl (fun acc y =>
          if y ∈ S ∧ y ∉ acc.2 then
            (acc.1 ++ true :: (dfs x S r fuel acc.2 y).1, (dfs x S r fuel acc.2 y).2)
          else (acc.1 ++ [false], acc.2)) acc
        insert z vis ⊆ res.2 ∧ res.2 ⊆ insert z (vis ∪ S) ∧
          res.1.length + 3 + (R + 4) * vis.card ≤ (R + 4) * res.2.card + (i + l.length) := by
      intro l
      induction l with
      | nil => intro acc i _ h1 h2 h3; simpa using ⟨h1, h2, h3⟩
      | cons y l ihl =>
        intro acc i hl h1 h2 h3
        simp only [List.foldl_cons]
        split_ifs with hy
        · obtain ⟨hyS, hyv⟩ := hy
          obtain ⟨d1, d2, d3⟩ := ih acc.2 y hyv
          have := ihl (acc.1 ++ true :: (dfs x S r fuel acc.2 y).1, (dfs x S r fuel acc.2 y).2)
            (i + 1) (by simp at hl; omega) (h1.trans d1) (by
              intro w hw
              have := d2 hw
              simp only [Finset.mem_insert, Finset.mem_union] at this ⊢
              rcases this with rfl | h | h
              · exact Or.inr (Or.inr hyS)
              · have := h2 h; simpa using this
              · exact Or.inr (Or.inr h)) (by
              simp only [List.length_append, List.length_cons]
              omega)
          simp only [List.length_cons] at this ⊢
          convert this using 2
          omega
        · have := ihl (acc.1 ++ [false], acc.2) (i + 1) (by simp at hl; omega) h1 h2 (by
            simp only [List.length_append, List.length_singleton]; omega)
          simp only [List.length_cons] at this ⊢
          convert this using 2
          omega
    have := key (nbrs x z) (r z, insert z vis) 0 (by have := nbrs_length z; omega)
      le_rfl (Finset.insert_subset_insert _ Finset.subset_union_left) (by
        rw [Finset.card_insert_of_notMem hz]; have := hr z; simp only; nlinarith)
    obtain ⟨a1, a2, a3⟩ := this
    refine ⟨(Finset.subset_insert _ _).trans a1, a2, ?_⟩
    have := nbrs_length z
    omega

lemma nodeWord_len (v : Fin (nV x)) (S : Finset (Fin (nV x))) (r : Fin (nV x) → List Bool)
    (R : ℕ) (hr : ∀ y, (r y).length ≤ R) :
    (nodeWord x v S r).length ≤ (R + 4) * (S.card + 1) := by
  obtain ⟨_, h2, h3⟩ := dfs_len S r R hr (nV x + 1) ∅ v (Finset.notMem_empty _)
  unfold nodeWord
  simp only [Finset.card_empty, mul_zero, add_zero] at h3
  refine h3.trans (Nat.mul_le_mul_left _ ?_)
  refine (Finset.card_le_card h2).trans ?_
  rw [Finset.empty_union]
  exact (Finset.card_insert_le _ _)

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.nodeWord_len
