module

public import RingCSP.Sparse2.PPDefs

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem PPMerge_ins (a : ℕ) : ∀ (F : List ℕ), F.Pairwise (· < ·) → a ∉ F →
    (F.orderedInsert (· ≤ ·) a).Pairwise (· < ·) ∧ ∀ x, x ∈ F.orderedInsert (· ≤ ·) a ↔ x = a ∨ x ∈ F
  | [], _, _ => by simp
  | b :: t, hF, ha => by
    have hb : ∀ y ∈ t, b < y := (List.pairwise_cons.mp hF).1
    have ht : t.Pairwise (· < ·) := (List.pairwise_cons.mp hF).2
    have hab : a ≠ b := fun h => ha (by simp [h])
    have hat : a ∉ t := fun h => ha (by simp [h])
    by_cases h : a ≤ b
    · have hlt : a < b := lt_of_le_of_ne h hab
      rw [List.orderedInsert_cons_of_le (· ≤ ·) t h]
      refine ⟨List.pairwise_cons.mpr ⟨?_, hF⟩, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hlt
        · exact lt_trans hlt (hb y hy)
      · intro x
        simp only [List.mem_cons]
    · have hba : b < a := not_le.mp h
      rw [List.orderedInsert_of_not_le (· ≤ ·) t h]
      obtain ⟨ih1, ih2⟩ := PPMerge_ins a t ht hat
      refine ⟨List.pairwise_cons.mpr ⟨?_, ih1⟩, ?_⟩
      · intro y hy
        rcases (ih2 y).mp hy with rfl | hy'
        · exact hba
        · exact hb y hy'
      · intro x
        simp only [List.mem_cons, ih2]
        tauto

theorem PPMerge_key (F₂ : List ℕ) : ∀ F₁ : List ℕ, F₁.Pairwise (· < ·) → F₂.Pairwise (· < ·) →
    Disjoint F₁.toFinset F₂.toFinset →
    (F₂.foldl (fun l x => l.orderedInsert (· ≤ ·) x) F₁).Pairwise (· < ·) ∧
      (F₂.foldl (fun l x => l.orderedInsert (· ≤ ·) x) F₁).toFinset = F₁.toFinset ∪ F₂.toFinset := by
  induction F₂ with
  | nil =>
    intro F₁ h₁ _ _
    simp [h₁]
  | cons a F₂ ih =>
    intro F₁ h₁ h₂ hd
    have ha : a ∉ F₁ := fun h =>
      Finset.disjoint_left.mp hd (List.mem_toFinset.mpr h) (by simp)
    have hF2 := List.pairwise_cons.mp h₂
    have hins := PPMerge_ins a F₁ h₁ ha
    have hd' : Disjoint (F₁.orderedInsert (· ≤ ·) a).toFinset F₂.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      rw [List.mem_toFinset, hins.2] at hx
      rw [List.mem_toFinset] at hx2
      rcases hx with rfl | hx
      · exact lt_irrefl _ (hF2.1 _ hx2)
      · exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hx)
          (List.mem_toFinset.mpr (List.mem_cons_of_mem a hx2))
    obtain ⟨ih1, ih2⟩ := ih _ hins.1 hF2.2 hd'
    simp only [List.foldl_cons]
    refine ⟨ih1, ?_⟩
    rw [ih2]
    ext x
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, hins.2]
    tauto

theorem PPMerge_spec (F₁ F₂ : List ℕ) (h₁ : F₁.Pairwise (· < ·)) (h₂ : F₂.Pairwise (· < ·))
    (hd : Disjoint F₁.toFinset F₂.toFinset) :
    (mergeL F₁ F₂).Pairwise (· < ·) ∧ (mergeL F₁ F₂).toFinset = F₁.toFinset ∪ F₂.toFinset :=
  PPMerge_key F₂ F₁ h₁ h₂ hd

end RingCSP.Sparse2
