import PaperII.Spec.Batch7

/-! Size lemmas for Part F (batch 7): sizes of the copy graph in terms of `N`. -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

variable (x : RedInput)

lemma nc_le : nc x ≤ x.I0.r + 2 * x.I0.n0 := by
  unfold nc cons1 NF.I1
  simp only [List.length_append, List.length_map, NF.twinList, List.length_finRange,
    OrderInst.r]
  have : (NF.eqList x).length ≤ x.I0.n0 := by
    unfold NF.eqList
    exact (List.length_filterMap_le _ _).trans (by simp)
  omega

lemma scope_le {B C : ℕ} (h : x.Hyp B C) : ∀ c ∈ cons1 x, c.scope.card ≤ max B 2 := by
  intro c hc
  unfold cons1 NF.I1 at hc
  simp only [List.mem_append, List.mem_map] at hc
  rcases hc with (⟨c0, hc0, rfl⟩ | hc) | hc
  · simp only [NF.liftC, Finset.card_map]
    exact (h.1.2 c0 hc0).trans (le_max_left _ _)
  · unfold NF.eqList at hc
    simp only [List.mem_filterMap, Option.map_eq_some_iff] at hc
    obtain ⟨_, _, _, _, rfl⟩ := hc
    exact (Finset.card_le_two).trans (le_max_right _ _)
  · unfold NF.twinList at hc
    simp only [List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    exact (Finset.card_le_two).trans (le_max_right _ _)

lemma k_le : k x ≤ x.I0.n0 := by
  unfold k
  exact (Finset.card_le_univ _).trans (by simp)

lemma m1_le : m1 x ≤ x.I0.m0 := by
  unfold m1 arcs NF.cmp1 OrderInst.m0
  simp only [List.length_map]
  exact List.length_filter_le _ _

lemma r'_le {B C : ℕ} (h : x.Hyp B C) : r' x ≤ nc x * (max B 2) ^ 2 + k x := by
  unfold r' tests
  simp only [List.length_append, List.length_ofFn, List.length_flatMap, List.length_map,
    Finset.length_toList]
  gcongr
  have : ∀ c ∈ List.finRange (nc x), (((cons1 x).get c).scope ×ˢ ((cons1 x).get c).scope |>.filter
      fun p => p.1 ≠ p.2 ∧ ι x p.1 < ι x p.2).card ≤ (max B 2) ^ 2 := by
    intro c _
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, sq]
    have := scope_le x h ((cons1 x).get c) (List.get_mem _ _)
    exact Nat.mul_le_mul this this
  have := List.sum_le_length_nsmul ((List.finRange (nc x)).map fun c =>
    (((cons1 x).get c).scope ×ˢ ((cons1 x).get c).scope |>.filter
      fun p => p.1 ≠ p.2 ∧ ι x p.1 < ι x p.2).card) ((max B 2) ^ 2) (by
        simpa using this)
  simpa [List.map_map] using this

/-- `|V(Γ)|`, the items and the edges are `O(N)`: explicit linear bounds. -/
lemma nI_le {B C : ℕ} (h : x.Hyp B C) :
    nI x ≤ (max B 2) ^ 2 * (x.Nfix + 1) * 4 := by
  rw [nI_eq]
  have h1 := m1_le x; have h2 := r'_le x h; have h3 := nc_le x; have h4 := k_le x
  have hb : 1 ≤ (max B 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  unfold RedInput.Nfix
  have : nc x * (max B 2) ^ 2 ≤ (x.I0.r + 2 * x.I0.n0) * (max B 2) ^ 2 :=
    Nat.mul_le_mul_right _ h3
  nlinarith

lemma n_eq : n x = 2 * x.I0.n0 + 1 := rfl

lemma nV_le {B C : ℕ} (h : x.Hyp B C) :
    nV x ≤ (max B 2) ^ 2 * (x.Nfix + 1) * 10 := by
  have := nI_le x h
  have hb : 1 ≤ (max B 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have : n x ≤ 2 * (x.Nfix + 1) := by rw [n_eq]; unfold RedInput.Nfix; omega
  unfold nV
  nlinarith

lemma M1_le {B C : ℕ} (h : x.Hyp B C) :
    M1 x ≤ (max B 2) ^ 2 * (x.Nfix + 1) * 14 := by
  have := nI_le x h
  have hb : 1 ≤ (max B 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have : n x ≤ 2 * (x.Nfix + 1) := by rw [n_eq]; unfold RedInput.Nfix; omega
  unfold M1
  have : n x - 1 ≤ n x := Nat.sub_le _ _
  nlinarith

lemma card_cell {B C : ℕ} (h : x.Hyp B C) :
    Fintype.card (Cell x) ≤ (max B 2) ^ 2 * (x.Nfix + 1) * 13 := by
  have := nV_le x h; have h3 := nc_le x; have h4 := k_le x
  have hb : 1 ≤ (max B 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  simp only [Cell, Fintype.card_sum, Fintype.card_fin]
  unfold RedInput.Nfix at *
  nlinarith

end PaperII.Batch7.Proofs
