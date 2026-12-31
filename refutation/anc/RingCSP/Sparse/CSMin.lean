module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {V : Type} [Fintype V] [DecidableEq V]

theorem CSMin_eq (H F : Hyp V) (hH : IsAntichain (· ⊆ ·) (H : Set (Finset V)))
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset V))) (hFH : ∀ E ∈ F, ∃ G ∈ H, E ⊂ G) :
    minH (H ∪ F) = (H.filter fun G => ¬ InUp F G) ∪ F ∧
      IsAntichain (· ⊆ ·) ((minH (H ∪ F) : Hyp V) : Set (Finset V)) ∧
      ∀ E ∈ F, ¬ InUp H E := by
  -- an edge of `F` lies strictly inside an edge of `H`, so no edge of `H` lies inside it
  have hnot : ∀ E ∈ F, ¬ InUp H E := by
    intro E hE hup
    obtain ⟨G', hG', hsub⟩ := hup
    obtain ⟨G, hG, hEG⟩ := hFH E hE
    have hss : G' ⊂ G := hsub.trans_ssubset hEG
    exact hH (Finset.mem_coe.2 hG') (Finset.mem_coe.2 hG) hss.ne hss.subset
  -- minimality of `minH`
  have hmin : ∀ X ∈ minH (H ∪ F), ∀ E ∈ H ∪ F, E ⊆ X → E = X :=
    fun X hX E hE hsub => (Finset.mem_filter.1 hX).2 E hE hsub
  have hanti : IsAntichain (· ⊆ ·) ((minH (H ∪ F) : Hyp V) : Set (Finset V)) := by
    intro X hX Y hY hne hsub
    have hXU : X ∈ H ∪ F := Finset.mem_of_mem_filter X (Finset.mem_coe.1 hX)
    exact hne (hmin Y (Finset.mem_coe.1 hY) X hXU hsub)
  have heq : minH (H ∪ F) = (H.filter fun G => ¬ InUp F G) ∪ F := by
    ext X
    constructor
    · intro hX
      have hXU : X ∈ H ∪ F := Finset.mem_of_mem_filter X hX
      have hX' : ∀ E ∈ H ∪ F, E ⊆ X → E = X := hmin X hX
      rcases Finset.mem_union.1 hXU with hXH | hXF
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hXH, ?_⟩)
        rintro ⟨E, hE, hEX⟩
        have hEX' : E = X := hX' E (Finset.mem_union_right _ hE) hEX
        obtain ⟨G, hG, hEG⟩ := hFH E hE
        rw [hEX'] at hEG
        exact hH (Finset.mem_coe.2 hXH) (Finset.mem_coe.2 hG) hEG.ne hEG.subset
      · exact Finset.mem_union_right _ hXF
    · intro hX
      rcases Finset.mem_union.1 hX with hXH' | hXF
      · obtain ⟨hXH, hnotX⟩ := Finset.mem_filter.1 hXH'
        refine Finset.mem_filter.2 ⟨Finset.mem_union_left _ hXH, ?_⟩
        intro E hE hEX
        rcases Finset.mem_union.1 hE with hEH | hEF
        · by_contra hne
          exact hH (Finset.mem_coe.2 hEH) (Finset.mem_coe.2 hXH) hne hEX
        · exact absurd ⟨E, hEF, hEX⟩ hnotX
      · refine Finset.mem_filter.2 ⟨Finset.mem_union_right _ hXF, ?_⟩
        intro E hE hEX
        rcases Finset.mem_union.1 hE with hEH | hEF
        · obtain ⟨G, hG, hXG⟩ := hFH X hXF
          have hEG : E ⊂ G := hEX.trans_ssubset hXG
          exfalso
          exact hH (Finset.mem_coe.2 hEH) (Finset.mem_coe.2 hG) hEG.ne hEG.subset
        · by_contra hne
          exact hF (Finset.mem_coe.2 hEF) (Finset.mem_coe.2 hXF) hne hEX
  refine ⟨heq, hanti, hnot⟩

end RingCSP.Sparse
