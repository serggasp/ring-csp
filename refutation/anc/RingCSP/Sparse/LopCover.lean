module

public import RingCSP.Sparse.LopPattern
public import RingCSP.Sparse.LopHash

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {μ : ℕ}
  (b : Module.Basis (Fin μ) (ZMod 2) F)

theorem LopCover_lopsided (N a c : ℕ) (hN : 1 ≤ N) (ha : 1 ≤ a) (hac : a ≤ c)
    (hF : 4 ^ a * N ≤ Fintype.card F) : IsLopsided N a c (lopFam b N a c).toList := by
  classical
  intro X Y hX hY hXY hXa hYc
  obtain ⟨h, hh, hcard⟩ := LopHash_exists N a c hN ha hac X Y hX hY hXY hXa hYc
  obtain ⟨C, hCdef⟩ : ∃ C : Finset ℕ, C = X.image (hashApply N c h) := ⟨_, rfl⟩
  obtain ⟨Y', hY'def⟩ : ∃ Y' : Finset ℕ, Y' = Y.filter fun y => hashApply N c h y ∈ C :=
    ⟨_, rfl⟩
  have hcpos : 0 < c := by omega
  have hCsub : C ⊆ Icc 1 c := by
    intro z hz
    rw [hCdef, Finset.mem_image] at hz
    obtain ⟨x, _, rfl⟩ := hz
    rw [Finset.mem_Icc]
    have hlt := Nat.mod_lt ((h.1 * x + h.2) % leastPrimeAbove N) hcpos
    unfold hashApply
    omega
  have hCa : C.card ≤ a := by
    rw [hCdef]
    exact le_trans Finset.card_image_le hXa
  have hY'a : Y'.card ≤ a := by
    rw [hY'def, hCdef]
    exact hcard
  have hY'sub : Y' ⊆ Y := by
    rw [hY'def]
    exact Finset.filter_subset _ _
  obtain ⟨ξ, η, hξη⟩ := LopPattern_exists b N a hF (X ∪ Y') X
    (Finset.union_subset hX (hY'sub.trans hY))
    (by
      have hu := Finset.card_union_le X Y'
      omega)
    Finset.subset_union_left
  refine ⟨((Icc 1 N).filter fun v => hashApply N c h v ∈ C) ∩ lopG b N ξ η, ?_, ?_, ?_⟩
  · apply Finset.mem_toList.mpr
    refine Finset.mem_image.mpr ⟨((h, C), (ξ, η)), ?_, rfl⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩
    · exact List.mem_toFinset.mpr hh
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCsub, hCa⟩
  · intro x hx
    have hxlop : x ∈ lopG b N ξ η := by
      have hxT : x ∈ lopG b N ξ η ∩ (X ∪ Y') := by
        rw [hξη]
        exact hx
      exact (Finset.mem_inter.mp hxT).1
    have hxC : hashApply N c h x ∈ C := by
      rw [hCdef]
      exact Finset.mem_image_of_mem _ hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hX hx, hxC⟩, hxlop⟩
  · rw [Finset.disjoint_left]
    intro y hy hyY
    have hyg := Finset.mem_inter.mp hy
    have hyC : hashApply N c h y ∈ C := (Finset.mem_filter.mp hyg.1).2
    have hyY' : y ∈ Y' := by
      rw [hY'def]
      exact Finset.mem_filter.mpr ⟨hyY, hyC⟩
    have hyT : y ∈ lopG b N ξ η ∩ (X ∪ Y') :=
      Finset.mem_inter.mpr ⟨hyg.2, Finset.mem_union_right _ hyY'⟩
    rw [hξη] at hyT
    exact Finset.disjoint_left.mp hXY hyT hyY

end RingCSP.Sparse
