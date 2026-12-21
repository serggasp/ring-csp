module

public import RingCSP.Cont.KRunInv

@[expose] public section

namespace RingCSP.Cont

open Finset

theorem subset_contOf (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (hdc : DownClosed u mem)
    (S : Finset ℕ) (hS : S ⊆ range u) (hm : mem S = true) : S ⊆ contOf u ℓ d mem S := by
  obtain ⟨hFS, hRS, -, -, -⟩ := fgRun_inv u ℓ d mem S
  intro x hx
  unfold contOf
  by_cases hF : x ∈ (fgRun u ℓ d mem S).F
  · exact mem_union_left _ hF
  · refine mem_union_right _ ?_
    simp only [active, mem_filter]
    refine ⟨hS hx, hF, fun hR => Finset.disjoint_left.mp hRS hR hx, ?_⟩
    exact hdc S _ hS (insert_subset hx hFS) hm

end RingCSP.Cont
