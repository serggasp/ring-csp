module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {V : Type} [Fintype V] [DecidableEq V]

theorem HGPad_unif (k : ℕ) (hk : 2 ≤ k) (H : Hyp V) (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) :
    ∀ E ∈ hPlus k H, E.card = k := by
  intro E hE
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
  obtain ⟨hne, hle⟩ := hH F hF
  have hpos : 0 < F.card := Finset.card_pos.mpr hne
  have hc : (univ.filter fun i : Fin (k - 1) => i.val < k - F.card).card = k - F.card := by
    rw [Fin.card_filter_val_lt]
    omega
  unfold padE
  rw [Finset.card_disjSum, hc]
  omega

theorem HGPad_toLeft (k : ℕ) (E : Finset V) : (padE k E).toLeft = E := by
  unfold padE
  exact Finset.toLeft_disjSum

theorem HGPad_indep (k : ℕ) (H : Hyp V) (I : Finset V) :
    IsIndep H I ↔ IsIndep (hPlus k H) (withD k I) := by
  have key : ∀ F : Finset V, padE k F ⊆ withD k I ↔ F ⊆ I := by
    intro F
    unfold padE withD
    rw [Finset.disjSum_subset, Finset.toLeft_disjSum, Finset.toRight_disjSum]
    simp
  unfold IsIndep hPlus
  constructor
  · intro h E' hE' hsub
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE'
    exact h F hF ((key F).mp hsub)
  · intro h F hF hsub
    exact h (padE k F) (Finset.mem_image_of_mem _ hF) ((key F).mpr hsub)

theorem HGPad_withD (k : ℕ) (J : Finset (VP V k))
    (hJ : (univ : Finset (Fin (k - 1))).map Function.Embedding.inr ⊆ J) :
    J = withD k J.toLeft := by
  unfold withD
  ext x
  rcases x with a | i
  · simp
  · have hi : (Sum.inr i : VP V k) ∈ J := hJ (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simp [hi]

theorem HGPad_card (k : ℕ) : Fintype.card (VP V k) = Fintype.card V + (k - 1) := by
  show Fintype.card (V ⊕ Fin (k - 1)) = _
  rw [Fintype.card_sum, Fintype.card_fin]

end RingCSP.Sparse
