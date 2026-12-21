module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {V : Type} [Fintype V] [DecidableEq V]

theorem CSRule_isCS (r : ℕ) (p : ℚ) : IsCSRule r p (csRule (V := V) r p) := by
  classical
  intro S H
  refine ⟨?_, ?_⟩
  · constructor
    · intro hR
      by_cases h1 : pw p (big H) ≤ p * (cSet H).card
      · exact Or.inl h1
      · right
        intro hex
        simp [csRule, h1, hex] at hR
    · intro h
      rcases h with h | h
      · simp only [csRule]
        rw [if_pos h]
      · simp only [csRule]
        rw [dif_neg h]
        split_ifs <;> rfl
  · intro Q F hR
    by_cases h1 : pw p (big H) ≤ p * (cSet H).card
    · simp [csRule, h1] at hR
    · by_cases hex : ∃ s L, CSGood r p H s L
      · have hR' := hR
        simp only [csRule, if_neg h1, dif_pos hex] at hR'
        obtain ⟨hQ, hF⟩ := Prod.mk.inj (Option.some.inj hR')
        subst hQ
        subst hF
        obtain ⟨L0, hL0⟩ := Nat.find_spec hex
        have hA : (univ.filter fun L => CSGood r p H (Nat.find hex) L).Nonempty :=
          ⟨L0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL0⟩⟩
        have hmem := Classical.choose_spec
          (Finset.exists_max_image (univ.filter fun L => CSGood r p H (Nat.find hex) L)
            Finset.card hA)
        generalize Classical.choose (Finset.exists_max_image
          (univ.filter fun L => CSGood r p H (Nat.find hex) L) Finset.card hA) = L at hmem ⊢
        have hG : CSGood r p H (Nat.find hex) L := (Finset.mem_filter.mp hmem.1).2
        have hmax : ∀ L', CSGood r p H (Nat.find hex) L' → L'.card ≤ L.card := fun L' hL' =>
          hmem.2 L' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL'⟩)
        refine ⟨Nat.find hex, hG, rfl, fun s' L' hL' => Nat.find_min' hex ⟨L', hL'⟩,
          fun L' hL' hsub => ?_⟩
        exact (Finset.eq_of_subset_of_card_le hsub (hmax L' hL')).symm
      · simp [csRule, h1, hex] at hR

theorem CSRule_valid (r : ℕ) (p : ℚ) (R : QueryRule V) (hR : IsCSRule r p R) : R.Valid := by
  intro S H Q F h
  obtain ⟨s, hgood, rfl, -, -⟩ := (hR S H).2 Q F h
  refine ⟨hgood.2.2.1, ?_⟩
  intro x hx
  unfold sLink at hx
  simp only [Finset.mem_image, Finset.mem_filter] at hx
  obtain ⟨E, ⟨hE, -, hQE⟩, rfl⟩ := hx
  unfold link
  simp only [Finset.mem_image, Finset.mem_filter]
  refine ⟨E, ⟨hE, hQE, ?_⟩, rfl⟩
  intro heq
  rw [heq] at hE
  exact hgood.2.2.2.1 hE

end RingCSP.Sparse
