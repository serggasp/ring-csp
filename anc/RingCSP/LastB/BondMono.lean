module

public import RingCSP.SpecLastB

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

theorem bnd_mono {r χ χ' : ℕ} (h : χ ≤ χ') (j : ℕ) : bnd r χ j ≤ bnd r χ' j := by
  unfold bnd; split <;> omega

theorem hasBondDim_mono {R : Type} [CommRing R] {r χ χ' : ℕ} (h : χ ≤ χ')
    {f : (Fin r → Fin 2) → R} (hf : HasBondDim R r χ f) : HasBondDim R r χ' f := by
  obtain ⟨H, hH⟩ := hf
  let H' : MPSFac R r χ' (fun _ => 2) := fun i a b c =>
    if ha : (a : ℕ) < bnd r χ i then
      if hc : (c : ℕ) < bnd r χ (i + 1) then H i ⟨a, ha⟩ b ⟨c, hc⟩ else 0
    else 0
  refine ⟨H', fun y => ?_⟩
  rw [hH y]
  unfold mpsEval
  let ι : ((j : Fin (r + 1)) → Fin (bnd r χ j)) → ((j : Fin (r + 1)) → Fin (bnd r χ' j)) :=
    fun ℓ j => ⟨ℓ j, lt_of_lt_of_le (ℓ j).isLt (bnd_mono h j)⟩
  refine Fintype.sum_of_injective ι ?_ _ _ ?_ ?_
  · intro ℓ₁ ℓ₂ he
    funext j
    have := congrArg (fun ℓ => ((ℓ j : Fin _) : ℕ)) he
    exact Fin.ext this
  · intro ℓ' hℓ'
    by_contra hne
    apply hℓ'
    have hall : ∀ j : Fin (r + 1), ((ℓ' j : Fin _) : ℕ) < bnd r χ j := by
      intro j
      by_cases hj : (j : ℕ) < r
      · by_contra hlt
        apply hne
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨j, hj⟩) ?_
        simp only [H']
        exact dite_eq_right (fun hc => absurd hc hlt)
      · have hjr : (j : ℕ) = r := by omega
        have h1 : bnd r χ' j = 1 := by unfold bnd; simp [hjr]
        have h2 : bnd r χ j = 1 := by unfold bnd; simp [hjr]
        have := (ℓ' j).isLt
        omega
    exact ⟨fun j => ⟨ℓ' j, hall j⟩, rfl⟩
  · intro ℓ
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [H', ι]
    simp only [(ℓ _).isLt, dite_true]

theorem hasBondDimMono : HasBondDimMono := fun _ _ _ _ _ h _ hf => hasBondDim_mono h hf

end RingCSP.LastB
