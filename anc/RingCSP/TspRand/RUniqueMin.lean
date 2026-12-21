module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RArcIdx
public import RingCSP.TspRand.RGW

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

/-- **C05.** -/
theorem gW_unique_min (G : Digraph) (hwf : G.WellFormed) (hn : 2 ≤ G.n)
    (ρ : Fin G.arcs.length → Fin (2 * G.arcs.length))
    (hiso : RingCSP.Par.IsoUnique (hamFamMin G) ρ) :
    ∃ s₀ : Fin G.n → Fin G.n, G.IsHam s₀ ∧ (∀ s, G.IsHam s → G.hamWt s₀ ≤ G.hamWt s) ∧
      ∀ s, G.IsHam s → s ≠ s₀ → (gW G (rhoList ρ)).hamWt s₀ < (gW G (rhoList ρ)).hamWt s := by
  classical
  obtain ⟨X, hX, hmin⟩ := hiso
  unfold hamFamMin at hX
  obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.1 hX
  obtain ⟨-, hs₀⟩ := Finset.mem_filter.1 hs₀
  obtain ⟨hs₀ham, hs₀min⟩ := hs₀
  refine ⟨s₀, hs₀ham, hs₀min, ?_⟩
  intro s hs hne
  have hle : G.hamWt s₀ ≤ G.hamWt s := hs₀min s hs
  rw [gW_hamWt G hwf (rhoList ρ) s₀ hs₀ham, gW_hamWt G hwf (rhoList ρ) s hs]
  rcases lt_or_eq_of_le hle with hlt | heq
  · have h1 := rho_sum_lt G hwf (rhoList ρ) (fun i hi => rhoList_lt ρ i hi) s₀ hs₀ham
    have h2 : bMul G.n G.arcs.length * (G.hamWt s₀ + 1) ≤
        bMul G.n G.arcs.length * G.hamWt s := Nat.mul_le_mul_left _ hlt
    rw [Nat.mul_add, Nat.mul_one] at h2
    have h3 := Nat.zero_le (∑ i ∈ arcIdxSet G s, (rhoList ρ).getD (i : ℕ) 0)
    linarith
  · have hmem : arcIdxSet G s ∈ hamFamMin G := by
      unfold hamFamMin
      refine Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs, ?_⟩, rfl⟩
      intro s' hs'
      rw [← heq]
      exact hs₀min s' hs'
    have hne' : arcIdxSet G s ≠ arcIdxSet G s₀ := fun h => hne (arcIdxSet_inj G hwf s s₀ hs hs₀ham h)
    have hlt' := hmin (arcIdxSet G s) hmem hne'
    rw [osum_arcIdxSet, osum_arcIdxSet] at hlt'
    rw [← heq]
    have h3 := Nat.zero_le (∑ i ∈ arcIdxSet G s, (rhoList ρ).getD (i : ℕ) 0)
    linarith

end RingCSP.TspRand
