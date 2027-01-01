module

public import RingCSP.Steps.F5Data
public import RingCSP.Cont.TSound

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM

theorem tourZ_eq (G : Digraph) (hwf : G.WellFormed) (η : ℕ) (hn : G.n = 2 ^ η + 1) (hη : 1 ≤ η)
    (s : Fin G.n → Fin G.n) (hs : G.IsHam s) (ℓ p q : ℕ) (hℓ : ℓ < η) :
    (tourZ G s ℓ p q).toFinset =
      (cycTri G η s ℓ).filter fun t => grpF G t.2.1 = p ∧ grpF G t.2.2 = q := by
  have hδ := tDelta_pow η hη
  have hp : padN G.n = G.n := by rw [hn]; exact hδ.2
  have hd : tDelta G.n = η := by rw [hn]; exact hδ.1
  have hℓ' : ℓ < tDelta G.n := hd ▸ hℓ
  have hpos : 0 < G.n := by rw [hn]; exact Nat.succ_pos _
  have hV : ∀ k, tourV G s k = cycV G s k := by
    intro k; rw [tS_tourV_eq s hpos]; unfold cycV; rw [dite_eq_left hpos]
  ext t
  rw [List.mem_toFinset, tS_mem_tourZ' hp hs ℓ p q hℓ', tS_mem_tourTri ℓ hℓ', Finset.mem_filter]
  unfold cycTri posTri grpF
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h1, h2⟩
    refine ⟨⟨_, ⟨i, hi, rfl⟩, ?_⟩, h1, h2⟩
    unfold tS_tt; rw [hd, hV, hV, hV]
  · rintro ⟨⟨_, ⟨i, hi, rfl⟩, rfl⟩, h1, h2⟩
    have he : tS_tt G s ℓ i = (cycV G s (i * 2 ^ (η - ℓ)),
        cycV G s (i * 2 ^ (η - ℓ) + 2 ^ (η - ℓ - 1)), cycV G s ((i + 1) * 2 ^ (η - ℓ))) := by
      unfold tS_tt; rw [hd, hV, hV, hV]
    exact ⟨⟨i, hi, he⟩, h1, h2⟩

end RingCSP.Steps
