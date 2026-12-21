module

public import RingCSP.Par.ParDefs

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

theorem exists_singular_of_not_isoUnique {n K : ℕ} (𝓕 : Finset (Finset (Fin n)))
    (h : 𝓕.Nonempty) (ω : Fin n → Fin K) (hn : ¬ IsoUnique 𝓕 ω) : ∃ v, Singular 𝓕 ω v := by
  obtain ⟨X, hX, hmin⟩ := Finset.exists_min_image 𝓕 (osum ω) h
  unfold IsoUnique at hn
  push_neg at hn
  obtain ⟨Y, hY, hne, hle⟩ := hn X hX
  have heq : osum ω Y = osum ω X := le_antisymm hle (hmin Y hY)
  have hdiff : ∃ v, (v ∈ X ∧ v ∉ Y) ∨ (v ∈ Y ∧ v ∉ X) := by
    by_contra hc
    push_neg at hc
    apply hne
    ext v
    constructor
    · intro hv
      exact (hc v).2 hv
    · intro hv
      exact (hc v).1 hv
  obtain ⟨v, hvX | hvY⟩ := hdiff
  · exact ⟨v, X, hX, Y, hY, hvX.1, hvX.2, heq.symm, hmin⟩
  · exact ⟨v, Y, hY, X, hX, hvY.1, hvY.2, heq, fun Z hZ => by rw [heq]; exact hmin Z hZ⟩

end RingCSP.Par
