module

public import RingCSP.Cont.SCDefs
public import RingCSP.Cont.WCanon
public import RingCSP.Cont.WLex

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpecCont RingCSP.Cont

theorem memSC_downClosed (I : SCInst) : DownClosed I.m (memSC I) := by
  intro S T hS hTS hmem
  simp only [memSC, decide_eq_true_eq] at hmem ⊢
  obtain ⟨hSr, hmin⟩ := hmem
  refine ⟨hTS.trans hSr, fun T' hT' hU => ?_⟩
  have hR : (S \ T) ∪ T' ⊆ range I.m :=
    union_subset ((sdiff_subset).trans hSr) (mem_powerset.mp hT')
  have hsplit : ∀ A B : Finset ℕ, unionOf I (A ∪ B) = unionOf I A ∪ unionOf I B := by
    intro A B
    ext x
    simp only [unionOf, mem_biUnion, mem_union]
    constructor
    · rintro ⟨a, ha | ha, hx⟩
      · exact Or.inl ⟨a, ha, hx⟩
      · exact Or.inr ⟨a, ha, hx⟩
    · rintro (⟨a, ha, hx⟩ | ⟨a, ha, hx⟩)
      · exact ⟨a, Or.inl ha, hx⟩
      · exact ⟨a, Or.inr ha, hx⟩
  have hUR : unionOf I ((S \ T) ∪ T') = unionOf I S := by
    rw [hsplit, hU, ← hsplit, sdiff_union_of_subset hTS]
  have h1 := hmin _ (mem_powerset.mpr hR) hUR
  unfold setWt at h1 ⊢
  have h2 := Finset.sum_union_inter (s₁ := S \ T) (s₂ := T') (f := scW I)
  have h3 := Finset.sum_sdiff hTS (f := scW I)
  omega

end RingCSP.Cont.SC
