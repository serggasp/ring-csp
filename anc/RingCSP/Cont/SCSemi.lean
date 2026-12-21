module

public import RingCSP.Cont.SCDefs

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpecCont RingCSP.Cont

/-- Transfer of optimal values along two maps: every `P`-element has a `Q`-element of no larger
`g`-value, and every `Q`-element has a `P`-element of equal `f`-value. -/
private theorem isOptMin_transfer {α β : Type} (o : Option ℕ) (P : α → Prop) (f : α → ℕ)
    (Q : β → Prop) (g : β → ℕ)
    (hA : ∀ x, P x → ∃ y, Q y ∧ g y ≤ f x) (hB : ∀ y, Q y → ∃ x, P x ∧ f x = g y) :
    IsOptMin o P f ↔ IsOptMin o Q g := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun w hw => ?_⟩
    · constructor
      · intro ho y hy
        obtain ⟨x, hx, _⟩ := hB y hy
        exact h1.mp ho x hx
      · intro hall
        apply h1.mpr
        intro x hx
        obtain ⟨y, hy, _⟩ := hA x hx
        exact hall y hy
    · obtain ⟨⟨x, hx, hfx⟩, hlow⟩ := h2 w hw
      obtain ⟨y, hy, hgy⟩ := hA x hx
      refine ⟨⟨y, hy, ?_⟩, ?_⟩
      · obtain ⟨x', hx', hf'⟩ := hB y hy
        have := hlow x' hx'
        omega
      · intro y' hy'
        obtain ⟨x', hx', hf'⟩ := hB y' hy'
        have := hlow x' hx'
        omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun w hw => ?_⟩
    · constructor
      · intro ho x hx
        obtain ⟨y, hy, _⟩ := hA x hx
        exact h1.mp ho y hy
      · intro hall
        apply h1.mpr
        intro y hy
        obtain ⟨x, hx, _⟩ := hB y hy
        exact hall x hx
    · obtain ⟨⟨y, hy, hgy⟩, hlow⟩ := h2 w hw
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hx, hfx⟩ := hB y hy
        exact ⟨x, hx, hfx.trans hgy⟩
      · intro x hx
        obtain ⟨y', hy', hg'⟩ := hA x hx
        have := hlow y' hy'
        omega

/-- An element `u < n` lies in the set of some index, which is `< n` (well-formedness). -/
private theorem mem_setOf_lt (I : SCInst) (hwf : I.WellFormed) (i x : ℕ) (hx : x ∈ I.setOf i) :
    x < I.n := by
  unfold SCInst.setOf at hx
  rw [List.mem_toFinset] at hx
  by_cases hi : i < I.sets.length
  · exact hwf.2.1 _ (List.getElem_mem hi) x (by rwa [List.getD_eq_getElem _ _ hi] at hx)
  · rw [List.getD_eq_default _ _ (by omega)] at hx
    simp at hx

theorem semi_opt_iff (I : SCInst) (hwf : I.WellFormed) (o : Option ℕ) :
    IsOptMin o I.IsCover I.weight ↔ IsOptMin o (IsSemi I) (semiWt I) := by
  refine isOptMin_transfer o I.IsCover I.weight (IsSemi I) (semiWt I) ?_ ?_
  · -- a cover gives a semi-matching whose weight is at most the cover's weight
    intro S hS
    have hex : ∀ u : Fin I.n, ∃ i : Fin I.m, (u : ℕ) ∈ I.setOf i ∧ (i : ℕ) ∈ S := by
      intro u
      have hu : (u : ℕ) ∈ S.biUnion I.setOf := by
        rw [hS.2]
        exact mem_range.mpr u.isLt
      obtain ⟨i, hiS, hui⟩ := mem_biUnion.mp hu
      exact ⟨⟨i, hS.1 i hiS⟩, hui, hiS⟩
    let σ : Fin I.n → Fin I.m := fun u => (hex u).choose
    have hσ : ∀ u, (u : ℕ) ∈ I.setOf (σ u) ∧ ((σ u : Fin I.m) : ℕ) ∈ S := fun u =>
      (hex u).choose_spec
    refine ⟨σ, fun u => (hσ u).1, ?_⟩
    unfold semiWt SCInst.weight
    apply Finset.sum_le_sum_of_subset
    intro x hx
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    exact (hσ u).2
  · -- a semi-matching gives a cover of the same weight
    intro σ hσ
    refine ⟨univ.image fun u : Fin I.n => (σ u : ℕ), ⟨?_, ?_⟩, rfl⟩
    · intro i hi
      obtain ⟨u, _, rfl⟩ := mem_image.mp hi
      exact (σ u).isLt
    · ext x
      constructor
      · intro hx
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
        obtain ⟨u, _, rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (mem_setOf_lt I hwf _ x hxi)
      · intro hx
        rw [mem_range] at hx
        refine mem_biUnion.mpr ⟨(σ ⟨x, hx⟩ : ℕ), mem_image.mpr ⟨⟨x, hx⟩, mem_univ _, rfl⟩, ?_⟩
        exact hσ ⟨x, hx⟩

end RingCSP.Cont.SC
