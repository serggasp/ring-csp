module

public import RingCSP.OS.Abs

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

/-- Every clause of `X` contains an inclusion-minimal clause of `X`. -/
theorem KidSem_exists_min (X : Fm) (C : FCl) (hC : C ∈ X) :
    ∃ D ∈ minimals X, D ⊆ C := by
  classical
  obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image (X.filter fun E => E ⊆ C) Finset.card
    ⟨C, Finset.mem_filter.2 ⟨hC, Finset.Subset.refl C⟩⟩
  obtain ⟨hDX, hDC⟩ := Finset.mem_filter.1 hD
  refine ⟨D, Finset.mem_filter.2 ⟨hDX, fun E hE hED => ?_⟩, hDC⟩
  have hEC : E ⊆ C := hED.trans hDC
  have h1 : D.card ≤ E.card := hmin E (Finset.mem_filter.2 ⟨hE, hEC⟩)
  exact Finset.eq_of_subset_of_card_le hED h1

theorem KidSem_satF_union (a : ℕ → Bool) (X Y : Fm) :
    SatF a (X ∪ Y) ↔ SatF a X ∧ SatF a Y := by
  unfold SatF
  constructor
  · intro h
    exact ⟨fun C hC => h C (Finset.mem_union_left _ hC),
      fun C hC => h C (Finset.mem_union_right _ hC)⟩
  · rintro ⟨h1, h2⟩ C hC
    rcases Finset.mem_union.1 hC with hC | hC
    · exact h1 C hC
    · exact h2 C hC

theorem KidSem_split (a : ℕ → Bool) (F S : Fm) (hS : S ⊆ F) :
    SatF a F ↔ SatF a (F \ S) ∧ SatF a S := by
  unfold SatF
  constructor
  · intro h
    exact ⟨fun C hC => h C (Finset.mem_sdiff.1 hC).1, fun C hC => h C (hS hC)⟩
  · rintro ⟨h1, h2⟩ C hC
    by_cases hCS : C ∈ S
    · exact h2 C hCS
    · exact h1 C (Finset.mem_sdiff.2 ⟨hC, hCS⟩)

/-- `F_B`'s unit clauses `{¬ℓ}`, `ℓ ∈ H`, are satisfied exactly when no literal of `H` is. -/
theorem KidSem_units (a : ℕ → Bool) (H : FCl) :
    SatF a (units H) ↔ ∀ l ∈ H, ¬ satLit a l := by
  unfold SatF units
  constructor
  · intro h l hl hs
    obtain ⟨l', hl', hs'⟩ := h {negL l} (Finset.mem_image.2 ⟨l, hl, rfl⟩)
    rw [Finset.mem_singleton.1 hl'] at hs'
    obtain ⟨v, b⟩ := l
    have e1 : a v = b := hs
    have e2 : a v = !b := hs'
    rw [e1] at e2
    revert e2
    cases b <;> decide
  · intro h C hC
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hC
    refine ⟨negL l, Finset.mem_singleton_self _, ?_⟩
    obtain ⟨v, b⟩ := l
    have h' : ¬ (a v = b) := h (v, b) hl
    show a v = !b
    generalize a v = x at h' ⊢
    cases x <;> cases b <;> simp_all

theorem satF_minimals (a : ℕ → Bool) (X : Fm) : SatF a (minimals X) ↔ SatF a X := by
  constructor
  · intro h C hC
    obtain ⟨D, hD, hDC⟩ := KidSem_exists_min X C hC
    obtain ⟨l, hl, hs⟩ := h D hD
    exact ⟨l, hDC hl, hs⟩
  · intro h C hC
    exact h C (Finset.mem_filter.1 hC).1

theorem satF_kids (a : ℕ → Bool) (F : Fm) (c : ℕ) (H : FCl) :
    (SatF a F ↔ SatF a (kidA F c H) ∨ SatF a (kidB F c H)) ∧
      ¬ (SatF a (kidA F c H) ∧ SatF a (kidB F c H)) := by
  have hS : sel F c H ⊆ F := Finset.filter_subset _ _
  have hSplit : SatF a F ↔ SatF a (F \ sel F c H) ∧ SatF a (sel F c H) :=
    KidSem_split a F (sel F c H) hS
  have hA : SatF a (kidA F c H) ↔ SatF a (F \ sel F c H) ∧ ∃ l ∈ H, satLit a l := by
    unfold kidA
    rw [satF_minimals, KidSem_satF_union]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2 H (Finset.mem_singleton_self H)⟩
    · rintro ⟨h1, l, hl, hs⟩
      exact ⟨h1, fun C hC => by
        rw [Finset.mem_singleton.1 hC]
        exact ⟨l, hl, hs⟩⟩
  have hB : SatF a (kidB F c H) ↔ SatF a (F \ sel F c H) ∧
      SatF a ((sel F c H).image (· \ H)) ∧ ∀ l ∈ H, ¬ satLit a l := by
    unfold kidB
    rw [satF_minimals]
    simp only [KidSem_satF_union, KidSem_units, and_assoc]
  -- on the selected clauses, when no literal of `H` is true
  have hSI : ∀ C ∈ sel F c H, (∃ l ∈ C, satLit a l) ↔
      (∃ l ∈ C \ H, satLit a l) ∨ ∃ l ∈ H, satLit a l := by
    intro C hC
    constructor
    · rintro ⟨l, hl, hs⟩
      by_cases hlH : l ∈ H
      · exact Or.inr ⟨l, hlH, hs⟩
      · exact Or.inl ⟨l, Finset.mem_sdiff.2 ⟨hl, hlH⟩, hs⟩
    · rintro (⟨l, hl, hs⟩ | ⟨l, hl, hs⟩)
      · exact ⟨l, (Finset.mem_sdiff.1 hl).1, hs⟩
      · exact ⟨l, (Finset.mem_filter.1 hC).2.2 hl, hs⟩
  by_cases hT : ∃ l ∈ H, satLit a l
  · -- some literal of `H` is true: child A holds, child B fails, and all selected clauses hold
    have hSS : SatF a (sel F c H) := fun C hC => by
      obtain ⟨l, hl, hs⟩ := hT
      exact ⟨l, (Finset.mem_filter.1 hC).2.2 hl, hs⟩
    have hBf : ¬ SatF a (kidB F c H) := fun hb => by
      obtain ⟨_, _, hu⟩ := hB.1 hb
      obtain ⟨l, hl, hs⟩ := hT
      exact hu l hl hs
    have hAt : SatF a (kidA F c H) ↔ SatF a (F \ sel F c H) :=
      ⟨fun h => (hA.1 h).1, fun h => hA.2 ⟨h, hT⟩⟩
    refine ⟨⟨?_, ?_⟩, fun h => hBf h.2⟩
    · intro hF
      exact Or.inl (hAt.2 (hSplit.1 hF).1)
    · rintro (h | h)
      · exact hSplit.2 ⟨hAt.1 h, hSS⟩
      · exact absurd h hBf
  · -- no literal of `H` is true: child A fails, child B holds exactly when `F` does
    have hAf : ¬ SatF a (kidA F c H) := fun h => by
      obtain ⟨_, l, hl, hs⟩ := hA.1 h
      exact hT ⟨l, hl, hs⟩
    have hT' : ∀ l ∈ H, ¬ satLit a l := fun l hl hs => hT ⟨l, hl, hs⟩
    have hSI' : SatF a (sel F c H) ↔ SatF a ((sel F c H).image (· \ H)) := by
      constructor
      · intro h D hD
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hD
        exact (hSI C hC).1 (h C hC) |>.elim id (fun h' => absurd h' hT)
      · intro h C hC
        exact (hSI C hC).2 (Or.inl (h (C \ H) (Finset.mem_image.2 ⟨C, hC, rfl⟩)))
    refine ⟨⟨?_, ?_⟩, fun h => hAf h.1⟩
    · intro hF
      exact Or.inr (hB.2 ⟨(hSplit.1 hF).1, hSI'.1 (hSplit.1 hF).2, hT'⟩)
    · rintro (h | h)
      · exact absurd h hAf
      · obtain ⟨h1, h2, _⟩ := hB.1 h
        exact hSplit.2 ⟨h1, hSI'.2 h2⟩

end RingCSP.OS
