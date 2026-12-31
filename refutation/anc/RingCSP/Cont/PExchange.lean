module

public import RingCSP.Cont.PDefs

@[expose] public section

namespace RingCSP.Cont.Pack

open Finset

private theorem lexLt_irrefl' (Q : Finset ℕ) : ¬ LexLt Q Q := by
  rintro (h | ⟨_, i, hi, hi', _⟩)
  · exact lt_irrefl _ h
  · exact hi' hi

private theorem lexLt_trans' {Q R T : Finset ℕ} (h₁ : LexLt Q R) (h₂ : LexLt R T) :
    LexLt Q T := by
  rcases h₁ with h₁ | ⟨c₁, i, hiQ, hiR, hi⟩ <;> rcases h₂ with h₂ | ⟨c₂, j, hjR, hjT, hj⟩
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inl (c₂ ▸ h₁)
  · exact Or.inl (c₁ ▸ h₂)
  · right
    refine ⟨c₁.trans c₂, ?_⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · refine ⟨i, hiQ, fun h => hiR ((hj i hij).2 h), fun l hl => ?_⟩
      exact (hi l hl).trans (hj l (hl.trans hij))
    · exact absurd hjR hiR
    · refine ⟨j, (hi j hij).2 hjR, hjT, fun l hl => ?_⟩
      exact (hi l (hl.trans hij)).trans (hj l hl)

private theorem lexLt_total' {Q R : Finset ℕ} (hc : Q.card = R.card) (hne : Q ≠ R) :
    LexLt Q R ∨ LexLt R Q := by
  classical
  have hex : ∃ i, ¬ (i ∈ Q ↔ i ∈ R) := by
    by_contra h
    push Not at h
    exact hne (Finset.ext h)
  let i := Nat.find hex
  have hi : ¬ (i ∈ Q ↔ i ∈ R) := Nat.find_spec hex
  have hlt : ∀ l < i, (l ∈ Q ↔ l ∈ R) := fun l hl => by
    have := Nat.find_min hex hl
    simpa using this
  by_cases hQ : i ∈ Q
  · exact Or.inl (Or.inr ⟨hc, i, hQ, fun h => hi ⟨fun _ => h, fun _ => hQ⟩, hlt⟩)
  · have hR : i ∈ R := by
      by_contra hR; exact hi ⟨fun h => absurd h hQ, fun h => absurd h hR⟩
    exact Or.inr (Or.inr ⟨hc.symm, i, hR, hQ, fun l hl => (hlt l hl).symm⟩)

theorem prefLt_irrefl (w : ℕ → ℕ) (Q : Finset ℕ) : ¬ PrefLt w Q Q := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lexLt_irrefl' Q h

theorem prefLt_trans (w : ℕ → ℕ) {Q R T : Finset ℕ} (h₁ : PrefLt w Q R) (h₂ : PrefLt w R T) :
    PrefLt w Q T := by
  rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
  · exact Or.inl (h₂.trans h₁)
  · exact Or.inl (e₂ ▸ h₁)
  · exact Or.inl (e₁ ▸ h₂)
  · exact Or.inr ⟨e₁.trans e₂, lexLt_trans' h₁ h₂⟩

theorem prefLt_total (w : ℕ → ℕ) {Q R : Finset ℕ} (hc : Q.card = R.card) (hne : Q ≠ R) :
    PrefLt w Q R ∨ PrefLt w R Q := by
  rcases lt_trichotomy (setWt w Q) (setWt w R) with h | h | h
  · exact Or.inr (Or.inl h)
  · rcases lexLt_total' hc hne with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inl (Or.inl h)

private instance prefLt_isStrictOrder (w : ℕ → ℕ) : IsStrictOrder (Finset ℕ) (PrefLt w) where
  irrefl := prefLt_irrefl w
  trans _ _ _ := prefLt_trans w

theorem exists_preferred (m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (j : ℕ)
    (h : ∃ Q, IsPack m A j Q) : ∃ S, IsPreferred m A w j S := by
  obtain ⟨Q, hQ⟩ := h
  let s : Set (Finset ℕ) := {R | IsPack m A j R}
  have hfin : s.Finite := by
    apply (Finset.finite_toSet (range m).powerset).subset
    intro R hR
    simpa only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      Finset.coe_subset] using hR.1
  obtain ⟨⟨S, hS⟩, -, hmin⟩ :=
    (hfin.wellFoundedOn (r := PrefLt w)).has_min Set.univ ⟨⟨Q, hQ⟩, trivial⟩
  refine ⟨S, hS, fun R hR hRS => ?_⟩
  rcases prefLt_total w (hS.2.1.trans hR.2.1.symm) (Ne.symm hRS) with h | h
  · exact h
  · exact absurd h (hmin ⟨R, hR⟩ trivial)

theorem preferred_max {m : ℕ} {A : ℕ → Finset ℕ} {w : ℕ → ℕ} {j : ℕ} {S R : Finset ℕ}
    (hS : IsPreferred m A w j S) (hR : IsPack m A j R) : setWt w R ≤ setWt w S := by
  by_cases h : R = S
  · rw [h]
  · rcases hS.2 R hR h with h' | ⟨h', _⟩
    · exact h'.le
    · exact h'.ge

theorem exchange {m : ℕ} {A : ℕ → Finset ℕ} {w : ℕ → ℕ} {k : ℕ} {S Q R : Finset ℕ}
    (hne : ∀ i < m, (A i).Nonempty) (hS : IsPreferred m A w k S) (hQ : Q ⊆ S)
    (hR : IsPack m A Q.card R) (hY : Disjoint (uni A R) (yOf A S Q)) (hRQ : R ≠ Q) :
    PrefLt w Q R := by
  classical
  set D := S \ Q with hD
  have hDR : Disjoint D R := by
    rw [Finset.disjoint_left]
    intro i hiD hiR
    have him : i < m := by simpa using hR.1 hiR
    obtain ⟨x, hx⟩ := hne i him
    have h1 : x ∈ uni A R := Finset.mem_biUnion.2 ⟨i, hiR, hx⟩
    have h2 : x ∈ yOf A S Q := Finset.mem_biUnion.2 ⟨i, hiD, hx⟩
    exact Finset.disjoint_left.1 hY h1 h2
  have hDQ : Disjoint D Q := Finset.sdiff_disjoint
  have hSeq : S = D ∪ Q := (Finset.sdiff_union_of_subset hQ).symm
  set S' := D ∪ R with hS'
  have hpack : IsPack m A k S' := by
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.union_subset (Finset.sdiff_subset.trans hS.1.1) hR.1
    · rw [Finset.card_union_of_disjoint hDR, hR.2.1, ← hS.1.2.1, hSeq,
        Finset.card_union_of_disjoint hDQ]
    · intro a ha b hb hab
      simp only [hS', Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hS.1.2.2 (Finset.mem_coe.2 (Finset.sdiff_subset ha))
          (Finset.mem_coe.2 (Finset.sdiff_subset hb)) hab
      · -- A a ⊆ Y, A b ⊆ uni R
        refine Finset.disjoint_left.2 fun x hxa hxb => ?_
        exact Finset.disjoint_left.1 hY (Finset.mem_biUnion.2 ⟨b, hb, hxb⟩)
          (Finset.mem_biUnion.2 ⟨a, ha, hxa⟩)
      · refine Finset.disjoint_left.2 fun x hxa hxb => ?_
        exact Finset.disjoint_left.1 hY (Finset.mem_biUnion.2 ⟨a, ha, hxa⟩)
          (Finset.mem_biUnion.2 ⟨b, hb, hxb⟩)
      · exact hR.2.2 (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) hab
  have hS'ne : S' ≠ S := by
    intro h
    apply hRQ
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have : x ∈ S := h ▸ Finset.mem_union_right _ hx
      rw [hSeq] at this
      rcases Finset.mem_union.1 this with h1 | h1
      · exact absurd hx (Finset.disjoint_left.1 hDR h1)
      · exact h1
    · rw [hR.2.1]
  have hwS : setWt w S = setWt w D + setWt w Q := by
    rw [hSeq]; unfold setWt; rw [Finset.sum_union hDQ]
  have hwS' : setWt w S' = setWt w D + setWt w R := by
    unfold setWt; rw [Finset.sum_union hDR]
  rcases hS.2 S' hpack hS'ne with h | ⟨he, hl⟩
  · left; omega
  · right
    refine ⟨by omega, ?_⟩
    rcases hl with hl | ⟨_, i, hiS, hiS', hi⟩
    · exact absurd (hpack.2.1.trans hS.1.2.1.symm) (ne_of_gt hl)
    · right
      refine ⟨hR.2.1.symm, i, ?_, ?_, ?_⟩
      · rw [hSeq] at hiS
        rcases Finset.mem_union.1 hiS with h1 | h1
        · exact absurd (Finset.mem_union_left _ h1) hiS'
        · exact h1
      · exact fun h => hiS' (Finset.mem_union_right _ h)
      · intro l hl
        have := hi l hl
        rw [hSeq] at this
        by_cases hlD : l ∈ D
        · exact ⟨fun h => absurd h (Finset.disjoint_left.1 hDQ hlD),
            fun h => absurd h (Finset.disjoint_left.1 hDR hlD)⟩
        · simpa [hS', hlD] using this

end RingCSP.Cont.Pack
