module

public import RingCSP.OS.Abs

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

theorem KidGood_negL_negL (l : Lit) : negL (negL l) = l := by
  obtain ⟨v, b⟩ := l
  cases b <;> rfl

theorem KidGood_negL_ne (l : Lit) : negL l ≠ l := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [negL]

theorem KidGood_nontaut_sub {C D : FCl} (hC : nontaut C) (hDC : D ⊆ C) : nontaut D := by
  intro l hl hneg
  exact hC l (hDC hl) (hDC hneg)

theorem KidGood_minimals {n k : ℕ} {X : Fm}
    (h : ∀ C ∈ X, nontaut C ∧ (∀ l ∈ C, l.1 < n) ∧ C.card ≤ k) :
    Good n k (minimals X) := by
  unfold Good
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC D hD hDC
    exact (Finset.mem_filter.1 hC).2 D (Finset.mem_filter.1 hD).1 hDC
  · intro C hC
    exact (h C (Finset.mem_filter.1 hC).1).1
  · intro C hC l hl
    exact (h C (Finset.mem_filter.1 hC).1).2.1 l hl
  · intro C hC
    exact (h C (Finset.mem_filter.1 hC).1).2.2

theorem KidGood_viol {M n k c : ℕ} {F : Fm} {H : FCl} (hG : Good n k F) (hV : Viol M F c H) :
    ∃ C₀ ∈ F, C₀.card = c ∧ H ⊆ C₀ ∧ H.Nonempty ∧ H.card < c ∧ c ≤ k := by
  obtain ⟨hne, hlt, hpos, -⟩ := hV
  have hpos' : 0 < (F.filter fun C => C.card = c ∧ H ⊆ C).card := hpos
  obtain ⟨C₀, hC₀⟩ := Finset.card_pos.1 hpos'
  obtain ⟨hF, hc, hs⟩ := Finset.mem_filter.1 hC₀
  have hck := hG.2.2.2 C₀ hF
  exact ⟨C₀, hF, hc, hs, hne, hlt, by omega⟩

theorem good_kidA {M n k c : ℕ} {F : Fm} {H : FCl} (hG : Good n k F) (hV : Viol M F c H) :
    Good n k (kidA F c H) := by
  obtain ⟨C₀, hF, hc, hs, hne, hlt, hck⟩ := KidGood_viol hG hV
  unfold kidA
  apply KidGood_minimals
  intro C hC
  rcases Finset.mem_union.1 hC with hC | hC
  · exact ⟨hG.2.1 C (Finset.mem_sdiff.1 hC).1, hG.2.2.1 C (Finset.mem_sdiff.1 hC).1,
      hG.2.2.2 C (Finset.mem_sdiff.1 hC).1⟩
  · rw [Finset.mem_singleton] at hC
    rw [hC]
    exact ⟨KidGood_nontaut_sub (hG.2.1 C₀ hF) hs,
      fun l hl => hG.2.2.1 C₀ hF l (hs hl), by omega⟩

theorem good_kidB {M n k c : ℕ} {F : Fm} {H : FCl} (hG : Good n k F) (hV : Viol M F c H) :
    Good n k (kidB F c H) := by
  obtain ⟨C₀, hF, hc, hs, hne, hlt, hck⟩ := KidGood_viol hG hV
  unfold kidB
  apply KidGood_minimals
  intro C hC
  rcases Finset.mem_union.1 hC with hC | hC
  · rcases Finset.mem_union.1 hC with hC | hC
    · exact ⟨hG.2.1 C (Finset.mem_sdiff.1 hC).1, hG.2.2.1 C (Finset.mem_sdiff.1 hC).1,
        hG.2.2.2 C (Finset.mem_sdiff.1 hC).1⟩
    · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hC
      have hDF : D ∈ F := (Finset.mem_filter.1 hD).1
      have hsub : D \ H ⊆ D := fun x hx => (Finset.mem_sdiff.1 hx).1
      exact ⟨KidGood_nontaut_sub (hG.2.1 D hDF) hsub,
        fun l hl => hG.2.2.1 D hDF l (hsub hl),
        (Finset.card_le_card hsub).trans (hG.2.2.2 D hDF)⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hC
    have hpos := Finset.card_pos.2 hne
    refine ⟨?_, ?_, ?_⟩
    · intro m hm hneg
      rw [Finset.mem_singleton] at hm hneg
      rw [hm, KidGood_negL_negL] at hneg
      exact KidGood_negL_ne l hneg.symm
    · intro m hm
      rw [Finset.mem_singleton] at hm
      rw [hm]
      exact hG.2.2.1 C₀ hF l (hs hl)
    · rw [Finset.card_singleton]
      omega

theorem isPath_good {M n k d : ℕ} {F : ℕ → Fm} {b : ℕ → Bool} (hP : IsPath M n k F b d) :
    ∀ t ≤ d, Good n k (F t) := by
  obtain ⟨h0, hstep⟩ := hP
  intro t
  induction t with
  | zero => intro _; exact h0
  | succ t ih =>
    intro ht
    have hG := ih (by omega)
    obtain ⟨c, H, hch, hnext⟩ := hstep t (by omega)
    obtain ⟨hV, -, -⟩ := hch
    rw [hnext]
    split_ifs
    · exact good_kidB hG hV
    · exact good_kidA hG hV

end RingCSP.OS
