module

public import RingCSP.OS.KidGood
public import RingCSP.OS.KidIns

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

theorem marked_sub (F : ℕ → Fm) (t : ℕ) : marked F t ⊆ F t := by
  induction t with
  | zero => intro C hC; simp [marked] at hC
  | succ t ih =>
    intro C hC
    simp only [marked, ins, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hC
    rcases hC with ⟨-, hC⟩ | ⟨hC, -⟩ <;> exact hC

/-- Old clauses: if `j < c`, fewer than `M^{j−|S|}` clauses of width `j` contain `S`. -/
theorem Marked_old {M c j : ℕ} {F : Fm} (hM : 2 ≤ M)
    (hmin : ∀ c' H', Viol M F c' H' → c ≤ c') (hjc : j < c) {S : FCl}
    (hS1 : 1 ≤ S.card) (hSj : S.card < j) :
    deg F j S < M ^ (j - S.card) := by
  by_contra h
  push_neg at h
  have hpos : 0 < deg F j S := lt_of_lt_of_le (pow_pos (by omega) _) h
  have hV : Viol M F j S :=
    ⟨Finset.card_pos.mp (by omega), hSj, hpos, h⟩
  have := hmin j S hV
  omega

/-- A new width-`j` clause set containing `S`: fewer than `M^{j−|S|}` of them. -/
theorem Marked_new {M n k c j : ℕ} {F X : Fm} {H S : FCl} (hM : 2 ≤ M) (hG : Good n k F)
    (hV : Viol M F c H) (hmaxH : ∀ H', Viol M F c H' → H'.card ≤ H.card) (hjc : j < c)
    (hS1 : 1 ≤ S.card) (hSj : S.card < j)
    (hX : X = kidA F c H ∨ X = kidB F c H) :
    ((wid j (X \ F)).filter fun C => S ⊆ C).card < M ^ (j - S.card) := by
  have hpow : 2 ≤ M ^ (j - S.card) := by
    calc 2 ≤ M := hM
      _ = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ (j - S.card) := Nat.pow_le_pow_right (by omega) (by omega)
  rcases hX with rfl | rfl
  · rw [kidA_ins hG hV]
    have hsub : ((wid j {H}).filter fun C => S ⊆ C) ⊆ {H} := by
      intro Y hY
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hY).1).1
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  · have hsubQ : ((wid j (kidB F c H \ F)).filter fun C => S ⊆ C) ⊆
        ((sel F c H).filter fun C => S ⊆ C \ H).image (· \ H) := by
      intro Y hY
      obtain ⟨hY1, hSY⟩ := Finset.mem_filter.mp hY
      obtain ⟨hYk, hYc⟩ := Finset.mem_filter.mp hY1
      rcases Finset.mem_union.mp (kidB_ins_sub hG hV hYk) with hP | hU
      · obtain ⟨C, hC, hCY⟩ := Finset.mem_image.mp hP
        have hCY' : C \ H = Y := hCY
        refine Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, ?_⟩, hCY⟩
        rw [hCY']
        exact hSY
      · exfalso
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hU
        simp only [Finset.card_singleton] at hYc
        omega
    have hcardQ : ((wid j (kidB F c H \ F)).filter fun C => S ⊆ C).card ≤
        ((sel F c H).filter fun C => S ⊆ C \ H).card :=
      (Finset.card_le_card hsubQ).trans Finset.card_image_le
    by_cases hN : ((wid j (kidB F c H \ F)).filter fun C => S ⊆ C).Nonempty
    · obtain ⟨Y, hY⟩ := hN
      have hYimg : Y ∈ (sel F c H).image (· \ H) :=
        Finset.image_subset_image (Finset.filter_subset _ _) (hsubQ hY)
      have hYj : Y.card = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hY).1).2
      have hYc : Y.card = c - H.card := petal_card F c H Y hYimg
      obtain ⟨C, hCQ, hCY⟩ := Finset.mem_image.mp (hsubQ hY)
      have hCY' : C \ H = Y := hCY
      have hSCH : S ⊆ C \ H := (Finset.mem_filter.mp hCQ).2
      have hdisj : Disjoint S H :=
        Finset.disjoint_left.mpr fun s hs hsH => (Finset.mem_sdiff.mp (hSCH hs)).2 hsH
      have hcard : (H ∪ S).card = H.card + S.card :=
        Finset.card_union_of_disjoint hdisj.symm
      have hjH : H.card + j = c := by omega
      have hdeg : deg F c (H ∪ S) < M ^ (c - (H ∪ S).card) := by
        by_contra hcon
        push_neg at hcon
        have hpos : 0 < deg F c (H ∪ S) := lt_of_lt_of_le (pow_pos (by omega) _) hcon
        have hViol : Viol M F c (H ∪ S) :=
          ⟨Finset.card_pos.mp (by omega), by omega, hpos, hcon⟩
        have := hmaxH (H ∪ S) hViol
        omega
      have hQdeg : ((sel F c H).filter fun C => S ⊆ C \ H).card ≤
          (F.filter fun C => C.card = c ∧ (H ∪ S) ⊆ C).card := by
        apply Finset.card_le_card
        intro C hC
        obtain ⟨hCs, hSC⟩ := Finset.mem_filter.mp hC
        obtain ⟨hCF, hCc, hHC⟩ := Finset.mem_filter.mp hCs
        have hSC' : S ⊆ C := fun s hs => (Finset.mem_sdiff.mp (hSC hs)).1
        exact Finset.mem_filter.mpr ⟨hCF, hCc, Finset.union_subset hHC hSC'⟩
      have e : c - (H ∪ S).card = j - S.card := by omega
      rw [e] at hdeg
      unfold deg at hdeg
      exact lt_of_le_of_lt (hcardQ.trans hQdeg) hdeg
    · rw [Finset.not_nonempty_iff_eq_empty] at hN
      rw [hN, Finset.card_empty]
      exact pow_pos (by omega) _

theorem marked_deg {M n k d : ℕ} {F : ℕ → Fm} {b : ℕ → Bool} (hM : 2 ≤ M)
    (hP : IsPath M n k F b d) : ∀ t ≤ d, ∀ (S : FCl) (j : ℕ), 1 ≤ S.card → S.card < j →
      ((wid j (marked F t)).filter fun C => S ⊆ C).card < 2 * M ^ (j - S.card) := by
  intro t
  induction t with
  | zero =>
    intro _ S j _ _
    have h0 : ((wid j (marked F 0)).filter fun C => S ⊆ C).card = 0 := by
      simp [marked, wid]
    rw [h0]
    have : 0 < M ^ (j - S.card) := pow_pos (by omega) _
    omega
  | succ t ih =>
    intro ht S j hS1 hSj
    have hG : Good n k (F t) := isPath_good hP t (by omega)
    obtain ⟨c, H, hch, hnext⟩ := hP.2 t (by omega)
    obtain ⟨hV, hminc, hmaxH⟩ := hch
    have hIH := ih (by omega) S j hS1 hSj
    have hm : marked F (t + 1) = (marked F t ∩ F (t + 1)) ∪ ins F t := rfl
    have hX : F (t + 1) = kidA (F t) c H ∨ F (t + 1) = kidB (F t) c H := by
      rw [hnext]
      split_ifs <;> simp
    have hins : ∀ X ∈ ins F t, X.card < c := fun X hX' =>
      (kid_ins_width hG hV hX X hX').2
    by_cases hcj : c ≤ j
    · have hsub : ((wid j (marked F (t + 1))).filter fun C => S ⊆ C) ⊆
          ((wid j (marked F t)).filter fun C => S ⊆ C) := by
        intro Y hY
        simp only [wid, hm, Finset.mem_filter, Finset.mem_union, Finset.mem_inter] at hY ⊢
        obtain ⟨⟨hmem, hYj⟩, hSY⟩ := hY
        rcases hmem with ⟨hmt, -⟩ | hin
        · exact ⟨⟨hmt, hYj⟩, hSY⟩
        · exfalso
          have := hins Y hin
          omega
      exact lt_of_le_of_lt (Finset.card_le_card hsub) hIH
    · push_neg at hcj
      have hO : deg (F t) j S < M ^ (j - S.card) := Marked_old hM hminc hcj hS1 hSj
      have hN : ((wid j (ins F t)).filter fun C => S ⊆ C).card < M ^ (j - S.card) :=
        Marked_new hM hG hV hmaxH hcj hS1 hSj hX
      have hsub : ((wid j (marked F (t + 1))).filter fun C => S ⊆ C) ⊆
          (F t).filter (fun C => C.card = j ∧ S ⊆ C) ∪
            ((wid j (ins F t)).filter fun C => S ⊆ C) := by
        intro Y hY
        simp only [wid, hm, Finset.mem_filter, Finset.mem_union, Finset.mem_inter] at hY
        obtain ⟨⟨hmem, hYj⟩, hSY⟩ := hY
        rcases hmem with ⟨hmt, -⟩ | hin
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
            ⟨marked_sub F t hmt, hYj, hSY⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hin, hYj⟩, hSY⟩))
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      unfold deg at hO
      omega

end RingCSP.OS
