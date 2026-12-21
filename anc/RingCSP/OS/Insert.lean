module

public import RingCSP.OS.Marked

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

theorem Tins_eq (F : ℕ → Fm) (j t : ℕ) : Tins F j t = (wid j (marked F t)).card + Dl F j t := by
  induction t with
  | zero => simp [Tins, Dl, marked, wid]
  | succ t ih =>
    have hsub : marked F t ⊆ F t := marked_sub F t
    have hm : marked F (t + 1) = (marked F t ∩ F (t + 1)) ∪ ins F t := rfl
    have hW : wid j (marked F (t + 1)) = wid j (marked F t ∩ F (t + 1)) ∪ wid j (ins F t) := by
      rw [hm]
      exact Finset.filter_union _ _ _
    have hdisj : Disjoint (wid j (marked F t ∩ F (t + 1))) (wid j (ins F t)) := by
      rw [Finset.disjoint_left]
      intro C h1 h2
      have hm1 : C ∈ marked F t := (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).1
      have h2' : C ∈ F (t + 1) \ F t := (Finset.mem_filter.mp h2).1
      exact (Finset.mem_sdiff.mp h2').2 (hsub hm1)
    have hU : (wid j (marked F (t + 1))).card
        = (wid j (marked F t ∩ F (t + 1))).card + (wid j (ins F t)).card := by
      rw [hW]
      exact Finset.card_union_of_disjoint hdisj
    have hR : wid j (marked F t ∩ F (t + 1)) = (wid j (marked F t)).filter (fun C => C ∈ F (t + 1)) := by
      ext C
      simp only [wid, Finset.mem_filter, Finset.mem_inter]
      tauto
    have hD : wid j (marked F t ∩ del F t) = (wid j (marked F t)).filter (fun C => C ∉ F (t + 1)) := by
      ext C
      simp only [wid, del, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hm', -, hn⟩, hc⟩
        exact ⟨⟨hm', hc⟩, hn⟩
      · rintro ⟨⟨hm', hc⟩, hn⟩
        exact ⟨⟨hm', hsub hm', hn⟩, hc⟩
    have hcard : (wid j (marked F t ∩ F (t + 1))).card + (wid j (marked F t ∩ del F t)).card
        = (wid j (marked F t)).card := by
      rw [hR, hD]
      exact Finset.card_filter_add_card_filter_not _
    simp only [Tins, Dl, Finset.sum_range_succ] at ih ⊢
    omega

theorem marked_width_le {M n k d : ℕ} {F : ℕ → Fm} {b : ℕ → Bool} (hM : 2 ≤ M)
    (hP : IsPath M n k F b d) : ∀ t ≤ d, ∀ j, 1 ≤ j →
      (wid j (marked F t)).card ≤ 4 * n * M ^ (j - 1) := by
  intro t ht j hj
  have hG : Good n k (F t) := isPath_good hP t ht
  have hS : (Finset.range n ×ˢ (Finset.univ : Finset Bool)).card = n * 2 := by
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool]
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · have hj1 : j = 1 := by omega
    subst hj1
    have hsub : wid 1 (marked F t) ⊆
        (Finset.range n ×ˢ (Finset.univ : Finset Bool)).image (fun l => ({l} : FCl)) := by
      intro C hC
      have hC' := hC
      unfold wid at hC'
      obtain ⟨hCm, hC1⟩ := Finset.mem_filter.mp hC'
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hC1
      refine Finset.mem_image.mpr ⟨a, ?_, rfl⟩
      have hlt : a.1 < n := hG.2.2.1 _ (marked_sub F t hCm) a (Finset.mem_singleton_self a)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_univ _⟩
    calc (wid 1 (marked F t)).card
        ≤ ((Finset.range n ×ˢ (Finset.univ : Finset Bool)).image (fun l => ({l} : FCl))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range n ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_image_le
      _ = n * 2 := hS
      _ ≤ 4 * n * M ^ (1 - 1) := by
          simp only [Nat.sub_self, pow_zero, mul_one]
          omega
  · have hterm : ∀ l : Lit,
        ((wid j (marked F t)).filter fun C => ({l} : FCl) ⊆ C).card ≤ 2 * M ^ (j - 1) := by
      intro l
      have h := marked_deg hM hP t ht ({l} : FCl) j (by simp) (by rw [Finset.card_singleton]; omega)
      rw [Finset.card_singleton] at h
      exact h.le
    have hsub : wid j (marked F t) ⊆ (Finset.range n ×ˢ (Finset.univ : Finset Bool)).biUnion
        (fun l => (wid j (marked F t)).filter fun C => ({l} : FCl) ⊆ C) := by
      intro C hC
      have hC' := hC
      unfold wid at hC'
      obtain ⟨hCm, hCj⟩ := Finset.mem_filter.mp hC'
      have hpos : C.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hpos
      have hlt : a.1 < n := hG.2.2.1 _ (marked_sub F t hCm) a ha
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt,
        Finset.mem_univ _⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hC, Finset.singleton_subset_iff.mpr ha⟩
    calc (wid j (marked F t)).card
        ≤ ((Finset.range n ×ˢ (Finset.univ : Finset Bool)).biUnion
            (fun l => (wid j (marked F t)).filter fun C => ({l} : FCl) ⊆ C)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ l ∈ Finset.range n ×ˢ (Finset.univ : Finset Bool),
            ((wid j (marked F t)).filter fun C => ({l} : FCl) ⊆ C).card := Finset.card_biUnion_le
      _ ≤ ∑ l ∈ Finset.range n ×ˢ (Finset.univ : Finset Bool), 2 * M ^ (j - 1) :=
          Finset.sum_le_sum fun l _ => hterm l
      _ = (n * 2) * (2 * M ^ (j - 1)) := by rw [Finset.sum_const, smul_eq_mul, hS]
      _ = 4 * n * M ^ (j - 1) := by ring

theorem Dl_le {M n k d : ℕ} {F : ℕ → Fm} {b : ℕ → Bool} (hM : 2 ≤ M)
    (hP : IsPath M n k F b d) : ∀ t ≤ d, ∀ j,
      Dl F j t ≤ 2 * ∑ i ∈ Finset.Ico 1 j, M ^ (j - i) * Tins F i t := by
  intro t ht j
  have hstep : ∀ s < t, (wid j (marked F s ∩ del F s)).card ≤
      ∑ i ∈ Finset.Ico 1 j, 2 * M ^ (j - i) * (wid i (ins F s)).card := by
    intro s hs
    have hsd : s < d := lt_of_lt_of_le hs ht
    obtain ⟨c, H, hch, hnext⟩ := hP.2 s hsd
    have hG : Good n k (F s) := isPath_good hP s hsd.le
    have hV : Viol M (F s) c H := hch.1
    have hX : F (s + 1) = kidA (F s) c H ∨ F (s + 1) = kidB (F s) c H := by
      rw [hnext]
      split_ifs <;> simp
    have hcov : wid j (marked F s ∩ del F s) ⊆ (Finset.Ico 1 j).biUnion
        (fun i => (wid i (ins F s)).biUnion
          (fun S => (wid j (marked F s)).filter fun C => S ⊆ C)) := by
      intro C hC
      have hC' := hC
      unfold wid at hC'
      obtain ⟨hCmd, hCj⟩ := Finset.mem_filter.mp hC'
      have hCm : C ∈ marked F s := (Finset.mem_inter.mp hCmd).1
      have hCF : C ∈ F s \ F (s + 1) := (Finset.mem_inter.mp hCmd).2
      obtain ⟨S, hS, hSC, hSne⟩ :=
        kid_del hG hV hX C (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hCF).1, (Finset.mem_sdiff.mp hCF).2⟩)
      have hS1 : 1 ≤ S.card := (kid_ins_width hG hV hX S hS).1
      have hSlt : S.card < j := by
        rw [← hCj]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSC, hSne⟩)
      refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Ico.mpr ⟨hS1, hSlt⟩,
        Finset.mem_biUnion.mpr ⟨S, ?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨hS, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hCm, hCj⟩, hSC⟩
    calc (wid j (marked F s ∩ del F s)).card
        ≤ ((Finset.Ico 1 j).biUnion (fun i => (wid i (ins F s)).biUnion
            (fun S => (wid j (marked F s)).filter fun C => S ⊆ C))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ i ∈ Finset.Ico 1 j, ((wid i (ins F s)).biUnion
            (fun S => (wid j (marked F s)).filter fun C => S ⊆ C)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.Ico 1 j, ∑ S ∈ wid i (ins F s),
            ((wid j (marked F s)).filter fun C => S ⊆ C).card :=
          Finset.sum_le_sum fun i _ => Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.Ico 1 j, ∑ S ∈ wid i (ins F s), 2 * M ^ (j - i) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun S hS => ?_
          obtain ⟨hi1, hij⟩ := Finset.mem_Ico.mp hi
          have hSi : S.card = i := (Finset.mem_filter.mp hS).2
          have h := marked_deg hM hP s hsd.le S j (by omega) (by omega)
          rw [hSi] at h
          exact h.le
      _ = ∑ i ∈ Finset.Ico 1 j, 2 * M ^ (j - i) * (wid i (ins F s)).card :=
          Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc Dl F j t
      ≤ ∑ s ∈ Finset.range t, ∑ i ∈ Finset.Ico 1 j, 2 * M ^ (j - i) * (wid i (ins F s)).card :=
        Finset.sum_le_sum fun s hs => hstep s (Finset.mem_range.mp hs)
    _ = ∑ i ∈ Finset.Ico 1 j, 2 * M ^ (j - i) * ∑ s ∈ Finset.range t, (wid i (ins F s)).card := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = 2 * ∑ i ∈ Finset.Ico 1 j, M ^ (j - i) * Tins F i t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold Tins
        ring

theorem Tins_rec {M n k d : ℕ} {F : ℕ → Fm} {b : ℕ → Bool} (hM : 2 ≤ M)
    (hP : IsPath M n k F b d) : ∀ j, 1 ≤ j →
      Tins F j d ≤ 4 * n * M ^ (j - 1) + 2 * ∑ i ∈ Finset.Ico 1 j, M ^ (j - i) * Tins F i d := by
  intro j hj
  rw [Tins_eq F j d]
  exact add_le_add (marked_width_le hM hP d le_rfl j hj) (Dl_le hM hP d le_rfl j)

end RingCSP.OS
