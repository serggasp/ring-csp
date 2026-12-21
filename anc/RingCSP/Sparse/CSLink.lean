module

public import RingCSP.Sparse.CSStep

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Helpers -/

theorem CSLink_pw_mono {p : ℚ} (hp0 : 0 ≤ p) {A B : Hyp V} (h : A ⊆ B) : pw p A ≤ pw p B := by
  unfold pw
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => pow_nonneg hp0 _)

theorem CSLink_pw_union {p : ℚ} (hp0 : 0 ≤ p) (A B : Hyp V) :
    pw p (A ∪ B) ≤ pw p A + pw p B := by
  unfold pw
  have h : ∑ x ∈ A ∪ B, p ^ x.card + ∑ x ∈ A ∩ B, p ^ x.card
      = ∑ x ∈ A, p ^ x.card + ∑ x ∈ B, p ^ x.card := Finset.sum_union_inter
  have h2 : 0 ≤ ∑ x ∈ A ∩ B, p ^ x.card := Finset.sum_nonneg fun x _ => pow_nonneg hp0 _
  linarith

theorem CSLink_mem (L : Finset V) (H : Hyp V) (s : ℕ) (E : Finset V) :
    E ∈ sLink L H s ↔ ∃ D ∈ H, D.card = s ∧ L ⊆ D ∧ D \ L = E := by
  unfold sLink
  constructor
  · intro hE
    obtain ⟨D, hD, hDE⟩ := Finset.mem_image.1 hE
    obtain ⟨hDH, hc1, hc2⟩ := Finset.mem_filter.1 hD
    exact ⟨D, hDH, hc1, hc2, hDE⟩
  · rintro ⟨D, hDH, hc1, hc2, rfl⟩
    exact Finset.mem_image.2 ⟨D, Finset.mem_filter.2 ⟨hDH, hc1, hc2⟩, rfl⟩

theorem CSLink_mono (L : Finset V) (s : ℕ) {A B : Hyp V} (h : A ⊆ B) :
    sLink L A s ⊆ sLink L B s := by
  intro E hE
  obtain ⟨D, hDA, hc1, hc2, hDE⟩ := (CSLink_mem L A s E).1 hE
  exact (CSLink_mem L B s E).2 ⟨D, h hDA, hc1, hc2, hDE⟩

theorem CSLink_union_sub (L : Finset V) (s : ℕ) (A B : Hyp V) :
    sLink L (A ∪ B) s ⊆ sLink L A s ∪ sLink L B s := by
  intro E hE
  obtain ⟨D, hDU, hc1, hc2, hDE⟩ := (CSLink_mem L (A ∪ B) s E).1 hE
  rcases Finset.mem_union.1 hDU with h1 | h1
  · exact Finset.mem_union_left _ ((CSLink_mem L A s E).2 ⟨D, h1, hc1, hc2, hDE⟩)
  · exact Finset.mem_union_right _ ((CSLink_mem L B s E).2 ⟨D, h1, hc1, hc2, hDE⟩)

/-- An edge `L` of `H` with `|L| < s` has an empty link at size `s`. -/
theorem CSLink_empty_of_mem (H : Hyp V) (hH : IsAntichain (· ⊆ ·) (H : Set (Finset V)))
    (L : Finset V) (hL : L ∈ H) (s : ℕ) (hLs : L.card < s) : sLink L H s = ∅ := by
  apply Finset.subset_empty.1
  intro E hE
  obtain ⟨D, hDH, hc1, hc2, -⟩ := (CSLink_mem L H s E).1 hE
  have hne : L ≠ D := by
    intro h
    rw [← h] at hc1
    omega
  exact (hH (Finset.mem_coe.2 hL) (Finset.mem_coe.2 hDH) hne hc2).elim

/-- If `|L| ≤ s` and `L ∉ H`, the link of `L` at size `s` is empty. -/
theorem CSLink_empty_of_le (H : Hyp V) (L : Finset V) (hL : L ∉ H) (s : ℕ) (hLs : s ≤ L.card) :
    sLink L H s = ∅ := by
  apply Finset.subset_empty.1
  intro E hE
  obtain ⟨D, hDH, hc1, hc2, -⟩ := (CSLink_mem L H s E).1 hE
  have hLD : L = D := Finset.eq_of_subset_of_card_le hc2 (by rw [hc1]; exact hLs)
  exact (hL (by rw [hLD]; exact hDH)).elim

theorem CSLink_card (H : Hyp V) (Q : Finset V) (s : ℕ) (E : Finset V) (hE : E ∈ sLink Q H s) :
    E.card + Q.card = s := by
  obtain ⟨D, -, hc1, hc2, rfl⟩ := (CSLink_mem Q H s E).1 hE
  have hle : Q.card ≤ D.card := Finset.card_le_card hc2
  rw [Finset.card_sdiff_of_subset hc2]
  omega

/-- The link of `L` in the link of `Q` is inside the link of `Q ∪ L`. -/
theorem CSLink_link_sub (H : Hyp V) (Q L : Finset V) (s u : ℕ) :
    sLink L (sLink Q H s) u ⊆ sLink (Q ∪ L) H s := by
  intro E hE
  obtain ⟨D, hDF, -, hLD, rfl⟩ := (CSLink_mem L (sLink Q H s) u E).1 hE
  obtain ⟨E0, hE0, hE0c, hQE0, rfl⟩ := (CSLink_mem Q H s D).1 hDF
  refine (CSLink_mem (Q ∪ L) H s _).2 ⟨E0, hE0, hE0c, ?_, ?_⟩
  · exact Finset.union_subset hQE0 (fun x hx => (Finset.mem_sdiff.1 (hLD hx)).1)
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto

/-- The weight of the link of `L` in the new edges `F' ∈ {link of Q, {Q}}` is at most `1/(4r)`. -/
theorem CSLink_F_bound (r : ℕ) (hr : 2 ≤ r) (p : ℚ) (hp0 : 0 < p) (hp : p ≤ 1 / (4 * (r : ℚ)))
    (H : Hyp V) (hanti : IsAntichain (· ⊆ ·) (H : Set (Finset V))) (s : ℕ) (Q : Finset V)
    (hgood : CSGood r p H s Q) (hmax : ∀ L' : Finset V, CSGood r p H s L' → Q ⊆ L' → L' = Q)
    (F' : Hyp V) (hF' : F' = sLink Q H s ∨ F' = {Q}) (hne : F'.Nonempty) (u : ℕ)
    (hu : ∀ E ∈ F', E.card = u) (L : Finset V) (hL1 : 1 ≤ L.card) (hLu : L.card < u) :
    pw p (sLink L F' u) ≤ 1 / (4 * (r : ℚ)) := by
  obtain ⟨hs2, hsr, -, -, -⟩ := hgood
  have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have h4 : (0 : ℚ) < 4 * r := by linarith
  have hp1 : p ≤ 1 := le_trans hp (by rw [div_le_one h4]; linarith)
  have hLne : L.Nonempty := Finset.card_pos.1 (by omega)
  rcases hF' with hF1 | hF1
  · rw [hF1] at hu hne ⊢
    obtain ⟨E1, hE1⟩ := hne
    have hcE1 := CSLink_card H Q s E1 hE1
    have hu1 := hu E1 hE1
    have hQs : u + Q.card = s := by omega
    have hcu := Finset.card_union_le Q L
    by_cases hmeet : ∃ x, x ∈ L ∧ x ∈ Q
    · obtain ⟨x, hxL, hxQ⟩ := hmeet
      have hempty : sLink L (sLink Q H s) u = ∅ := by
        apply Finset.subset_empty.1
        intro E hE
        obtain ⟨D, hDF, -, hLD, rfl⟩ := (CSLink_mem L (sLink Q H s) u E).1 hE
        obtain ⟨E0, -, -, -, rfl⟩ := (CSLink_mem Q H s D).1 hDF
        exact absurd hxQ (Finset.mem_sdiff.1 (hLD hxL)).2
      rw [hempty]
      unfold pw
      rw [Finset.sum_empty]
      positivity
    · push_neg at hmeet
      have hQLne : Q ∪ L ≠ Q := by
        intro h
        obtain ⟨x, hx⟩ := hLne
        have hxQ : x ∈ Q := by
          rw [← h]
          exact Finset.mem_union_right _ hx
        exact hmeet x hx hxQ
      have hbd : pw p (sLink (Q ∪ L) H s) ≤ 1 / (4 * (r : ℚ)) := by
        by_cases hQLH : Q ∪ L ∈ H
        · rw [CSLink_empty_of_mem H hanti (Q ∪ L) hQLH s (by omega)]
          unfold pw
          rw [Finset.sum_empty]
          positivity
        · by_contra hlt
          push_neg at hlt
          obtain ⟨x0, hx0⟩ := hLne
          have hg : CSGood r p H s (Q ∪ L) := by
            unfold CSGood
            exact ⟨hs2, hsr, ⟨x0, Finset.mem_union_right _ hx0⟩, hQLH, hlt⟩
          exact hQLne (hmax (Q ∪ L) hg (fun x hx => Finset.mem_union_left _ hx))
      exact le_trans (CSLink_pw_mono hp0.le (CSLink_link_sub H Q L s u)) hbd
  · rw [hF1] at hu hne ⊢
    have hQu : Q.card = u := hu Q (Finset.mem_singleton_self Q)
    by_cases hLQ : L ⊆ Q
    · have hsub : sLink L {Q} u ⊆ {Q \ L} := by
        intro E hE
        obtain ⟨D, hDs, -, -, rfl⟩ := (CSLink_mem L {Q} u E).1 hE
        rw [Finset.mem_singleton] at hDs
        rw [hDs]
        exact Finset.mem_singleton_self _
      have hcard : (Q \ L).card = u - L.card := by
        rw [Finset.card_sdiff_of_subset hLQ, hQu]
      have hk : 1 ≤ (Q \ L).card := by omega
      calc pw p (sLink L {Q} u) ≤ pw p {Q \ L} := CSLink_pw_mono hp0.le hsub
        _ = p ^ (Q \ L).card := by simp only [pw, Finset.sum_singleton]
        _ ≤ p ^ 1 := pow_le_pow_of_le_one hp0.le hp1 hk
        _ = p := pow_one p
        _ ≤ 1 / (4 * (r : ℚ)) := hp
    · have hempty : sLink L {Q} u = ∅ := by
        apply Finset.subset_empty.1
        intro E hE
        obtain ⟨D, hDs, -, hLD, -⟩ := (CSLink_mem L {Q} u E).1 hE
        rw [Finset.mem_singleton] at hDs
        rw [hDs] at hLD
        exact absurd hLD hLQ
      rw [hempty]
      simp only [pw, Finset.sum_empty]
      positivity

/-- One step of a CS run: the bound of `CSLink_small` passes from `H` to `minH (H ∪ F')`. -/
theorem CSLink_step (r : ℕ) (hr : 2 ≤ r) (p : ℚ) (hp0 : 0 < p) (hp : p ≤ 1 / (4 * (r : ℚ)))
    (R : QueryRule V) (hR : IsCSRule r p R) (H : Hyp V)
    (hanti : IsAntichain (· ⊆ ·) (H : Set (Finset V)))
    (IH : ∀ (s : ℕ) (L : Finset V), 1 ≤ L.card → L.card < s → s < r →
      pw p (sLink L H s) ≤ 1 / (2 * (r : ℚ)))
    (S Q : Finset V) (F F' : Hyp V) (h : R S H = some (Q, F)) (hF' : F' = F ∨ F' = {Q})
    (s0 : ℕ) (L : Finset V) (hL1 : 1 ≤ L.card) (hLs0 : L.card < s0) (hs0r : s0 < r) :
    pw p (sLink L (minH (H ∪ F')) s0) ≤ 1 / (2 * (r : ℚ)) := by
  obtain ⟨s, hgood, hFs, hmin, hmax⟩ := (hR S H).2 Q F h
  have hgood2 := hgood
  obtain ⟨hs2, hsr, -, -, -⟩ := hgood2
  have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hr
  obtain ⟨hF'ne, u, hus, hu⟩ : F'.Nonempty ∧ ∃ u, u < s ∧ ∀ E ∈ F', E.card = u := by
    rcases hF' with hF1 | hF1
    · rw [hF1, hFs]
      obtain ⟨hne, -, hu', -, -⟩ := CSStep_link r p H hanti s Q hgood
      exact ⟨hne, hu'⟩
    · rw [hF1]
      obtain ⟨hne, -, hu', -, -⟩ := CSStep_single r p H hanti s Q hgood
      exact ⟨hne, hu'⟩
  have hminsub : minH (H ∪ F') ⊆ H ∪ F' := by
    unfold minH
    exact Finset.filter_subset _ _
  have hmono : pw p (sLink L (minH (H ∪ F')) s0) ≤ pw p (sLink L H s0) + pw p (sLink L F' s0) :=
    le_trans (CSLink_pw_mono hp0.le (CSLink_mono L s0 hminsub))
      (le_trans (CSLink_pw_mono hp0.le (CSLink_union_sub L s0 H F')) (CSLink_pw_union hp0.le _ _))
  by_cases hsu : s0 = u
  · have hH1 : pw p (sLink L H s0) ≤ 1 / (4 * (r : ℚ)) := by
      rw [hsu]
      by_cases hLH : L ∈ H
      · rw [CSLink_empty_of_mem H hanti L hLH u (by omega)]
        unfold pw
        rw [Finset.sum_empty]
        positivity
      · have hnot : ¬ (1 / (4 * (r : ℚ)) < pw p (sLink L H u)) := by
          intro hlt
          have hg : CSGood r p H u L := by
            unfold CSGood
            exact ⟨by omega, by omega, Finset.card_pos.1 (by omega), hLH, hlt⟩
          have := hmin u L hg
          omega
        exact not_lt.1 hnot
    have hF'2 : F' = sLink Q H s ∨ F' = {Q} := by
      rcases hF' with h1 | h1
      · left
        rw [h1, hFs]
      · right
        exact h1
    have hF2 : pw p (sLink L F' s0) ≤ 1 / (4 * (r : ℚ)) := by
      rw [hsu]
      exact CSLink_F_bound r hr p hp0 hp H hanti s Q hgood hmax F' hF'2 hF'ne u hu L hL1
        (by omega)
    have heq : (1 : ℚ) / (2 * (r : ℚ)) = 1 / (4 * (r : ℚ)) + 1 / (4 * (r : ℚ)) := by
      ring
    linarith
  · have hz : sLink L F' s0 = ∅ := by
      apply Finset.subset_empty.1
      intro E hE
      obtain ⟨D, hDF, hDc, -, -⟩ := (CSLink_mem L F' s0 E).1 hE
      exact absurd (show s0 = u by have := hu D hDF; omega) hsu
    have h0 : pw p (sLink L F' s0) = 0 := by
      rw [hz]
      unfold pw
      rw [Finset.sum_empty]
    linarith [IH s0 L hL1 hLs0 hs0r]

/-! ## The two statements -/

theorem CSLink_small (r : ℕ) (hr : 2 ≤ r) (p : ℚ) (hp0 : 0 < p) (hp : p ≤ 1 / (8 * r ^ 2))
    (R : QueryRule V) (hR : IsCSRule r p R) (H₀ : Hyp V) (hH₀ : ∀ E ∈ H₀, E.card = r)
    (X : Finset V) :
    ∀ (t s : ℕ) (L : Finset V), 1 ≤ L.card → L.card < s → s < r →
      pw p (sLink L (runN R H₀ X t).2 s) ≤ 1 / (2 * r) := by
  have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hp' : p ≤ 1 / (4 * (r : ℚ)) := by
    have h4 : (0 : ℚ) < 4 * r := by linarith
    have h48 : 4 * (r : ℚ) ≤ 8 * (r : ℚ) ^ 2 := by nlinarith [hr2]
    exact le_trans hp (one_div_le_one_div_of_le h4 h48)
  intro t
  induction t with
  | zero =>
    intro s L hL1 hLs hsr
    have h0 : (runN R H₀ X 0).2 = H₀ := rfl
    have hz : sLink L (runN R H₀ X 0).2 s = ∅ := by
      rw [h0]
      apply Finset.subset_empty.1
      intro E hE
      obtain ⟨D, hDH, hDc, -, -⟩ := (CSLink_mem L H₀ s E).1 hE
      exfalso
      have := hH₀ D hDH
      omega
    rw [hz]
    unfold pw
    rw [Finset.sum_empty]
    positivity
  | succ n ih =>
    intro s L hL1 hLs hsr
    have hinv := CSStep_inv r hr p hp0 R hR H₀ hH₀ X n
    obtain ⟨hanti, -, -⟩ := hinv
    rw [QRRun_succ]
    unfold runStep
    rcases hR' : R (runN R H₀ X n).1 (runN R H₀ X n).2 with _ | ⟨Q, F⟩
    · simp only
      exact ih s L hL1 hLs hsr
    · simp only
      split_ifs with hQX
      · exact CSLink_step r hr p hp0 hp' R hR (runN R H₀ X n).2 hanti ih _ Q F F hR' (Or.inl rfl)
          s L hL1 hLs hsr
      · exact CSLink_step r hr p hp0 hp' R hR (runN R H₀ X n).2 hanti ih _ Q F {Q} hR'
          (Or.inr rfl) s L hL1 hLs hsr

theorem CSLink_half (r : ℕ) (hr : 2 ≤ r) (p : ℚ) (hp0 : 0 < p) (hp : p ≤ 1 / (8 * r ^ 2))
    (R : QueryRule V) (hR : IsCSRule r p R) (H₀ : Hyp V) (hH₀ : ∀ E ∈ H₀, E.card = r)
    (X : Finset V) :
    ∀ (t : ℕ) (L : Finset V), L.Nonempty → ¬ InUp (runN R H₀ X t).2 L →
      ∑ s ∈ range r, pw p (sLink L (runN R H₀ X t).2 s) ≤ 1 / 2 := by
  intro t L hLne hnot
  have hL1 : 1 ≤ L.card := Finset.card_pos.2 hLne
  have hLnot : L ∉ (runN R H₀ X t).2 := fun hm => hnot ⟨L, hm, subset_rfl⟩
  have hbound : ∀ s ∈ range r, pw p (sLink L (runN R H₀ X t).2 s) ≤ 1 / (2 * (r : ℚ)) := by
    intro s hs
    rw [Finset.mem_range] at hs
    by_cases hls : L.card < s
    · exact CSLink_small r hr p hp0 hp R hR H₀ hH₀ X t s L hL1 hls hs
    · rw [CSLink_empty_of_le _ L hLnot s (by omega)]
      unfold pw
      rw [Finset.sum_empty]
      positivity
  have hsum := Finset.sum_le_card_nsmul (range r)
    (fun s => pw p (sLink L (runN R H₀ X t).2 s)) _ hbound
  rw [Finset.card_range, nsmul_eq_mul] at hsum
  have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hval : (r : ℚ) * (1 / (2 * (r : ℚ))) = 1 / 2 := by
    rw [mul_one_div, div_eq_iff (by linarith : (0 : ℚ) < 2 * r).ne']
    ring
  linarith

end RingCSP.Sparse
