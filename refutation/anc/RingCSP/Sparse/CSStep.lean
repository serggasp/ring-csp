module

public import RingCSP.Sparse.CSMin
public import RingCSP.Sparse.QRRun

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- A good pair `(s, Q)` has an edge `E ∈ H` of size `s` containing `Q`. -/
theorem CSStep_exists (r : ℕ) (p : ℚ) (Hi : Hyp V) (s : ℕ) (Q : Finset V)
    (hgood : CSGood r p Hi s Q) : ∃ E ∈ Hi, E.card = s ∧ Q ⊆ E := by
  have hpos := hgood.2.2.2.2
  have hne : (sLink Q Hi s).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem] at hpos
    have h0 : (0 : ℚ) ≤ 1 / (4 * (r : ℚ)) := by positivity
    simp only [pw, Finset.sum_empty] at hpos
    linarith
  obtain ⟨x, hx⟩ := hne
  unfold sLink at hx
  obtain ⟨E, hE, -⟩ := Finset.mem_image.1 hx
  obtain ⟨hEH, hEc⟩ := Finset.mem_filter.1 hE
  exact ⟨E, hEH, hEc.1, hEc.2⟩

/-- The edges of `F = sLink Q H s` of a good pair: each is `E₀ \ Q` for an edge `E₀ ∈ H` of
size `s` containing `Q`, and `Q` is a proper subset of `E₀`. -/
theorem CSStep_link (r : ℕ) (p : ℚ) (Hi : Hyp V) (hanti : IsAntichain (· ⊆ ·) (Hi : Set (Finset V)))
    (s : ℕ) (Q : Finset V) (hgood : CSGood r p Hi s Q) :
    (sLink Q Hi s).Nonempty ∧
      (∀ E ∈ sLink Q Hi s, E.Nonempty ∧ E.card < s ∧ ¬ InUp Hi E) ∧
      (∃ u, u < s ∧ ∀ E ∈ sLink Q Hi s, E.card = u) ∧
      IsAntichain (· ⊆ ·) ((sLink Q Hi s : Hyp V) : Set (Finset V)) ∧
      minH (Hi ∪ sLink Q Hi s) = (Hi.filter fun G => ¬ InUp (sLink Q Hi s) G) ∪ sLink Q Hi s := by
  obtain ⟨E1, hE1, hcard1, hQE1⟩ := CSStep_exists r p Hi s Q hgood
  obtain ⟨hs2, -, hQne, hQnot, -⟩ := hgood
  have hQ1 : 1 ≤ Q.card := Finset.card_pos.2 hQne
  have hmemF : ∀ E ∈ sLink Q Hi s, ∃ E0 ∈ Hi, E0.card = s ∧ Q ⊆ E0 ∧ E = E0 \ Q := by
    intro E hE
    unfold sLink at hE
    obtain ⟨E0, hE0', rfl⟩ := Finset.mem_image.1 hE
    obtain ⟨hEH, hc⟩ := Finset.mem_filter.1 hE0'
    exact ⟨E0, hEH, hc.1, hc.2, rfl⟩
  have hcardF : ∀ E ∈ sLink Q Hi s, E.card = s - Q.card := by
    intro E hE
    obtain ⟨E0, _, hc, hQE0, rfl⟩ := hmemF E hE
    rw [Finset.card_sdiff_of_subset hQE0, hc]
  -- for `E₀ ∈ H` containing `Q`: `Q` is a proper subset of `E₀`
  have hQlt : ∀ E0 ∈ Hi, Q ⊆ E0 → Q.card < E0.card := by
    intro E0 hE0 hQE0
    have hne : Q ≠ E0 := fun h => hQnot (by rw [h]; exact hE0)
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hQE0, hne⟩)
  have hFanti : IsAntichain (· ⊆ ·) ((sLink Q Hi s : Hyp V) : Set (Finset V)) := by
    intro X hX Y hY hne hsub
    have hXc := hcardF X (Finset.mem_coe.1 hX)
    have hYc := hcardF Y (Finset.mem_coe.1 hY)
    exact hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq (hYc.trans hXc.symm)))
  have hFH : ∀ E ∈ sLink Q Hi s, ∃ G ∈ Hi, E ⊂ G := by
    intro E hE
    obtain ⟨E0, hE0, -, hQE0, rfl⟩ := hmemF E hE
    exact ⟨E0, hE0, Finset.sdiff_ssubset hQE0 hQne⟩
  refine ⟨?_, ?_, ?_, hFanti, (CSMin_eq Hi (sLink Q Hi s) hanti hFanti hFH).1⟩
  · exact ⟨E1 \ Q, Finset.mem_image.2 ⟨E1, Finset.mem_filter.2 ⟨hE1, hcard1, hQE1⟩, rfl⟩⟩
  · intro E hE
    obtain ⟨E0, hE0, hc, hQE0, rfl⟩ := hmemF E hE
    refine ⟨?_, ?_, ?_⟩
    · apply Finset.card_pos.1
      rw [Finset.card_sdiff_of_subset hQE0]
      have := hQlt E0 hE0 hQE0
      omega
    · rw [hcardF _ hE]
      omega
    · rintro ⟨G, hG, hGsub⟩
      have hGE0 : G ⊆ E0 := fun x hx => (Finset.mem_sdiff.1 (hGsub hx)).1
      by_cases hGE : G = E0
      · rw [hGE] at hGsub
        obtain ⟨x, hx⟩ := hQne
        have hxE0 : x ∈ E0 \ Q := hGsub (hQE0 hx)
        exact (Finset.mem_sdiff.1 hxE0).2 hx
      · exact hanti (Finset.mem_coe.2 hG) (Finset.mem_coe.2 hE0) hGE hGE0
  · refine ⟨s - Q.card, by omega, hcardF⟩

/-- A good pair `(s, Q)` gives the edge set `{Q}` with the same properties. -/
theorem CSStep_single (r : ℕ) (p : ℚ) (Hi : Hyp V) (hanti : IsAntichain (· ⊆ ·) (Hi : Set (Finset V)))
    (s : ℕ) (Q : Finset V) (hgood : CSGood r p Hi s Q) :
    ({Q} : Hyp V).Nonempty ∧
      (∀ E ∈ ({Q} : Hyp V), E.Nonempty ∧ E.card < s ∧ ¬ InUp Hi E) ∧
      (∃ u, u < s ∧ ∀ E ∈ ({Q} : Hyp V), E.card = u) ∧
      IsAntichain (· ⊆ ·) (({Q} : Hyp V) : Set (Finset V)) ∧
      minH (Hi ∪ {Q}) = (Hi.filter fun G => ¬ InUp ({Q} : Hyp V) G) ∪ ({Q} : Hyp V) := by
  obtain ⟨E0, hE0, hcard, hQE0⟩ := CSStep_exists r p Hi s Q hgood
  obtain ⟨-, -, hQne, hQnot, -⟩ := hgood
  have hne : Q ≠ E0 := fun h => hQnot (by rw [h]; exact hE0)
  have hssub : Q ⊂ E0 := Finset.ssubset_iff_subset_ne.2 ⟨hQE0, hne⟩
  have hQlt : Q.card < s := by
    rw [← hcard]
    exact Finset.card_lt_card hssub
  have hFH : ∀ E ∈ ({Q} : Hyp V), ∃ G ∈ Hi, E ⊂ G := by
    intro E hE
    rw [Finset.mem_singleton] at hE
    rw [hE]
    exact ⟨E0, hE0, hssub⟩
  have hFanti : IsAntichain (· ⊆ ·) (({Q} : Hyp V) : Set (Finset V)) := by
    intro X hX Y hY hXY hsub
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hX hY
    exact hXY (hX.trans hY.symm)
  refine ⟨Finset.singleton_nonempty Q, ?_, ⟨Q.card, hQlt, ?_⟩, hFanti,
    (CSMin_eq Hi {Q} hanti hFanti hFH).1⟩
  · intro E hE
    rw [Finset.mem_singleton] at hE
    rw [hE]
    refine ⟨hQne, hQlt, ?_⟩
    rintro ⟨G, hG, hGQ⟩
    by_cases hGE : G = E0
    · rw [hGE] at hGQ
      have := Finset.card_le_card hGQ
      omega
    · exact hanti (Finset.mem_coe.2 hG) (Finset.mem_coe.2 hE0) hGE (hGQ.trans hQE0)
  · intro E hE
    rw [Finset.mem_singleton] at hE
    rw [hE]

/-- The two cases of one query: the new edge sets `F' = F` or `F' = {Q}` of a CS rule. -/
theorem CSStep_query (r : ℕ) (p : ℚ) (hp0 : 0 < p) (R : QueryRule V) (hR : IsCSRule r p R)
    (H₀ Hi : Hyp V) (hinv : CSInv r H₀ Hi) (S Q : Finset V) (F : Hyp V)
    (h : R S Hi = some (Q, F)) (F' : Hyp V) (hF' : F' = F ∨ F' = {Q}) :
    ∃ s, CSGood r p Hi s Q ∧ F = sLink Q Hi s ∧ F'.Nonempty ∧
      (∀ E ∈ F', E.Nonempty ∧ E.card < s ∧ ¬ InUp Hi E) ∧
      (∃ u, u < s ∧ ∀ E ∈ F', E.card = u) ∧
      IsAntichain (· ⊆ ·) (F' : Set (Finset V)) ∧
      minH (Hi ∪ F') = (Hi.filter fun G => ¬ InUp F' G) ∪ F' := by
  obtain ⟨s, hgood, hFs, -, -⟩ := (hR S Hi).2 Q F h
  refine ⟨s, hgood, hFs, ?_⟩
  rcases hF' with h1 | h1
  · rw [h1, hFs]
    exact CSStep_link r p Hi hinv.1 s Q hgood
  · rw [h1]
    exact CSStep_single r p Hi hinv.1 s Q hgood

/-- The antichain of the minimal edges of any hypergraph. -/
theorem CSStep_minH_anti (K : Hyp V) :
    IsAntichain (· ⊆ ·) ((minH K : Hyp V) : Set (Finset V)) := by
  intro X hX Y hY hne hsub
  have hXK : X ∈ K := (Finset.mem_filter.1 (Finset.mem_coe.1 hX)).1
  exact hne ((Finset.mem_filter.1 (Finset.mem_coe.1 hY)).2 X hXK hsub)

/-- One step keeps the invariant, for either choice of the new edge set. -/
theorem CSStep_next (r : ℕ) (p : ℚ) (hp0 : 0 < p) (R : QueryRule V) (hR : IsCSRule r p R)
    (H₀ Hi : Hyp V) (hinv : CSInv r H₀ Hi) (S Q : Finset V) (F : Hyp V)
    (h : R S Hi = some (Q, F)) (F' : Hyp V) (hF' : F' = F ∨ F' = {Q}) :
    CSInv r H₀ (minH (Hi ∪ F')) := by
  obtain ⟨s, hgood, -, -, hEs, -, -, -⟩ :=
    CSStep_query r p hp0 R hR H₀ Hi hinv S Q F h F' hF'
  have hsr : s ≤ r := hgood.2.1
  obtain ⟨-, hcard, hup⟩ := hinv
  unfold CSInv
  refine ⟨CSStep_minH_anti _, ?_, ?_⟩
  · intro E hE
    have hEK : E ∈ Hi ∪ F' := (Finset.mem_filter.1 hE).1
    rcases Finset.mem_union.1 hEK with hEH | hEF
    · exact hcard E hEH
    · obtain ⟨h1, h2, -⟩ := hEs E hEF
      exact ⟨h1, by omega⟩
  · intro E0 hE0
    exact QRRun_InUp_trans Hi (minH (Hi ∪ F'))
      (fun E hE => QRRun_minH_up (Hi ∪ F') E (Finset.mem_union_left _ hE)) E0 (hup E0 hE0)

/-- **Invariant of the runs of a CS rule.** -/
theorem CSStep_inv (r : ℕ) (hr : 2 ≤ r) (p : ℚ) (hp0 : 0 < p) (R : QueryRule V)
    (hR : IsCSRule r p R) (H₀ : Hyp V) (hH₀ : ∀ E ∈ H₀, E.card = r) (X : Finset V) :
    ∀ t, CSInv r H₀ (runN R H₀ X t).2 := by
  intro t
  induction t with
  | zero =>
    show CSInv r H₀ H₀
    unfold CSInv
    refine ⟨?_, ?_, ?_⟩
    · intro A hA B hB hne hsub
      have hAc := hH₀ A (Finset.mem_coe.1 hA)
      have hBc := hH₀ B (Finset.mem_coe.1 hB)
      exact hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq (hBc.trans hAc.symm)))
    · intro E hE
      have hc := hH₀ E hE
      exact ⟨Finset.card_pos.1 (by rw [hc]; omega), hc.le⟩
    · intro E hE
      exact ⟨E, hE, subset_rfl⟩
  | succ n ih =>
    rw [QRRun_succ]
    unfold runStep
    rcases hR' : R (runN R H₀ X n).1 (runN R H₀ X n).2 with _ | ⟨Q, F⟩
    · simp only
      exact ih
    · simp only
      split_ifs
      · exact CSStep_next r p hp0 R hR H₀ _ ih _ _ _ hR' _ (Or.inl rfl)
      · exact CSStep_next r p hp0 R hR H₀ _ ih _ _ _ hR' _ (Or.inr rfl)

end RingCSP.Sparse
