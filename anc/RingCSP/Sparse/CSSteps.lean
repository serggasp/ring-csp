module

public import RingCSP.Sparse.CSStep

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The sets of size `< r` are counted by `Σ_{j<r} C(|V|, j)`. -/
theorem CSSteps_count (r : ℕ) :
    (univ.filter fun F : Finset V => F.card < r).card =
      ∑ j ∈ range r, (Fintype.card V).choose j := by
  have h : (univ.filter fun F : Finset V => F.card < r) =
      (range r).biUnion (fun j => powersetCard j (univ : Finset V)) := by
    ext F
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard,
      subset_univ]
    constructor
    · intro hF
      exact ⟨F.card, hF, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact hj
  rw [h, card_biUnion]
  · simp [card_powersetCard]
  · intro i _ j _ hij
    show Disjoint (powersetCard i (univ : Finset V)) (powersetCard j (univ : Finset V))
    rw [Finset.disjoint_left]
    intro F hi hj
    rw [mem_powersetCard] at hi hj
    exact hij (hi.2.symm.trans hj.2)

/-- The potential: the sets of size `< r` in the up-set of `H`. -/
def CSSteps_pot (r : ℕ) (H : Hyp V) : Finset (Finset V) :=
  univ.filter fun F : Finset V => F.card < r ∧ InUp H F

theorem CSSteps_pot_mono (r : ℕ) (H K : Hyp V) (hHK : ∀ E ∈ H, InUp K E) :
    CSSteps_pot r H ⊆ CSSteps_pot r K := by
  intro F hF
  unfold CSSteps_pot at hF ⊢
  rw [mem_filter] at hF ⊢
  exact ⟨mem_univ _, hF.2.1, QRRun_InUp_trans H K hHK F hF.2.2⟩

/-- A non-stopped step strictly enlarges the potential. -/
theorem CSSteps_grow (r : ℕ) (hr : 2 ≤ r) (p : ℚ) (hp0 : 0 < p) (R : QueryRule V)
    (hR : IsCSRule r p R) (H₀ : Hyp V) (hH₀ : ∀ E ∈ H₀, E.card = r) (X : Finset V) (t : ℕ)
    (Q : Finset V) (F : Hyp V)
    (h : R (runN R H₀ X t).1 (runN R H₀ X t).2 = some (Q, F)) :
    CSSteps_pot r (runN R H₀ X t).2 ⊂ CSSteps_pot r (runN R H₀ X (t + 1)).2 := by
  have hinv := CSStep_inv r hr p hp0 R hR H₀ hH₀ X t
  have hsucc : runN R H₀ X (t + 1) = runStep R X (runN R H₀ X t) := QRRun_succ R H₀ X t
  have key : ∃ F' : Hyp V, (F' = F ∨ F' = {Q}) ∧
      (runN R H₀ X (t + 1)).2 = minH ((runN R H₀ X t).2 ∪ F') := by
    rw [hsucc]
    by_cases hQ : Q ⊆ X
    · refine ⟨F, Or.inl rfl, ?_⟩
      simp only [runStep, h, hQ, ↓reduceIte]
    · refine ⟨{Q}, Or.inr rfl, ?_⟩
      simp only [runStep, h, hQ, ↓reduceIte]
  obtain ⟨F', hF', hnext⟩ := key
  obtain ⟨s, hgood, -, hFne, hsmall, -, -, -⟩ :=
    CSStep_query r p hp0 R hR H₀ (runN R H₀ X t).2 hinv (runN R H₀ X t).1 Q F h F' hF'
  obtain ⟨E, hEF'⟩ := hFne
  obtain ⟨-, hElt, hEnot⟩ := hsmall E hEF'
  have hsr : s ≤ r := hgood.2.1
  have hsub : CSSteps_pot r (runN R H₀ X t).2 ⊆ CSSteps_pot r (runN R H₀ X (t + 1)).2 :=
    CSSteps_pot_mono r _ _ (fun E' hE' => QRRun_up R H₀ X t (t + 1) (Nat.le_succ t) E' hE')
  have hmem : E ∈ CSSteps_pot r (runN R H₀ X (t + 1)).2 := by
    unfold CSSteps_pot
    rw [mem_filter, hnext]
    exact ⟨mem_univ _, lt_of_lt_of_le hElt hsr, QRRun_minH_up _ E (mem_union_right _ hEF')⟩
  have hnot : E ∉ CSSteps_pot r (runN R H₀ X t).2 := by
    unfold CSSteps_pot
    rw [mem_filter]
    rintro ⟨-, -, hin⟩
    exact hEnot hin
  exact (ssubset_iff_of_subset hsub).2 ⟨E, hmem, hnot⟩

theorem CSSteps_stop (r : ℕ) (hr : 2 ≤ r) (p : ℚ) (hp0 : 0 < p) (R : QueryRule V)
    (hR : IsCSRule r p R) (H₀ : Hyp V) (hH₀ : ∀ E ∈ H₀, E.card = r) :
    StopsWithin R H₀ (∑ j ∈ range r, (Fintype.card V).choose j) := by
  intro X
  set T := ∑ j ∈ range r, (Fintype.card V).choose j with hT
  by_contra hne
  -- every step before `T` is a non-stopped step
  have hsome : ∀ t, t < T → ∃ Q F, R (runN R H₀ X t).1 (runN R H₀ X t).2 = some (Q, F) := by
    intro t ht
    by_contra hno
    have hno' : ∀ Q F, R (runN R H₀ X t).1 (runN R H₀ X t).2 ≠ some (Q, F) :=
      fun Q F hc => hno ⟨Q, F, hc⟩
    have hnone : R (runN R H₀ X t).1 (runN R H₀ X t).2 = none := by
      rcases hc : R (runN R H₀ X t).1 (runN R H₀ X t).2 with _ | ⟨Q, F⟩
      · rfl
      · exact absurd hc (hno' Q F)
    apply hne
    rw [QRRun_stop R H₀ X t hnone T ht.le]
    exact hnone
  have hgrow : ∀ t, t ≤ T → t ≤ (CSSteps_pot r (runN R H₀ X t).2).card := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      obtain ⟨Q, F, hQF⟩ := hsome n (by omega)
      have h1 := ih (by omega)
      have hss := CSSteps_grow r hr p hp0 R hR H₀ hH₀ X n Q F hQF
      have := Finset.card_lt_card hss
      omega
  have hT1 := hgrow T le_rfl
  have hinv := CSStep_inv r hr p hp0 R hR H₀ hH₀ X T
  have hsub : CSSteps_pot r (runN R H₀ X T).2 ⊆
      (univ.filter fun F : Finset V => F.card < r).erase ∅ := by
    intro F hF
    unfold CSSteps_pot at hF
    rw [mem_filter] at hF
    rw [mem_erase]
    refine ⟨?_, mem_filter.2 ⟨mem_univ _, hF.2.1⟩⟩
    rintro rfl
    obtain ⟨E, hE, hEsub⟩ := hF.2.2
    have hE0 : E = ∅ := Finset.subset_empty.1 hEsub
    have hEne := (hinv.2.1 E hE).1
    rw [hE0] at hEne
    exact Finset.not_nonempty_empty hEne
  have hcardM : (univ.filter fun F : Finset V => F.card < r).card = T := CSSteps_count r
  have hmem0 : (∅ : Finset V) ∈ (univ.filter fun F : Finset V => F.card < r) :=
    mem_filter.2 ⟨mem_univ _, by rw [card_empty]; omega⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem0, hcardM] at hle
  have hTpos : 0 < T := by
    rw [← hcardM]
    exact Finset.card_pos.2 ⟨∅, hmem0⟩
  omega

end RingCSP.Sparse
