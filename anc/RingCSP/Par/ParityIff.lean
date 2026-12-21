module

public import RingCSP.Par.CdsCount
public import RingCSP.Par.CvcStCount

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

theorem ccount_eq_one_iff {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (hX : X.Nonempty) : ccount G X = 1 ↔ (G.induce (X : Set (Fin n))).Connected := by
  unfold ccount
  exact SimpleGraph.card_connectedComponent_eq_one_iff

theorem ccount_pos {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) (hX : X.Nonempty) :
    0 < ccount G X := by
  obtain ⟨x, hx⟩ := hX
  have : Nonempty (G.induce (X : Set (Fin n))).ConnectedComponent :=
    ⟨(G.induce (X : Set (Fin n))).connectedComponentMk ⟨x, hx⟩⟩
  unfold ccount
  exact Nat.card_pos

theorem odd_extCount_iff {n : ℕ} (G : SimpleGraph (Fin n)) (p : ConnProb n) (r : Fin n)
    (X : Finset (Fin n)) :
    Odd ((kForm G r p).extCount X) ↔ r ∈ X ∧ IsSolution G p X := by
  classical
  have odd_two_pow : ∀ k : ℕ, Odd (2 ^ k) ↔ k = 0 := by
    intro k
    rw [← Nat.not_even_iff_odd, Nat.even_pow]
    simp
  cases p with
  | cds =>
    rw [extCount_cds]
    by_cases hr : r ∈ X
    · have hne : X.Nonempty := ⟨r, hr⟩
      have hne' : X ≠ ∅ := hne.ne_empty
      have hc := ccount_pos G X hne
      have hU : undom G X = 0 ↔ ∀ v, Dominated G X v := by
        unfold undom
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        simp
      have hC : ccount G X - 1 = 0 ↔ (G.induce (X : Set (Fin n))).Connected := by
        rw [← ccount_eq_one_iff G X hne]
        constructor <;> intro h <;> omega
      rw [if_pos hr, ← pow_add, odd_two_pow, Nat.add_eq_zero_iff, hU, hC]
      simp only [IsSolution, ConnOn, hne', false_or, hr, true_and, Dominated]
      exact and_comm
    · rw [if_neg hr]
      exact ⟨fun h0 => absurd h0 (by decide), fun h' => absurd h'.1 hr⟩
  | cvc =>
    rw [extCount_cvc]
    by_cases h : r ∈ X ∧ ∀ u v, G.Adj u v → u ∈ X ∨ v ∈ X
    · have hne : X.Nonempty := ⟨r, h.1⟩
      have hne' : X ≠ ∅ := hne.ne_empty
      have hc := ccount_pos G X hne
      have hC : ccount G X - 1 = 0 ↔ (G.induce (X : Set (Fin n))).Connected := by
        rw [← ccount_eq_one_iff G X hne]
        constructor <;> intro h <;> omega
      rw [if_pos h, odd_two_pow, hC]
      simp only [IsSolution, ConnOn, hne', false_or]
      exact ⟨fun hc' => ⟨h.1, hc', h.2⟩, fun h' => h'.2.1⟩
    · rw [if_neg h]
      exact ⟨fun h0 => absurd h0 (by decide), fun h' => absurd ⟨h'.1, (show ConnOn G X ∧ _ from h'.2).2⟩ h⟩
  | steiner R =>
    rw [extCount_steiner]
    by_cases h : r ∈ X ∧ R ⊆ X
    · have hne : X.Nonempty := ⟨r, h.1⟩
      have hne' : X ≠ ∅ := hne.ne_empty
      have hc := ccount_pos G X hne
      have hC : ccount G X - 1 = 0 ↔ (G.induce (X : Set (Fin n))).Connected := by
        rw [← ccount_eq_one_iff G X hne]
        constructor <;> intro h <;> omega
      rw [if_pos h, odd_two_pow, hC]
      simp only [IsSolution, ConnOn, hne', false_or]
      exact ⟨fun hc' => ⟨h.1, hc', h.2⟩, fun h' => h'.2.1⟩
    · rw [if_neg h]
      exact ⟨fun h0 => absurd h0 (by decide), fun h' => absurd ⟨h'.1, (show ConnOn G X ∧ _ from h'.2).2⟩ h⟩

end RingCSP.Par
