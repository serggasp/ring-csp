module

public import RingCSP.Sparse.FPTri

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem lem_first_pieces : LemFirstPieces := by
  intro P K F _ _ _ _ _ _ M hM
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset (WithTop P),
      s = (univ.filter fun c : K => ∃ i, M i c = 1).image
        fun c => (univ.filter fun i => M i c = 1).min := ⟨_, rfl⟩
  rw [← hs]
  have hmem : ∀ x ∈ s, ∃ c : K, (∃ i, M i c = 1) ∧
      (univ.filter fun i => M i c = 1).min = x := by
    intro x hx
    rw [hs, Finset.mem_image] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    rw [Finset.mem_filter] at hc
    exact ⟨c, hc.2, rfl⟩
  obtain ⟨e, hemem, hstrict⟩ : ∃ e : Fin s.card → WithTop P,
      (∀ j, e j ∈ s) ∧ StrictMono e :=
    ⟨s.orderEmbOfFin rfl, fun j => Finset.orderEmbOfFin_mem s rfl j,
      (s.orderEmbOfFin rfl).strictMono⟩
  have hkc : ∀ j : Fin s.card, ∃ c : K, (∃ i, M i c = 1) ∧
      (univ.filter fun i => M i c = 1).min = e j := by
    intro j
    exact hmem (e j) (hemem j)
  choose kc hkc_ex hkc_min using hkc
  have hne : ∀ j : Fin s.card,
      (univ.filter fun i => M i (kc j) = 1).min ≠ ⊤ := by
    intro j hj
    obtain ⟨i, hi⟩ := hkc_ex j
    have hi' : i ∈ univ.filter fun i => M i (kc j) = 1 :=
      Finset.mem_filter.mpr ⟨mem_univ _, hi⟩
    have hle := Finset.min_le hi'
    rw [hj] at hle
    exact absurd hle (by simp)
  have hrp : ∀ j : Fin s.card, ∃ p : P, ((p : P) : WithTop P) = e j ∧ M p (kc j) = 1 := by
    intro j
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (hne j)
    have hamem := Finset.mem_of_min (ha.symm)
    exact ⟨a, ha.trans (hkc_min j), (Finset.mem_filter.mp hamem).2⟩
  choose rp hrpe hrp1 using hrp
  have hlow : ∀ i j : Fin s.card, i < j → M (rp i) (kc j) = 0 := by
    intro i j hij
    rcases hM (rp i) (kc j) with h | h
    · exact h
    · exfalso
      have hle : (univ.filter fun x => M x (kc j) = 1).min ≤ ((rp i : P) : WithTop P) :=
        Finset.min_le (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
      rw [hkc_min j, hrpe i] at hle
      exact absurd (hstrict hij) (not_lt.mpr hle)
  exact FPTri_le_rank M s.card rp kc hrp1 hlow

end RingCSP.Sparse
