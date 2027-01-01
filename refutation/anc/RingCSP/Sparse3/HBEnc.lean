module

public import RingCSP.Sparse3.HBSet
public import RingCSP.Sparse3.HSpec

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

section Gen

variable {W : Type} [Fintype W] [DecidableEq W]

theorem HBEnc_pw (num : W → ℕ) (S : Finset W) : (encG num S).Pairwise (· < ·) := by
  unfold encG
  exact (Finset.sortedLT_sort _).pairwise

theorem HBEnc_mem (num : W → ℕ) (S : Finset W) (n : ℕ) : n ∈ encG num S ↔ ∃ w ∈ S, num w = n := by
  unfold encG
  rw [Finset.mem_sort, Finset.mem_image]

theorem HBEnc_length (num : W → ℕ) (hnum : Function.Injective num) (S : Finset W) :
    (encG num S).length = S.card := by
  unfold encG
  rw [Finset.length_sort, Finset.card_image_of_injective _ hnum]

theorem HBEnc_memw (num : W → ℕ) (hnum : Function.Injective num) (S : Finset W) (w : W) :
    num w ∈ encG num S ↔ w ∈ S := by
  rw [HBEnc_mem]
  constructor
  · rintro ⟨w', hw', he⟩
    rw [hnum he] at hw'
    exact hw'
  · intro hw
    exact ⟨w, hw, rfl⟩

theorem HBEnc_inj (num : W → ℕ) (hnum : Function.Injective num) (S T : Finset W) :
    encG num S = encG num T ↔ S = T := by
  constructor
  · intro h
    ext w
    rw [← HBEnc_memw num hnum S, ← HBEnc_memw num hnum T, h]
  · rintro rfl
    rfl

theorem HBEnc_decG (num : W → ℕ) (hnum : Function.Injective num) (S : Finset W) :
    decG num (encG num S) = S := by
  unfold decG
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact HBEnc_memw num hnum S w

theorem HBEnc_encDec (num : W → ℕ) (hnum : Function.Injective num) (l : List ℕ)
    (hl : l.Pairwise (· < ·)) (hr : ∀ n ∈ l, ∃ w, num w = n) : encG num (decG num l) = l := by
  refine (HBSet_ext _ _ (HBEnc_pw num _) hl).2 ?_
  have hT : (encG num (decG num l)).toFinset = (decG num l).image num := by
    unfold encG
    rw [Finset.sort_toFinset]
  rw [hT]
  ext n
  simp only [Finset.mem_image, List.mem_toFinset, decG, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hn
    obtain ⟨w, rfl⟩ := hr n hn
    exact ⟨w, hn, rfl⟩

end Gen

theorem HBEnc_vnum_inj (N k : ℕ) : Function.Injective (vnum N k) := by
  rintro (a | a) (b | b) h
  · have h' : (a : ℕ) = b := h
    exact congrArg Sum.inl (Fin.ext h')
  · exfalso
    have h' : (a : ℕ) = N + b := h
    have := a.isLt
    omega
  · exfalso
    have h' : N + (a : ℕ) = b := h
    have := b.isLt
    omega
  · have h' : N + (a : ℕ) = N + (b : ℕ) := h
    exact congrArg Sum.inr (Fin.ext (by omega))

/-- Version 1 (2026-12-20): `1 ≤ k` added; version 0 was false for `k = 0`, `N = 1`. -/
theorem HBEnc_vnum_lt (N k : ℕ) (hk : 1 ≤ k) (w : VP (Fin N) k) : vnum N k w < N + k - 1 := by
  rcases w with v | i
  · have := v.isLt; simp only [vnum, Sum.elim_inl]; omega
  · have := i.isLt; simp only [vnum, Sum.elim_inr]; omega

theorem HBEnc_vnum_surj (N k n : ℕ) (h : n < N + k - 1) : ∃ w : VP (Fin N) k, vnum N k w = n := by
  by_cases hn : n < N
  · exact ⟨Sum.inl ⟨n, hn⟩, rfl⟩
  · refine ⟨Sum.inr ⟨n - N, by omega⟩, ?_⟩
    show N + (n - N) = n
    omega

theorem HBEnc_left (N k : ℕ) (S : Finset (VP (Fin N) k)) :
    (encG (vnum N k) S).filter (fun v => decide (v < N)) = encG (fun v : Fin N => v.val) S.toLeft := by
  refine (HBSet_ext _ _ ((HBEnc_pw _ _).filter _) (HBEnc_pw _ _)).2 ?_
  ext n
  rw [List.mem_toFinset, List.mem_toFinset, List.mem_filter, HBEnc_mem, HBEnc_mem]
  constructor
  · rintro ⟨⟨w, hw, hwn⟩, hlt⟩
    cases w with
    | inl v =>
      refine ⟨v, Finset.mem_toLeft.mpr hw, ?_⟩
      have hwn' : (v : ℕ) = n := hwn
      exact hwn'
    | inr i =>
      exfalso
      have hwn' : N + (i : ℕ) = n := hwn
      have hlt' : n < N := by simpa using hlt
      omega
  · rintro ⟨v, hv, hvn⟩
    subst hvn
    refine ⟨⟨Sum.inl v, Finset.mem_toLeft.mp hv, rfl⟩, ?_⟩
    simpa using v.isLt

theorem HBEnc_hgOf (N k : ℕ) (H : List (List ℕ)) (hH : HsWF N k H) :
    (∀ E ∈ hgOf N H, E.Nonempty ∧ E.card ≤ hsK N k) ∧
    ∀ E, E ∈ hgOf N H ↔ ∃ e ∈ H, E = decG (fun v : Fin N => v.val) e := by
  constructor
  · intro E hE
    simp only [hgOf, List.mem_toFinset, List.mem_map] at hE
    obtain ⟨e, he, rfl⟩ := hE
    obtain ⟨hne, hcard, hlt⟩ := hH e he
    cases e with
    | nil => exact absurd rfl hne
    | cons a t =>
      have ha : a < N := hlt a (by simp)
      constructor
      · exact ⟨⟨a, ha⟩, by simp [decG]⟩
      · have hk : (decG (fun v : Fin N => v.val) (a :: t)).card ≤ k := by
          refine le_trans (Finset.card_le_card_of_injOn (fun w : Fin N => (w : ℕ)) ?_ ?_) hcard
          · intro w hw
            simp only [decG, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
            simpa using hw
          · intro x _ y _ hxy
            exact Fin.ext hxy
        have hN : (decG (fun v : Fin N => v.val) (a :: t)).card ≤ N := by
          have := Finset.card_le_univ (decG (fun v : Fin N => v.val) (a :: t))
          simpa using this
        unfold hsK
        exact le_max_of_le_right (le_min hk hN)
  · intro E
    simp only [hgOf, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, he, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, he, rfl⟩

end RingCSP.Sparse3
