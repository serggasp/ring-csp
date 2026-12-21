module

public import RingCSP.Cont.KRunInv
public import RingCSP.Cont.KCover
public import RingCSP.Cont.KSameRun
public import RingCSP.Cont.KCon

@[expose] public section

namespace RingCSP.Cont

open Finset

theorem container_lemma (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (hdc : DownClosed u mem)
    (hℓ : 1 ≤ ℓ) (hsmall : (famLe u ℓ mem).card < d ^ ℓ) :
    (∀ S, S ⊆ range u → mem S = true → ∃ C ∈ containers u ℓ d mem, S ⊆ C) ∧
      (containers u ℓ d mem).card < d ^ ℓ ∧
      ∀ C ∈ containers u ℓ d mem, C.card < 2 * ℓ * d ∧ C ⊆ range u := by
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; rw [zero_pow (by omega)] at hsmall; omega
    · exact h
  refine ⟨?_, ?_, ?_⟩
  · intro S hS hm
    obtain ⟨hFS, -, hFu, -, -⟩ := fgRun_inv u ℓ d mem S
    have hlt := card_fprint_lt u ℓ d mem hdc hℓ hsmall S hS hm
    refine ⟨contOf u ℓ d mem (fprint u ℓ d mem S), ?_, ?_⟩
    · unfold containers
      apply Finset.mem_image_of_mem
      unfold famLe
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hFu, Nat.le_sub_one_of_lt hlt, hdc S _ hS hFS hm⟩
    · rw [contOf_fprint]
      exact subset_contOf u ℓ d mem hdc S hS hm
  · refine lt_of_le_of_lt (Finset.card_image_le) (lt_of_le_of_lt ?_ hsmall)
    apply Finset.card_le_card
    intro T hT
    unfold famLe at hT ⊢
    simp only [Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, by omega, hT.2.2⟩
  · intro C hC
    unfold containers at hC
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hC
    unfold famLe at hX
    simp only [Finset.mem_filter, Finset.mem_powerset] at hX
    obtain ⟨hXu, -, hXm⟩ := hX
    have hF := card_fprint_lt u ℓ d mem hdc hℓ hsmall X hXu hXm
    have hA := fgRun_stop u ℓ d mem X
    obtain ⟨-, -, hFu, -, -⟩ := fgRun_inv u ℓ d mem X
    unfold fprint at hF
    unfold contOf
    refine ⟨?_, Finset.union_subset hFu (Finset.filter_subset _ _)⟩
    have := Finset.card_union_le (fgRun u ℓ d mem X).F (active u mem (fgRun u ℓ d mem X))
    have : ℓ ≤ ℓ * d := Nat.le_mul_of_pos_right ℓ hd
    have : 2 * ℓ * d = ℓ * d + ℓ * d := by ring
    omega

end RingCSP.Cont
