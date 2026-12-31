module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem HashRes_count (P N r : ℕ) (hN : 1 ≤ N) (hr : r < P) :
    ((range P).filter fun r' => r' ≠ r ∧ r' % N = r % N).card * N ≤ P - 1 := by
  classical
  -- the numbers `< P` with the residue of `r`, including `r` itself
  set S := (range P).filter fun r' => r' % N = r % N with hS
  have hrS : r ∈ S := by
    rw [hS, mem_filter, mem_range]
    exact ⟨hr, rfl⟩
  have hF : (range P).filter (fun r' => r' ≠ r ∧ r' % N = r % N) = S.erase r := by
    ext x
    simp only [hS, mem_filter, mem_erase, mem_range]
    tauto
  -- `r' ↦ r' / N` is injective on `S`, with values below `(P - 1) / N + 1`
  have hcard : S.card ≤ (P - 1) / N + 1 := by
    have h := Finset.card_le_card_of_injOn (s := S) (t := range ((P - 1) / N + 1))
      (fun r' => r' / N) ?_ ?_
    · simpa using h
    · intro x hx
      rw [Finset.mem_coe, hS, mem_filter, mem_range] at hx
      have hx' : x ≤ P - 1 := by omega
      have := Nat.div_le_div_right (c := N) hx'
      rw [Finset.mem_coe, mem_range]
      show x / N < (P - 1) / N + 1
      omega
    · intro x hx y hy hxy
      rw [Finset.mem_coe, hS, mem_filter] at hx hy
      have hxy' : x / N = y / N := hxy
      have hmod : x % N = y % N := by rw [hx.2, hy.2]
      have h1 := Nat.div_add_mod x N
      have h2 := Nat.div_add_mod y N
      rw [hxy', hmod] at h1
      omega
  rw [hF, card_erase_of_mem hrS]
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨r, hrS⟩
  have h1 : S.card - 1 ≤ (P - 1) / N := by omega
  have h2 : (S.card - 1) * N ≤ (P - 1) / N * N := Nat.mul_le_mul_right N h1
  exact le_trans h2 (Nat.div_mul_le_self (P - 1) N)

end RingCSP.Sparse
