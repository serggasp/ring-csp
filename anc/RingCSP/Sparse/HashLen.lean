module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem HashLen_spec (n : ℕ) : n + 1 ≤ leastPrimeAbove n ∧ (leastPrimeAbove n).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (n + 1))

theorem HashLen_min (n p : ℕ) (hp : p.Prime) (hnp : n < p) : leastPrimeAbove n ≤ p :=
  Nat.find_min' _ ⟨by omega, hp⟩

theorem HashLen_prime (n : ℕ) (hn : 1 ≤ n) :
    (leastPrimeAbove n).Prime ∧ n < leastPrimeAbove n ∧ leastPrimeAbove n ≤ 2 * n := by
  obtain ⟨p, hp, hnp, hpp⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hspec := HashLen_spec n
  exact ⟨hspec.2, by omega, le_trans (HashLen_min n p hp hnp) hpp⟩

theorem HashLen_mem (n : ℕ) (h : ℕ × ℕ) :
    h ∈ hashList n ↔ 1 ≤ h.1 ∧ h.1 < leastPrimeAbove n ∧ h.2 < leastPrimeAbove n := by
  have hP := (HashLen_spec n).1
  obtain ⟨θ, θ'⟩ := h
  simp only [hashList, List.mem_flatMap, List.mem_range'_1, List.mem_map, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, b, hb, rfl, rfl⟩
    exact ⟨ha1, by omega, hb⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨θ, ⟨h1, by omega⟩, θ', h3, rfl, rfl⟩

theorem HashLen_nodup (n : ℕ) : (hashList n).Nodup := by
  unfold hashList
  rw [List.nodup_flatMap]
  refine ⟨fun θ _ => ?_, ?_⟩
  · exact (List.nodup_range).map fun a b hab => congrArg Prod.snd hab
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range' (s := 1) (n := leastPrimeAbove n - 1))
    intro a b _ _ hab x hxa hxb
    simp only [List.mem_map] at hxa hxb
    obtain ⟨c, _, rfl⟩ := hxa
    obtain ⟨d, _, hd⟩ := hxb
    exact hab (congrArg Prod.fst hd.symm)

theorem HashLen_length (n : ℕ) :
    (hashList n).length = (leastPrimeAbove n - 1) * leastPrimeAbove n := by
  unfold hashList
  simp [List.length_flatMap, List.map_const', List.sum_replicate, List.length_range']

theorem HashLen_lt (n : ℕ) (hn : 1 ≤ n) : (hashList n).length < 4 * n ^ 2 := by
  rw [HashLen_length]
  obtain ⟨_, _, h2⟩ := HashLen_prime n hn
  obtain ⟨m, hm⟩ : ∃ m, leastPrimeAbove n = m + 1 := ⟨leastPrimeAbove n - 1, by omega⟩
  rw [hm] at h2 ⊢
  simp only [Nat.add_sub_cancel]
  nlinarith

end RingCSP.Sparse
