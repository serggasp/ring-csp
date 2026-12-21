module

public import RingCSP.Cont.PDefs

@[expose] public section

namespace RingCSP.Cont.Pack

theorem primeAbove_prime (N : ℕ) : (primeAbove N).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (N + 1))).2

theorem lt_primeAbove (N : ℕ) : N < primeAbove N :=
  lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.find_spec (Nat.exists_infinite_primes (N + 1))).1

theorem primeAbove_le (N : ℕ) : primeAbove N ≤ 2 * N + 2 := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (N + 1) (by omega)
  have h1 : Nat.find (Nat.exists_infinite_primes (N + 1)) ≤ p :=
    Nat.find_min' (Nat.exists_infinite_primes (N + 1)) ⟨by omega, hp⟩
  unfold primeAbove
  omega

end RingCSP.Cont.Pack
