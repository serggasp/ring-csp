module

public import RingCSP.RA.RADefs

@[expose] public section

namespace RingCSP.RA

private theorem Post_cons (b : Bool) (l : List Bool) :
    postRA (b :: l) = if postRA l = [] ∧ b = false then [] else b :: postRA l := by
  unfold postRA
  rw [List.reverse_cons, List.dropWhile_append]
  by_cases h : (List.dropWhile (fun b => !b) l.reverse) = []
  · rw [h]; cases b <;> simp
  · have h' : (List.dropWhile (fun b => !b) l.reverse).isEmpty = false := by
      simpa using h
    rw [h']; simp [h]

private theorem Post_bits_cons (N : ℕ) (h0 : N ≠ 0) :
    N.bits = N.testBit 0 :: (N / 2).bits := by
  have hN : Nat.bit (N.testBit 0) (N / 2) = N := by
    have := Nat.bit_testBit_zero_shiftRight_one N
    rwa [Nat.shiftRight_one] at this
  conv_lhs => rw [← hN]
  apply Nat.bits_append_bit
  intro hz
  rw [Nat.testBit_zero]
  simp; omega

private theorem Post_aux (n : ℕ) : ∀ N : ℕ, N < 2 ^ (n + 1) →
    postRA (SatK.binary n N) = Nat.bits N := by
  induction n with
  | zero =>
    intro N h
    have : N = 0 ∨ N = 1 := by omega
    rcases this with rfl | rfl <;> decide
  | succ n ih =>
    intro N h
    have hb : SatK.binary (n + 1) N = N.testBit 0 :: SatK.binary n (N / 2) := by
      unfold SatK.binary
      rw [List.range_succ_eq_map]
      simp [List.map_map, Function.comp_def, Nat.testBit_succ]
    have h2 : N / 2 < 2 ^ (n + 1) := by
      rw [Nat.pow_succ] at h; omega
    rw [hb, Post_cons, ih _ h2]
    by_cases h0 : N = 0
    · subst h0; simp
    · rw [Post_bits_cons N h0]
      have : ¬ ((N / 2).bits = [] ∧ N.testBit 0 = false) := by
        rintro ⟨h1, h3⟩
        by_cases h4 : N / 2 = 0
        · rw [Nat.testBit_zero] at h3; simp at h3; omega
        · rw [Post_bits_cons _ h4] at h1; simp at h1
      simp only [this, ite_false]

theorem postRA_binary (n N : ℕ) (h : N < 2 ^ (n + 1)) :
    postRA (SatK.binary n N) = RingCSPSpec.natWord N := by
  exact Post_aux n N h

end RingCSP.RA
