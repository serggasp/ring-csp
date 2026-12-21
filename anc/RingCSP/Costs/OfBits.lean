module

public import RingCSP.Costs.CostDefs

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

theorem OfBits_bits (N : ℕ) : (Nat.bits N).foldr Nat.bit 0 = N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · have hd : N.div2 < N := Nat.binaryRec_decreasing (by omega)
      have key : Nat.bits N = N.bodd :: N.div2.bits := by
        have := Nat.bits_append_bit N.div2 N.bodd (fun h0 => by
          have h1 : N = 1 := by rw [Nat.div2_val] at h0; omega
          subst h1; rfl)
        rw [Nat.bit_bodd_div2] at this
        exact this
      rw [key, List.foldr_cons, ih _ hd, Nat.bit_bodd_div2]

theorem ofBitsZ_intWord (z : ℤ) : ofBitsZ (intWord z) = z := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simp [RingCSPSpecGroup3.intWord, RingCSPSpec.natWord, ofBitsZ, OfBits_bits]
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [RingCSPSpecGroup3.intWord, RingCSPSpec.natWord, ofBitsZ]
    · simp [RingCSPSpecGroup3.intWord, RingCSPSpec.natWord, ofBitsZ, OfBits_bits, Int.natAbs_neg, hn]

end RingCSP.Costs
