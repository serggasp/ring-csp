module

public import RingCSP.SpecLastA
public import RingCSP.Rcsp.SqrtParams

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp RingCSPSpecLastA

theorem params_a (x0 : ℕ) (hx : 18 ≤ x0) (j : ℕ) :
    Khat x0 j = 2 ^ kk x0 j ∧ x0 * 2 ^ j ≤ kk x0 j ∧ kk x0 j ≤ (3 * x0 + 6) * 2 ^ j ∧
      Khat x0 j < Khat x0 (j + 1) ∧ Khat x0 (j + 1) ≤ Khat x0 j ^ 10 := by
  have hk : kk x0 (j + 1) = 2 * (3 * j + x0 + kk x0 j) := by
    simp only [kk]; ring
  have hlow := kk_lower x0 j
  refine ⟨Khat_eq x0 j, hlow, kk_upper x0 j, ?_, ?_⟩
  · simp only [Khat_eq]
    apply Nat.pow_lt_pow_right (by norm_num)
    omega
  · simp only [Khat_eq]
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by norm_num)
    have := kk_succ_le x0 j (by omega)
    omega

end RingCSP.LastA
