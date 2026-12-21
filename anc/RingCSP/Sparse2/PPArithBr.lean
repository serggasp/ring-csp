module

public import RingCSP.Sparse2.PPDefs

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem PPArithBr_eq (C n d ρ : ℕ) :
    ((n : ℝ) + 2) ^ (C * (1 + Nat.log 2 ρ)) * (2 : ℝ) ^ (C * d * ρ) =
      (2 : ℝ) ^ ((C : ℝ) * (d * ρ + (1 + Nat.log 2 ρ) * Real.logb 2 ((n : ℝ) + 2))) := by
  have hx0 : (0:ℝ) < (n:ℝ) + 2 := by positivity
  have h2 : (0:ℝ) < 2 := by norm_num
  have key : ∀ k : ℕ, ((n:ℝ) + 2) ^ k = (2:ℝ) ^ ((k:ℝ) * Real.logb 2 ((n:ℝ) + 2)) := by
    intro k
    rw [mul_comm ((k:ℝ)), Real.rpow_mul h2.le, Real.rpow_logb h2 (by norm_num) hx0,
      Real.rpow_natCast]
  have h3 : (2:ℝ) ^ (C * d * ρ) = (2:ℝ) ^ (((C * d * ρ : ℕ)) : ℝ) :=
    (Real.rpow_natCast 2 _).symm
  rw [key, h3, ← Real.rpow_add h2]
  congr 1
  push_cast
  ring

theorem PPArithBr_le (c₀ : ℝ) (hc₀ : 0 < c₀) (C : ℕ) : ∃ c : ℕ, ∀ n d ρ : ℕ,
    (⌈(2 : ℝ) ^ (c₀ * ((C : ℝ) * (d * ρ + (1 + Nat.log 2 ρ) * Real.logb 2 ((n : ℝ) + 2))))⌉₊ : ℝ) ≤
      c * ((n : ℝ) + 2) ^ (c * (1 + Nat.log 2 ρ)) * (2 : ℝ) ^ (c * d * ρ) := by
  refine ⟨2 * ⌈c₀ * (C : ℝ)⌉₊ + 2, fun n d ρ => ?_⟩
  have hKge : c₀ * (C : ℝ) ≤ ((⌈c₀ * (C : ℝ)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  generalize ⌈c₀ * (C : ℝ)⌉₊ = K at hKge ⊢
  have hx1 : (1:ℝ) ≤ (n:ℝ) + 2 := by
    have : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    linarith
  have hx0 : (0:ℝ) < (n:ℝ) + 2 := by linarith
  have hlog : 0 ≤ Real.logb 2 ((n:ℝ) + 2) := Real.logb_nonneg (by norm_num) hx1
  have hdρ : (0:ℝ) ≤ (d:ℝ) * (ρ:ℝ) := by positivity
  have hL : (0:ℝ) ≤ 1 + (Nat.log 2 ρ : ℝ) := by positivity
  have h2 : (0:ℝ) < 2 := by norm_num
  have hC : (0:ℝ) ≤ (C:ℝ) := Nat.cast_nonneg C
  have hK0 : (0:ℝ) ≤ (K:ℝ) := Nat.cast_nonneg K
  have hc2 : (2:ℝ) ≤ ((2 * K + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hEnn : 0 ≤ c₀ * ((C:ℝ) * ((d:ℝ) * (ρ:ℝ) + (1 + (Nat.log 2 ρ : ℝ)) * Real.logb 2 ((n:ℝ) + 2))) :=
    mul_nonneg hc₀.le (mul_nonneg hC (add_nonneg hdρ (mul_nonneg hL hlog)))
  have key2 : ∀ r : ℝ, (2:ℝ) ^ (r * Real.logb 2 ((n:ℝ) + 2)) = ((n:ℝ) + 2) ^ r := by
    intro r
    rw [mul_comm, Real.rpow_mul h2.le, Real.rpow_logb h2 (by norm_num) hx0]
  have hpow : (2:ℝ) ^ (c₀ * ((C:ℝ) * ((d:ℝ) * (ρ:ℝ) + (1 + (Nat.log 2 ρ : ℝ)) * Real.logb 2 ((n:ℝ) + 2))))
      = (2:ℝ) ^ (c₀ * C * ((d:ℝ) * (ρ:ℝ))) * ((n:ℝ) + 2) ^ (c₀ * C * (1 + (Nat.log 2 ρ : ℝ))) := by
    have hsplit : c₀ * ((C:ℝ) * ((d:ℝ) * (ρ:ℝ) + (1 + (Nat.log 2 ρ : ℝ)) * Real.logb 2 ((n:ℝ) + 2)))
        = c₀ * C * ((d:ℝ) * (ρ:ℝ)) + (c₀ * C * (1 + (Nat.log 2 ρ : ℝ))) * Real.logb 2 ((n:ℝ) + 2) := by
      ring
    rw [hsplit, Real.rpow_add h2, key2]
  have hA : (2:ℝ) ^ (c₀ * C * ((d:ℝ) * (ρ:ℝ))) ≤ (2:ℝ) ^ ((2 * K + 2) * d * ρ) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have := mul_le_mul_of_nonneg_right hKge hdρ
    nlinarith
  have hB : ((n:ℝ) + 2) ^ (c₀ * C * (1 + (Nat.log 2 ρ : ℝ))) ≤ ((n:ℝ) + 2) ^ ((2 * K + 2) * (1 + Nat.log 2 ρ)) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    push_cast
    have := mul_le_mul_of_nonneg_right hKge hL
    nlinarith
  rw [hpow]
  have hAB1 : (1:ℝ) ≤ (2:ℝ) ^ (c₀ * C * ((d:ℝ) * (ρ:ℝ))) * ((n:ℝ) + 2) ^ (c₀ * C * (1 + (Nat.log 2 ρ : ℝ))) := by
    rw [← hpow]
    exact Real.one_le_rpow (by norm_num) hEnn
  have hAB0 : (0:ℝ) ≤ (2:ℝ) ^ (c₀ * C * ((d:ℝ) * (ρ:ℝ))) * ((n:ℝ) + 2) ^ (c₀ * C * (1 + (Nat.log 2 ρ : ℝ))) := by
    positivity
  have hceil : ((⌈(2:ℝ) ^ (c₀ * C * ((d:ℝ) * (ρ:ℝ))) * ((n:ℝ) + 2) ^ (c₀ * C * (1 + (Nat.log 2 ρ : ℝ)))⌉₊ : ℕ) : ℝ)
      ≤ (2:ℝ) ^ (c₀ * C * ((d:ℝ) * (ρ:ℝ))) * ((n:ℝ) + 2) ^ (c₀ * C * (1 + (Nat.log 2 ρ : ℝ))) + 1 :=
    (Nat.ceil_lt_add_one hAB0).le
  have hmul : (2:ℝ) ^ (c₀ * C * ((d:ℝ) * (ρ:ℝ))) * ((n:ℝ) + 2) ^ (c₀ * C * (1 + (Nat.log 2 ρ : ℝ)))
      ≤ (2:ℝ) ^ ((2 * K + 2) * d * ρ) * ((n:ℝ) + 2) ^ ((2 * K + 2) * (1 + Nat.log 2 ρ)) :=
    mul_le_mul hA hB (by positivity) (by positivity)
  have hfin0 : (0:ℝ) ≤ (2:ℝ) ^ ((2 * K + 2) * d * ρ) * ((n:ℝ) + 2) ^ ((2 * K + 2) * (1 + Nat.log 2 ρ)) := by
    positivity
  nlinarith [mul_nonneg (sub_nonneg.2 hc2) hfin0]

end RingCSP.Sparse2
