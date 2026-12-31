module

public import Mathlib

@[expose] public section

namespace RingCSP.RA

theorem final_arith (C₀ q e t A : ℕ) (R E : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R)
    (ht : (t : ℝ) ≤ A * (2 : ℝ) ^ R) (hE : 2 * q * R ≤ E) :
    C₀ * (q * (t + 8 * e + 1) ^ q + 8 * e + 1) ^ 2 ≤
      C₀ * (q + 1) ^ 2 * (2 * A) ^ (2 * q) * ⌈(2 : ℝ) ^ E⌉₊ * (8 * e + 1) ^ (2 * q + 2) := by
  -- Step 1: ℕ bound on the inner sum
  have hle : t + 8 * e + 1 ≤ (t + 1) * (8 * e + 1) := by
    nlinarith [Nat.zero_le (t * e)]
  have hP : 1 ≤ (t + 1) ^ q := Nat.one_le_pow _ _ (Nat.succ_pos t)
  have hM : 1 ≤ 8 * e + 1 := by omega
  have h1 : (t + 8 * e + 1) ^ q ≤ (t + 1) ^ q * (8 * e + 1) ^ (q + 1) := by
    calc (t + 8 * e + 1) ^ q ≤ ((t + 1) * (8 * e + 1)) ^ q := Nat.pow_le_pow_left hle q
      _ = (t + 1) ^ q * (8 * e + 1) ^ q := mul_pow _ _ _
      _ ≤ (t + 1) ^ q * (8 * e + 1) ^ (q + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (by omega))
  have h2 : 8 * e + 1 ≤ (t + 1) ^ q * (8 * e + 1) ^ (q + 1) := by
    calc 8 * e + 1 ≤ (8 * e + 1) ^ (q + 1) := Nat.le_self_pow (by omega) _
      _ ≤ (t + 1) ^ q * (8 * e + 1) ^ (q + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hX : q * (t + 8 * e + 1) ^ q + (8 * e + 1) ≤
      (q + 1) * (t + 1) ^ q * (8 * e + 1) ^ (q + 1) := by
    calc q * (t + 8 * e + 1) ^ q + (8 * e + 1)
        ≤ q * ((t + 1) ^ q * (8 * e + 1) ^ (q + 1)) + (t + 1) ^ q * (8 * e + 1) ^ (q + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2
      _ = (q + 1) * (t + 1) ^ q * (8 * e + 1) ^ (q + 1) := by ring
  -- Step 2: real bound on (t+1)^(2q)
  have hR1 : (1 : ℝ) ≤ (2 : ℝ) ^ R := Real.one_le_rpow (by norm_num) hR
  have hA' : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hAR : (1 : ℝ) ≤ (A : ℝ) * (2 : ℝ) ^ R := by nlinarith
  have hT : (t : ℝ) + 1 ≤ (2 * (A : ℝ)) * (2 : ℝ) ^ R := by linarith
  have hpow : ((t : ℝ) + 1) ^ (2 * q) ≤ ((2 * (A : ℝ)) * (2 : ℝ) ^ R) ^ (2 * q) := by
    gcongr
  have hR2 : ((2 : ℝ) ^ R) ^ (2 * q) ≤ (2 : ℝ) ^ E := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hE2 : (2 : ℝ) ^ E ≤ (⌈(2 : ℝ) ^ E⌉₊ : ℝ) := Nat.le_ceil _
  have hreal : ((t : ℝ) + 1) ^ (2 * q) ≤
      (2 * (A : ℝ)) ^ (2 * q) * (⌈(2 : ℝ) ^ E⌉₊ : ℝ) := by
    calc ((t : ℝ) + 1) ^ (2 * q) ≤ ((2 * (A : ℝ)) * (2 : ℝ) ^ R) ^ (2 * q) := hpow
      _ = (2 * (A : ℝ)) ^ (2 * q) * ((2 : ℝ) ^ R) ^ (2 * q) := mul_pow _ _ _
      _ ≤ (2 * (A : ℝ)) ^ (2 * q) * (2 : ℝ) ^ E :=
          mul_le_mul_of_nonneg_left hR2 (by positivity)
      _ ≤ (2 * (A : ℝ)) ^ (2 * q) * (⌈(2 : ℝ) ^ E⌉₊ : ℝ) :=
          mul_le_mul_of_nonneg_left hE2 (by positivity)
  have hNat : (t + 1) ^ (2 * q) ≤ (2 * A) ^ (2 * q) * ⌈(2 : ℝ) ^ E⌉₊ := by
    exact_mod_cast hreal
  -- Step 3: square and combine
  have hsq : (q * (t + 8 * e + 1) ^ q + (8 * e + 1)) ^ 2 ≤
      (q + 1) ^ 2 * ((2 * A) ^ (2 * q) * ⌈(2 : ℝ) ^ E⌉₊) * (8 * e + 1) ^ (2 * q + 2) := by
    calc (q * (t + 8 * e + 1) ^ q + (8 * e + 1)) ^ 2
        ≤ ((q + 1) * (t + 1) ^ q * (8 * e + 1) ^ (q + 1)) ^ 2 := Nat.pow_le_pow_left hX 2
      _ = (q + 1) ^ 2 * (t + 1) ^ (2 * q) * (8 * e + 1) ^ (2 * q + 2) := by ring
      _ ≤ (q + 1) ^ 2 * ((2 * A) ^ (2 * q) * ⌈(2 : ℝ) ^ E⌉₊) * (8 * e + 1) ^ (2 * q + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hNat)
  calc C₀ * (q * (t + 8 * e + 1) ^ q + 8 * e + 1) ^ 2
      ≤ C₀ * ((q + 1) ^ 2 * ((2 * A) ^ (2 * q) * ⌈(2 : ℝ) ^ E⌉₊) * (8 * e + 1) ^ (2 * q + 2)) :=
        Nat.mul_le_mul_left _ hsq
    _ = C₀ * (q + 1) ^ 2 * (2 * A) ^ (2 * q) * ⌈(2 : ℝ) ^ E⌉₊ * (8 * e + 1) ^ (2 * q + 2) := by
        ring

theorem exp_le (q C k m : ℕ) :
    2 * q * ((2 * C : ℝ) * k * m / Real.sqrt (Real.logb 2 (2 + m))) ≤
      ((4 * (q + 1) * (C + 1) : ℕ) : ℝ) * k * m / Real.sqrt (Real.logb 2 (2 + m)) := by
  have hs : 0 ≤ Real.sqrt (Real.logb 2 (2 + m)) := Real.sqrt_nonneg _
  have hkm : (0 : ℝ) ≤ (k : ℝ) * (m : ℝ) := by positivity
  have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hC : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have h1 : (2 * (q : ℝ)) * (2 * (C : ℝ)) ≤ ((4 * (q + 1) * (C + 1) : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have h2 : (2 * (q : ℝ)) * (2 * (C : ℝ)) * ((k : ℝ) * (m : ℝ)) ≤
      ((4 * (q + 1) * (C + 1) : ℕ) : ℝ) * ((k : ℝ) * (m : ℝ)) :=
    mul_le_mul_of_nonneg_right h1 hkm
  have h3 : (2 * (q : ℝ)) * (2 * (C : ℝ)) * ((k : ℝ) * (m : ℝ)) / Real.sqrt (Real.logb 2 (2 + m))
      ≤ ((4 * (q + 1) * (C + 1) : ℕ) : ℝ) * ((k : ℝ) * (m : ℝ)) /
        Real.sqrt (Real.logb 2 (2 + m)) := by
    gcongr
  calc 2 * (q : ℝ) * ((2 * (C : ℝ)) * (k : ℝ) * (m : ℝ) / Real.sqrt (Real.logb 2 (2 + m)))
      = (2 * (q : ℝ)) * (2 * (C : ℝ)) * ((k : ℝ) * (m : ℝ)) / Real.sqrt (Real.logb 2 (2 + m)) := by
        ring
    _ ≤ ((4 * (q + 1) * (C + 1) : ℕ) : ℝ) * ((k : ℝ) * (m : ℝ)) /
        Real.sqrt (Real.logb 2 (2 + m)) := h3
    _ = ((4 * (q + 1) * (C + 1) : ℕ) : ℝ) * (k : ℝ) * (m : ℝ) /
        Real.sqrt (Real.logb 2 (2 + m)) := by ring

theorem rate_nonneg (C k m : ℕ) :
    0 ≤ (2 * C : ℝ) * k * m / Real.sqrt (Real.logb 2 (2 + m)) := by
  positivity

end RingCSP.RA
