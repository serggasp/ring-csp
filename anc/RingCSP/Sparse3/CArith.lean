module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace RingCSP.Sparse3

theorem CArith_main (n : ℕ) (x : ℝ) (hx : 1 ≤ x) (hn : (n : ℝ) < x) :
    (((n + 1) ^ 2 : ℕ) : ℝ) ≤ 4 * (⌈x ^ 2⌉₊ : ℝ) := by
  have h0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h1 : (n : ℝ) + 1 ≤ 2 * x := by linarith
  have h2 : (((n + 1) ^ 2 : ℕ) : ℝ) = ((n : ℝ) + 1) ^ 2 := by push_cast; ring
  have h3 : ((n : ℝ) + 1) ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h4 : (2 * x) ^ 2 = 4 * x ^ 2 := by ring
  have h5 : x ^ 2 ≤ (⌈x ^ 2⌉₊ : ℝ) := Nat.le_ceil (x ^ 2)
  rw [h2]
  linarith

theorem CArith_pow (d : ℝ) (ℓ : ℕ) : d ^ (2 * ℓ) = (d ^ ℓ) ^ 2 := by
  rw [← pow_mul, mul_comm]

end RingCSP.Sparse3
