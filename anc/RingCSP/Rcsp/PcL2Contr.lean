module

public import RingCSP.Rcsp.PiecesDefs

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

theorem lcontr (n ν k : ℕ) (hn : 1 ≤ n) (hν : 1 ≤ ν) (hk : 1 ≤ k) :
    (k : ℚ) * ((-1 : ℚ) ^ (n - 1) * ((k + n - 1).choose (n - 1) : ℚ)) *
        ((k - 1).choose (ν - 1) : ℚ) =
      Gam n ν * ((k + n - 1).choose (n + ν - 1) : ℚ) := by
  rcases lt_or_ge k ν with hkν | hkν
  · have h1 : (k - 1).choose (ν - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (k + n - 1).choose (n + ν - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h2]
    simp
  · have e1 : k + n - 1 - (n - 1) = k := by omega
    have e2 : k - 1 - (ν - 1) = k - ν := by omega
    have e3 : k + n - 1 - (n + ν - 1) = k - ν := by omega
    rw [Nat.cast_choose ℚ (show n - 1 ≤ k + n - 1 by omega),
      Nat.cast_choose ℚ (show ν - 1 ≤ k - 1 by omega),
      Nat.cast_choose ℚ (show n + ν - 1 ≤ k + n - 1 by omega), e1, e2, e3]
    have hkfQ : ((k).factorial : ℚ) = k * ((k - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred (show k ≠ 0 by omega)).symm
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have nz : ∀ m : ℕ, ((m).factorial : ℚ) ≠ 0 := fun m =>
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    unfold Gam
    rw [hkfQ]
    field_simp

theorem Gam_symm (n ν : ℕ) (hn : 1 ≤ n) (hν : 1 ≤ ν) :
    Gam n ν = (-1 : ℚ) ^ (n + ν) * Gam ν n := by
  have key : (-1 : ℚ) ^ (n + ν) * (-1 : ℚ) ^ (ν - 1) = (-1 : ℚ) ^ (n - 1) := by
    rw [← pow_add, show n + ν + (ν - 1) = (n - 1) + 2 * ν by omega, pow_add, pow_mul]
    norm_num
  unfold Gam
  rw [show ν + n - 1 = n + ν - 1 by omega]
  have h2 : (-1 : ℚ) ^ (n + ν) * ((-1 : ℚ) ^ (ν - 1) * ((n + ν - 1).factorial : ℚ) /
      (((ν - 1).factorial : ℚ) * ((n - 1).factorial : ℚ))) =
      ((-1 : ℚ) ^ (n + ν) * (-1 : ℚ) ^ (ν - 1)) * ((n + ν - 1).factorial : ℚ) /
      (((ν - 1).factorial : ℚ) * ((n - 1).factorial : ℚ)) := by ring
  rw [h2, key]
  ring

end RingCSP.Rcsp.Pc
