module

public import RingCSP.Group2.G2WidthSum

@[expose] public section

namespace RingCSP.Group2

open RingCSPSpec RingCSPSpecGroup2

theorem card_fullAssign_lt (S : Shape) (hS : S.Reduced) :
    Fintype.card S.FullAssign < 2 ^ (⌊S.totalWidth⌋₊ + 1) := by
  have hcard : (Fintype.card S.FullAssign : ℝ) = (2 : ℝ) ^ (varWidth S) := by
    simp only [Shape.FullAssign, Fintype.card_pi, Fintype.card_fin]
    push_cast
    have h : ∀ x : Fin S.n, ((S.dom x : ℕ) : ℝ) = (2 : ℝ) ^ (S.width x) := fun x => by
      unfold Shape.width
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast S.dom_pos x)]
    rw [varWidth, Real.rpow_sum_of_pos (by norm_num)]
    exact Finset.prod_congr rfl (fun x _ => h x)
  have hW : varWidth S ≤ S.totalWidth := varWidth_le_totalWidth S hS
  have h2 : (2 : ℝ) ^ varWidth S < (2 : ℝ) ^ ((⌊S.totalWidth⌋₊ + 1 : ℕ) : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (by push_cast; exact lt_of_le_of_lt hW (Nat.lt_floor_add_one _))
  rw [Real.rpow_natCast] at h2
  have hlt : (Fintype.card S.FullAssign : ℝ) < ((2 ^ (⌊S.totalWidth⌋₊ + 1) : ℕ) : ℝ) := by
    rw [hcard]
    exact_mod_cast h2
  exact_mod_cast hlt

theorem succ_pow_le_two_pow_clog (W s : ℕ) : (W + 1) ^ s ≤ 2 ^ (s * Nat.clog 2 (W + 1)) := by
  calc (W + 1) ^ s ≤ (2 ^ Nat.clog 2 (W + 1)) ^ s :=
        Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) s
    _ = 2 ^ (s * Nat.clog 2 (W + 1)) := by rw [← pow_mul, Nat.mul_comm]

end RingCSP.Group2
