module

public import RingCSP.Group2.G2Width

@[expose] public section

namespace RingCSP.Group2

open RingCSPSpec RingCSPSpecGroup2

variable (S : Shape)

/-- `L = Σ_x width x · #{c | x ∈ scope c}`. -/
theorem totalWidth_eq_sum_count :
    S.totalWidth =
      ∑ x, S.width x * ((Finset.univ.filter (fun c : Fin S.m => x ∈ S.scope c)).card : ℝ) := by
  unfold Shape.totalWidth Shape.cwidth
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

theorem varWidth_le_totalWidth (hS : S.Reduced) : varWidth S ≤ S.totalWidth := by
  rw [totalWidth_eq_sum_count, varWidth]
  refine Finset.sum_le_sum fun x _ => ?_
  obtain ⟨c, hc⟩ := hS.2.2.2 x
  have hpos : 0 < (Finset.univ.filter (fun c : Fin S.m => x ∈ S.scope c)).card :=
    Finset.card_pos.mpr ⟨c, by simp [hc]⟩
  have h1 : (1 : ℝ) ≤ ((Finset.univ.filter (fun c : Fin S.m => x ∈ S.scope c)).card : ℝ) := by
    exact_mod_cast hpos
  calc S.width x = S.width x * 1 := (mul_one _).symm
    _ ≤ S.width x * ((Finset.univ.filter (fun c : Fin S.m => x ∈ S.scope c)).card : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (width_nonneg S x)

theorem totalWidth_eq_two_mul_varWidth (h : ReadTwice S) : S.totalWidth = 2 * varWidth S := by
  rw [totalWidth_eq_sum_count, varWidth, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h x]
  push_cast
  ring

end RingCSP.Group2
