module

public import RingCSP.SpecSteps

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps

theorem strunc_eq_sfull {n ℓ : ℕ} {R : Type} [CommRing R] (Φ : Finset (Clause n))
    (D : Fin ℓ → Finset (Clause n)) (f : Asg n → R) (ρ : ℕ) (hρ : ∑ j, (D j).card ≤ ρ) :
    Strunc Φ D f ρ = Sfull Φ D f := by
  -- `2 α_m = (-2)^m + [m = 0]`
  have FILE_alpha : ∀ m : ℕ, 2 * alphaC m = (-2) ^ m + (if m = 0 then 1 else 0) := by
    intro m
    rcases m with _ | m
    · simp [alphaC]
    · have h1 : (-2 : ℤ) ^ (m + 1) = (-1) ^ (m + 1) * 2 ^ (m + 1) := by
        rw [← mul_pow]; norm_num
      simp only [alphaC, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, h1]
      rw [pow_succ (2 : ℤ) m]
      ring
  -- `Σ_{S ⊆ A} α_{|S|} = [|A| even]`
  have FILE_sum : ∀ (α : Type) (A : Finset α),
      ∑ S ∈ A.powerset, alphaC S.card = if Even A.card then 1 else 0 := by
    intro α A
    rw [Finset.sum_powerset_apply_card]
    have hB : ∑ m ∈ range (A.card + 1), ((A.card.choose m : ℤ) * (if m = 0 then 1 else 0)) = 1 := by
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      simp
    have hC : ∑ m ∈ range (A.card + 1), (A.card.choose m : ℤ) * (-2) ^ m = (-1) ^ A.card := by
      have hA := add_pow (-2 : ℤ) 1 A.card
      simp only [one_pow, mul_one] at hA
      rw [show (-2 : ℤ) + 1 = -1 by norm_num] at hA
      rw [hA]
      exact Finset.sum_congr rfl (fun m _ => by ring)
    have h2 : 2 * ∑ m ∈ range (A.card + 1), A.card.choose m • alphaC m = 1 + (-1) ^ A.card := by
      rw [Finset.mul_sum]
      have hterm : ∀ m ∈ range (A.card + 1), 2 * (A.card.choose m • alphaC m)
          = (A.card.choose m : ℤ) * (-2) ^ m + (A.card.choose m : ℤ) * (if m = 0 then 1 else 0) := by
        intro m _
        rw [nsmul_eq_mul]
        linear_combination (A.card.choose m : ℤ) * FILE_alpha m
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hB, hC]
      ring
    rcases Nat.even_or_odd A.card with he | ho
    · rw [he.neg_one_pow] at h2
      rw [if_pos he]
      linarith
    · rw [ho.neg_one_pow] at h2
      rw [if_neg (Nat.not_even_iff_odd.mpr ho)]
      linarith
  unfold Strunc Sfull
  refine Finset.sum_congr rfl (fun φ _ => ?_)
  congr 1
  have hle : ∀ P ∈ Fintype.piFinset (fun j => (D j ∩ violSet Φ φ).powerset),
      ∑ j, (P j).card ≤ ρ := by
    intro P hP
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hρ
    have hPj := Fintype.mem_piFinset.mp hP j
    rw [Finset.mem_powerset] at hPj
    exact Finset.card_le_card (hPj.trans Finset.inter_subset_left)
  rw [Finset.sum_congr rfl (g := fun P => ((∏ j, alphaC (P j).card : ℤ) : R))
    (fun P hP => if_pos (hle P hP))]
  have hprod : ∑ P ∈ Fintype.piFinset (fun j => (D j ∩ violSet Φ φ).powerset),
      ∏ j, alphaC (P j).card = ∏ j, ∑ S ∈ (D j ∩ violSet Φ φ).powerset, alphaC S.card :=
    (Finset.prod_univ_sum (fun j => (D j ∩ violSet Φ φ).powerset) (fun _ S => alphaC S.card)).symm
  rw [← Int.cast_sum, hprod, Int.cast_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [FILE_sum (Clause n) (D j ∩ violSet Φ φ)]
  split_ifs <;> simp

end RingCSP.Steps
