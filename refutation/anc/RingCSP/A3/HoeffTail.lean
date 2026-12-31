module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.HoeffWor

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

theorem tail_wor {ι : Type} [DecidableEq ι] (x : ι → ℝ) (R : ℝ) (hR : 0 < R)
    (hx0 : ∀ b, 0 ≤ x b) (hxR : ∀ b, x b ≤ R) (T : Finset ι) (m : ℕ) (hm : 1 ≤ m)
    (hmT : m ≤ T.card) (t : ℝ) (ht : 0 < t) :
    (((T.powersetCard m).filter
        (fun U => m * ((∑ b ∈ T, x b) / T.card) + t ≤ ∑ b ∈ U, x b)).card : ℝ) ≤
      (T.card.choose m : ℝ) * Real.exp (-(2 * t ^ 2 / (m * R ^ 2))) := by
  set μ : ℝ := (∑ b ∈ T, x b) / T.card with hμ
  set F := (T.powersetCard m).filter (fun U => m * μ + t ≤ ∑ b ∈ U, x b) with hF
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set s : ℝ := 4 * t / (m * R ^ 2) with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 : (F.card : ℝ) * Real.exp (s * t) ≤
      (T.card.choose m : ℝ) * Real.exp (m * s ^ 2 * R ^ 2 / 8) := by
    calc (F.card : ℝ) * Real.exp (s * t) = ∑ U ∈ F, Real.exp (s * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ U ∈ F, Real.exp (s * (∑ b ∈ U, x b - m * μ)) := by
          refine Finset.sum_le_sum (fun U hU => ?_)
          rw [hF, Finset.mem_filter] at hU
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hs0)
          linarith [hU.2]
      _ ≤ ∑ U ∈ T.powersetCard m, Real.exp (s * (∑ b ∈ U, x b - m * μ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => (Real.exp_pos _).le)
      _ ≤ _ := mgf_wor x R hx0 hxR s m T hmT
  have h2 : Real.exp (m * s ^ 2 * R ^ 2 / 8) =
      Real.exp (-(2 * t ^ 2 / (m * R ^ 2))) * Real.exp (s * t) := by
    rw [← Real.exp_add]
    congr 1
    rw [hs]
    field_simp
    ring
  rw [h2, ← mul_assoc] at h1
  exact le_of_mul_le_mul_right h1 (Real.exp_pos _)

end RingCSP.A3
