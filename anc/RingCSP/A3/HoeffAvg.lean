module

public import RingCSP.A3.A3Defs
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open MeasureTheory ProbabilityTheory

theorem hoeff_avg {ι : Type} (T : Finset ι) (hT : T.Nonempty) (x : ι → ℝ) (R : ℝ)
    (hx0 : ∀ b ∈ T, 0 ≤ x b) (hxR : ∀ b ∈ T, x b ≤ R) (s : ℝ) :
    ∑ b ∈ T, Real.exp (s * (x b - (∑ b' ∈ T, x b') / T.card)) ≤
      T.card * Real.exp (s ^ 2 * R ^ 2 / 8) := by
  have hc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  set μ : Measure ℝ := ((T.card : ENNReal)⁻¹) • ∑ b ∈ T, Measure.dirac (x b) with hμ
  have : IsProbabilityMeasure μ := by
    constructor
    simp [hμ]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hT.card_pos.ne') (ENNReal.natCast_ne_top _)
  have hint : ∀ f : ℝ → ℝ, ∫ y, f y ∂μ = (T.card : ℝ)⁻¹ * ∑ b ∈ T, f (x b) := by
    intro f
    rw [hμ, integral_smul_measure, integral_finsetSum_measure]
    · simp [integral_dirac, ENNReal.toReal_inv]
    · intro b _; exact integrable_dirac eNorm_lt_top
  have hb : ∀ᵐ y ∂μ, id y ∈ Set.Icc 0 R := by
    rw [hμ]
    simp
    exact fun i hi => ⟨hx0 i hi, hxR i hi⟩
  have H := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := id) aemeasurable_id hb).mgf_le s
  rw [mgf, hint, hint] at H
  have hR : ((‖R - 0‖₊ / 2) ^ 2 : NNReal) = (R ^ 2 / 4 : ℝ) := by
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, sub_zero, Real.norm_eq_abs]
    rw [div_pow, sq_abs]; norm_num
  rw [hR] at H
  simp only [id, div_eq_inv_mul] at H ⊢
  have e : 2⁻¹ * (4⁻¹ * R ^ 2 * s ^ 2) = 8⁻¹ * (s ^ 2 * R ^ 2) := by ring
  rw [e] at H
  have := mul_le_mul_of_nonneg_left H hc.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this

end RingCSP.A3
