module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace RingCSP.Rcsp

private lemma chernoff_S07_coord_sum (K : ℕ) (A : Fin K) (c : ℝ) :
    ∑ a : Fin K, Real.exp (if a = A then c else 0) = (K : ℝ) - 1 + Real.exp c := by
  have h : ∀ a : Fin K, Real.exp (if a = A then c else 0)
      = 1 + (if a = A then Real.exp c - 1 else 0) := by
    intro a
    split_ifs <;> simp
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul, mul_one]
  ring

private lemma chernoff_S07_coord_bound (K : ℕ) (hK : 1 ≤ K) (y : ℝ) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1 / 2) :
    (K : ℝ) - 1 + Real.exp y ≤ (K : ℝ) * Real.exp ((y + y ^ 2) / K) := by
  have hKpos : (0 : ℝ) < K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have habs : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith
  have h1 : Real.exp y ≤ 1 + y + y ^ 2 := by
    have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
    linarith
  have h2 : 1 + (y + y ^ 2) / K ≤ Real.exp ((y + y ^ 2) / K) := by
    linarith [Real.add_one_le_exp ((y + y ^ 2) / K)]
  have h3 : (K : ℝ) * (1 + (y + y ^ 2) / K) = K + (y + y ^ 2) := by
    field_simp
  calc (K : ℝ) - 1 + Real.exp y ≤ K + (y + y ^ 2) := by linarith
    _ = (K : ℝ) * (1 + (y + y ^ 2) / K) := h3.symm
    _ ≤ (K : ℝ) * Real.exp ((y + y ^ 2) / K) := mul_le_mul_of_nonneg_left h2 hKpos.le

theorem chernoff_count {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) (hK : 1 ≤ K) (A : Fin K)
    (x : ι → ℝ) (hx0 : ∀ b, 0 ≤ x b) (ρ : ℝ) (hρ : 0 < ρ) (hxρ : ∀ b, x b ≤ ρ) (μ' t : ℝ)
    (ht : 0 < t) (htμ : t ≤ μ') (hμ : (∑ b, x b) / K ≤ μ') :
    (((Finset.univ : Finset (ι → Fin K)).filter fun χ =>
        (∑ b, x b) / K + t ≤ ∑ b, if χ b = A then x b else 0).card : ℝ) ≤
      (K : ℝ) ^ Fintype.card ι * Real.exp (-(t ^ 2 / (4 * ρ * μ'))) := by
  have hKpos : (0 : ℝ) < K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hμ'pos : 0 < μ' := lt_of_lt_of_le ht htμ
  have hρne : ρ ≠ 0 := hρ.ne'
  have hμne : μ' ≠ 0 := hμ'pos.ne'
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = t / (2 * ρ * μ') := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact div_pos ht (mul_pos (mul_pos two_pos hρ) hμ'pos)
  have hsρ : s * ρ ≤ 1 / 2 := by
    rw [hs, div_mul_eq_mul_div, div_le_iff₀ (mul_pos (mul_pos two_pos hρ) hμ'pos)]
    nlinarith [mul_le_mul_of_nonneg_left htμ hρ.le]
  have hy : ∀ b, 0 ≤ s * x b ∧ s * x b ≤ 1 / 2 := by
    intro b
    refine ⟨mul_nonneg hs0.le (hx0 b), ?_⟩
    exact le_trans (mul_le_mul_of_nonneg_left (hxρ b) hs0.le) hsρ
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = (∑ b, x b) / K := ⟨_, rfl⟩
  have hμs : (∑ b, x b) / K = μ := hμdef.symm
  -- moment generating function over all maps
  have hmgf : ∑ χ : ι → Fin K, Real.exp (s * ∑ b, (if χ b = A then x b else 0))
      = ∏ b, ∑ a : Fin K, Real.exp (s * (if a = A then x b else 0)) := by
    rw [Fintype.prod_sum (fun b (a : Fin K) => Real.exp (s * (if a = A then x b else 0)))]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [Finset.mul_sum, Real.exp_sum]
  have hbound : ∑ χ : ι → Fin K, Real.exp (s * ∑ b, (if χ b = A then x b else 0))
      ≤ (K : ℝ) ^ Fintype.card ι * Real.exp (s * μ + s ^ 2 * ρ * μ) := by
    have hexp : ∑ b, (s * x b + (s * x b) ^ 2) / K ≤ s * μ + s ^ 2 * ρ * μ := by
      have hpt : ∀ b ∈ (Finset.univ : Finset ι),
          (s * x b + (s * x b) ^ 2) / K ≤ (s * x b + s ^ 2 * ρ * x b) / K := by
        intro b _
        refine div_le_div_of_nonneg_right ?_ hKpos.le
        have hsq : (s * x b) ^ 2 ≤ s ^ 2 * ρ * x b := by
          have h1 : x b * x b ≤ ρ * x b := mul_le_mul_of_nonneg_right (hxρ b) (hx0 b)
          have h2 : s ^ 2 * (x b * x b) ≤ s ^ 2 * (ρ * x b) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
          nlinarith [h2]
        linarith [hsq]
      calc ∑ b, (s * x b + (s * x b) ^ 2) / K
          ≤ ∑ b, (s * x b + s ^ 2 * ρ * x b) / K := Finset.sum_le_sum hpt
        _ = (∑ b, (s * x b + s ^ 2 * ρ * x b)) / K := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
        _ = s * μ + s ^ 2 * ρ * μ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hμs]
          ring
    calc ∑ χ : ι → Fin K, Real.exp (s * ∑ b, (if χ b = A then x b else 0))
        = ∏ b, ∑ a : Fin K, Real.exp (s * (if a = A then x b else 0)) := hmgf
      _ ≤ ∏ b, ((K : ℝ) * Real.exp ((s * x b + (s * x b) ^ 2) / K)) := by
          refine Finset.prod_le_prod₀ (fun b _ => Finset.sum_nonneg (fun a _ => (Real.exp_pos _).le))
            (fun b _ => ?_)
          simp only [mul_ite, mul_zero]
          rw [chernoff_S07_coord_sum K A (s * x b)]
          exact chernoff_S07_coord_bound K hK (s * x b) (hy b).1 (hy b).2
      _ = (K : ℝ) ^ Fintype.card ι * Real.exp (∑ b, (s * x b + (s * x b) ^ 2) / K) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Real.exp_sum]
      _ ≤ (K : ℝ) ^ Fintype.card ι * Real.exp (s * μ + s ^ 2 * ρ * μ) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
  rw [hμs]
  -- Markov by counting
  have hE : 0 < Real.exp (s * (μ + t)) := Real.exp_pos _
  set T := (Finset.univ : Finset (ι → Fin K)).filter fun χ =>
    μ + t ≤ ∑ b, if χ b = A then x b else 0 with hTdef
  have h1 : (T.card : ℝ) * Real.exp (s * (μ + t))
      ≤ ∑ χ ∈ T, Real.exp (s * ∑ b, (if χ b = A then x b else 0)) := by
    calc (T.card : ℝ) * Real.exp (s * (μ + t)) = ∑ χ ∈ T, Real.exp (s * (μ + t)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ χ ∈ T, Real.exp (s * ∑ b, (if χ b = A then x b else 0)) := by
          apply Finset.sum_le_sum
          intro χ hχ
          have hχ' : μ + t ≤ ∑ b, (if χ b = A then x b else 0) :=
            (Finset.mem_filter.mp hχ).2
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hχ' hs0.le)
  have h2 : ∑ χ ∈ T, Real.exp (s * ∑ b, (if χ b = A then x b else 0))
      ≤ ∑ χ : ι → Fin K, Real.exp (s * ∑ b, (if χ b = A then x b else 0)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => (Real.exp_pos _).le)
  have hfin : (T.card : ℝ) * Real.exp (s * (μ + t))
      ≤ (K : ℝ) ^ Fintype.card ι * Real.exp (s * μ + s ^ 2 * ρ * μ) :=
    le_trans h1 (le_trans h2 hbound)
  have hexp_split : Real.exp (s * μ + s ^ 2 * ρ * μ)
      ≤ Real.exp (s * (μ + t)) * Real.exp (-(t ^ 2 / (4 * ρ * μ'))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hμle : μ ≤ μ' := by rw [hμdef]; exact hμ
    have hkey : s ^ 2 * ρ * μ' - s * t = -(t ^ 2 / (4 * ρ * μ')) := by
      rw [hs]
      field_simp
      ring
    have hmono : s ^ 2 * ρ * μ ≤ s ^ 2 * ρ * μ' :=
      mul_le_mul_of_nonneg_left hμle (mul_nonneg (sq_nonneg s) hρ.le)
    have e : s * (μ + t) = s * μ + s * t := by ring
    rw [e]
    linarith
  have hfinal : (T.card : ℝ) * Real.exp (s * (μ + t))
      ≤ ((K : ℝ) ^ Fintype.card ι * Real.exp (-(t ^ 2 / (4 * ρ * μ')))) *
        Real.exp (s * (μ + t)) := by
    calc (T.card : ℝ) * Real.exp (s * (μ + t))
        ≤ (K : ℝ) ^ Fintype.card ι * Real.exp (s * μ + s ^ 2 * ρ * μ) := hfin
      _ ≤ (K : ℝ) ^ Fintype.card ι *
            (Real.exp (s * (μ + t)) * Real.exp (-(t ^ 2 / (4 * ρ * μ')))) :=
          mul_le_mul_of_nonneg_left hexp_split (by positivity)
      _ = ((K : ℝ) ^ Fintype.card ι * Real.exp (-(t ^ 2 / (4 * ρ * μ')))) *
            Real.exp (s * (μ + t)) := by ring
  exact le_of_mul_le_mul_right hfinal hE

end RingCSP.Rcsp
