module

public import RingCSP.Unif.PcCHch
public import RingCSP.Rcsp.PcA4Rank
public import RingCSP.Rcsp.PartHRU

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

/-- **PC18.** Partitions of weights `≤ 4h + 1`. -/
theorem partsL_length_le : ∃ c : ℕ, ∀ lam : ℕ, 1 ≤ lam → ∀ E ≤ 4 * hch lam + 1,
    (partsL E).length ≤ 2 ^ (c * lam) := by
  obtain ⟨Ch, hCh⟩ := hch_le
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈4 * (Real.pi * ((4 * Ch + 1 : ℕ) : ℝ))⌉₊ := ⟨_, rfl⟩
  refine ⟨c, fun lam hl E hE => ?_⟩
  have hsq : 1 ≤ (lam + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hN : E ≤ (4 * Ch + 1) * (lam + 1) ^ 2 := by
    have := hCh lam hl
    nlinarith
  have hmono := RingCSP.Rcsp.pcount_monotone hN
  rw [length_partsL]
  refine le_trans hmono ?_
  have hpos : (0 : ℝ) < (RingCSP.Rcsp.pcount ((4 * Ch + 1) * (lam + 1) ^ 2) : ℝ) := by
    have := RingCSP.Rcsp.one_le_pcount ((4 * Ch + 1) * (lam + 1) ^ 2)
    exact_mod_cast (lt_of_lt_of_le one_pos this)
  have hlog := RingCSP.Rcsp.hr_upper ((4 * Ch + 1) * (lam + 1) ^ 2)
  have hK1 : (1 : ℝ) ≤ ((4 * Ch + 1 : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ 4 * Ch + 1 := by omega
    exact_mod_cast this
  have hsqrt : Real.sqrt (2 * (((4 * Ch + 1) * (lam + 1) ^ 2 : ℕ) : ℝ) / 3)
      ≤ ((4 * Ch + 1 : ℕ) : ℝ) * ((lam : ℝ) + 1) := by
    have h1 : 2 * (((4 * Ch + 1) * (lam + 1) ^ 2 : ℕ) : ℝ) / 3
        ≤ (((4 * Ch + 1 : ℕ) : ℝ) * ((lam : ℝ) + 1)) ^ 2 := by
      have hNc : (((4 * Ch + 1) * (lam + 1) ^ 2 : ℕ) : ℝ)
          = ((4 * Ch + 1 : ℕ) : ℝ) * ((lam : ℝ) + 1) ^ 2 := by push_cast; ring
      rw [hNc]
      have hl2 : (0 : ℝ) ≤ ((lam : ℝ) + 1) ^ 2 := sq_nonneg _
      have hK0 : (0 : ℝ) ≤ ((4 * Ch + 1 : ℕ) : ℝ) := by linarith
      have hK23 : (0 : ℝ) ≤ ((4 * Ch + 1 : ℕ) : ℝ) - 2 / 3 := by linarith
      nlinarith [mul_nonneg (mul_nonneg hK0 hl2) hK23]
    calc Real.sqrt (2 * (((4 * Ch + 1) * (lam + 1) ^ 2 : ℕ) : ℝ) / 3)
        ≤ Real.sqrt ((((4 * Ch + 1 : ℕ) : ℝ) * ((lam : ℝ) + 1)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = ((4 * Ch + 1 : ℕ) : ℝ) * ((lam : ℝ) + 1) := Real.sqrt_sq (by positivity)
  have hlogle : Real.log (RingCSP.Rcsp.pcount ((4 * Ch + 1) * (lam + 1) ^ 2) : ℝ)
      ≤ Real.pi * (((4 * Ch + 1 : ℕ) : ℝ) * ((lam : ℝ) + 1)) :=
    le_trans hlog (mul_le_mul_of_nonneg_left hsqrt Real.pi_pos.le)
  have hexp := (Real.log_le_iff_le_exp hpos).1 hlogle
  have hc4 : 4 * (Real.pi * ((4 * Ch + 1 : ℕ) : ℝ)) ≤ (c : ℝ) := by
    rw [hc]; exact Nat.le_ceil _
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hlam : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hl
  have hlam0 : (0 : ℝ) ≤ (lam : ℝ) := by linarith
  have hA0 : (0 : ℝ) ≤ Real.pi * ((4 * Ch + 1 : ℕ) : ℝ) := by positivity
  have hA0' : (0 : ℝ) ≤ Real.pi * ((4 * Ch + 1 : ℕ) : ℝ) * (lam : ℝ) := by positivity
  have hcl : (4 * (Real.pi * ((4 * Ch + 1 : ℕ) : ℝ))) * (lam : ℝ) ≤ (c : ℝ) * (lam : ℝ) :=
    mul_le_mul_of_nonneg_right hc4 hlam0
  have hcl2 : (0.69 : ℝ) * ((c : ℝ) * (lam : ℝ)) ≤ Real.log 2 * ((c : ℝ) * (lam : ℝ)) :=
    mul_le_mul_of_nonneg_right hlog2 (by positivity)
  have hcast : (((c * lam : ℕ)) : ℝ) = (c : ℝ) * (lam : ℝ) := by push_cast; ring
  have hA : Real.pi * (((4 * Ch + 1 : ℕ) : ℝ) * ((lam : ℝ) + 1))
      ≤ Real.log 2 * (((c * lam : ℕ)) : ℝ) := by
    rw [hcast]
    nlinarith [mul_nonneg hA0 (sub_nonneg.2 hlam), hA0']
  have h2 : (((2 ^ (c * lam) : ℕ)) : ℝ)
      = Real.exp (Real.log 2 * (((c * lam : ℕ)) : ℝ)) := by
    rw [show Real.log 2 * (((c * lam : ℕ)) : ℝ) = (((c * lam : ℕ)) : ℝ) * Real.log 2 by ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    push_cast
    ring
  have hfin : ((RingCSP.Rcsp.pcount ((4 * Ch + 1) * (lam + 1) ^ 2) : ℕ) : ℝ)
      ≤ (((2 ^ (c * lam) : ℕ)) : ℝ) := by
    rw [h2]
    exact hexp.trans (Real.exp_le_exp.2 hA)
  exact_mod_cast hfin

/-- **PC18.** `h = O(λ²)`. -/
theorem hchC_le : ∃ c : ℕ, ∀ lam : ℕ, 1 ≤ lam → hchC lam ≤ c * lam ^ 2 := by
  obtain ⟨Ch, hCh⟩ := hch_le
  refine ⟨4 * Ch, fun lam hl => ?_⟩
  rw [hchC_eq]
  have h1 := hCh lam hl
  have h2 : (lam + 1) ^ 2 ≤ 4 * lam ^ 2 := by nlinarith
  calc hch lam ≤ Ch * (lam + 1) ^ 2 := h1
    _ ≤ Ch * (4 * lam ^ 2) := Nat.mul_le_mul_left _ h2
    _ = 4 * Ch * lam ^ 2 := by ring

end RingCSP.Unif
