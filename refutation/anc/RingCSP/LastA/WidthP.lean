module

public import RingCSP.SpecLastA
public import RingCSP.Rcsp.SqrtParams

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp RingCSPSpecLastA

theorem lam_prime_le (c₀ x0 j K g lam : ℕ) (W lam' : ℝ) (hK : 0 < K) (hg : 0 < g)
    (hgz : 1 / (g : ℝ) ≤ zeta j)
    (hW : W ≤ ((g : ℝ) ^ 4 / Real.sqrt 2 + (g : ℝ) ^ 3) * (lam : ℝ) +
      (g : ℝ) ^ 4 / 4 * (4 * qP c₀ x0 j * (lam : ℝ) +
        (c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ))))
    (hlam' : lam' ≤ (W + 2 * zeta j * (g : ℝ) * ((g : ℝ) ^ 3 * (lam : ℝ))) / (K : ℝ) ^ 2 + 1) :
    (K : ℝ) ^ 2 * lam' ≤
      (1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j) * (g : ℝ) ^ 4 * (lam : ℝ) +
        (c₀ : ℝ) / 4 * (g : ℝ) ^ 4 * Real.logb 2 (2 * (lam0P x0 j : ℝ)) + (K : ℝ) ^ 2 := by
  have hg' : (0:ℝ) < (g:ℝ) := by exact_mod_cast hg
  have hK' : (0:ℝ) < (K:ℝ) := by exact_mod_cast hK
  have hlam0 : (0:ℝ) ≤ (lam:ℝ) := Nat.cast_nonneg _
  have hKsq : (0:ℝ) < (K:ℝ) ^ 2 := by positivity
  -- 1 ≤ ζ g, from 1/g ≤ ζ
  have hzg : (1:ℝ) ≤ zeta j * (g:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hgz hg'.le
    rwa [one_div, inv_mul_cancel₀ hg'.ne'] at h
  -- g³ ≤ ζ g⁴
  have h1 : (g:ℝ) ^ 3 ≤ zeta j * (g:ℝ) ^ 4 := by
    calc (g:ℝ) ^ 3 = 1 * (g:ℝ) ^ 3 := by ring
      _ ≤ (zeta j * (g:ℝ)) * (g:ℝ) ^ 3 := mul_le_mul_of_nonneg_right hzg (by positivity)
      _ = zeta j * (g:ℝ) ^ 4 := by ring
  have h2 : (g:ℝ) ^ 3 * (lam:ℝ) ≤ zeta j * (g:ℝ) ^ 4 * (lam:ℝ) :=
    mul_le_mul_of_nonneg_right h1 hlam0
  -- clear the division in hlam'
  have h3 : (K:ℝ) ^ 2 * lam' ≤ (K:ℝ) ^ 2 *
      ((W + 2 * zeta j * (g:ℝ) * ((g:ℝ) ^ 3 * (lam:ℝ))) / (K:ℝ) ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left hlam' hKsq.le
  have h4 : (K:ℝ) ^ 2 * ((W + 2 * zeta j * (g:ℝ) * ((g:ℝ) ^ 3 * (lam:ℝ))) / (K:ℝ) ^ 2 + 1)
      = W + 2 * zeta j * (g:ℝ) * ((g:ℝ) ^ 3 * (lam:ℝ)) + (K:ℝ) ^ 2 := by
    field_simp
  have h5 : (K:ℝ) ^ 2 * lam' ≤ W + 2 * zeta j * (g:ℝ) * ((g:ℝ) ^ 3 * (lam:ℝ)) + (K:ℝ) ^ 2 := by
    linarith
  have hD : 0 ≤ zeta j * (g:ℝ) ^ 4 * (lam:ℝ) - (g:ℝ) ^ 3 * (lam:ℝ) := sub_nonneg.mpr h2
  have e : (1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j) * (g:ℝ) ^ 4 * (lam:ℝ) +
        (c₀:ℝ) / 4 * (g:ℝ) ^ 4 * Real.logb 2 (2 * (lam0P x0 j : ℝ)) + (K:ℝ) ^ 2 =
      ((g:ℝ) ^ 4 / Real.sqrt 2 + (g:ℝ) ^ 3) * (lam:ℝ) +
        (g:ℝ) ^ 4 / 4 * (4 * qP c₀ x0 j * (lam:ℝ) +
          (c₀:ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ))) +
        2 * zeta j * (g:ℝ) * ((g:ℝ) ^ 3 * (lam:ℝ)) + (K:ℝ) ^ 2 +
        (zeta j * (g:ℝ) ^ 4 * (lam:ℝ) - (g:ℝ) ^ 3 * (lam:ℝ)) := by
    ring
  rw [e]
  linarith [h5, hW, hD]

end RingCSP.LastA
