module

public import RingCSP.TspRand.RDefs

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

/-- **S07.** -/
theorem rN_rate (K : ℝ) (hK : 2 ≤ K) (c₀ : ℝ) (hc₀ : 0 < c₀) : ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ n : ℕ, 2 ≤ n →
      c₀ * Real.sqrt 2 * 3 * (K * n * (Real.logb 2 (Real.logb 2 (n + 4)) + 1)) /
          Real.sqrt ((1 / 4) * Real.logb 2 (K * n * (Real.logb 2 (Real.logb 2 (n + 4)) + 1))) ≤
        c₁ * RingCSPSpecTspRand.trRate n := by
  refine ⟨8 * c₀ * Real.sqrt 2 * 3 * K, ?_, ?_⟩
  · have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hK0 : (0 : ℝ) < K := by linarith
    positivity
  intro n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  -- ℓ = log₂(n+4) ≥ 2 and L = log₂ ℓ ≥ 1
  have h4' : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  have hℓ2 : Real.logb 2 4 ≤ Real.logb 2 ((n : ℝ) + 4) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hℓ2' : (2 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 4) := by linarith
  have hL1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hℓ2'
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  have hℓpos : (0 : ℝ) < Real.logb 2 ((n : ℝ) + 4) := by linarith
  -- log₂(n+4) ≤ 3 log₂ n, from n + 4 ≤ n³
  have hsq4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hcube : (n : ℝ) + 4 ≤ (n : ℝ) ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hsq4 hn0.le
    nlinarith
  have hn3 : Real.logb 2 ((n : ℝ) + 4) ≤ 3 * Real.logb 2 (n : ℝ) := by
    have h1 : Real.logb 2 ((n : ℝ) + 4) ≤ Real.logb 2 ((n : ℝ) ^ 3) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) hcube
    have h2 : Real.logb 2 ((n : ℝ) ^ 3) = 3 * Real.logb 2 (n : ℝ) := by
      rw [Real.logb_pow]; push_cast; ring
    linarith
  set ℓ := Real.logb 2 ((n : ℝ) + 4) with hℓdef
  set L := Real.logb 2 ℓ with hLdef
  have hLpos : (0 : ℝ) < L + 1 := by linarith
  have hNpos : (0 : ℝ) < K * n * (L + 1) := by
    have := mul_pos hK0 hn0
    exact mul_pos this hLpos
  have hN : (n : ℝ) ≤ K * n * (L + 1) := by
    have h1 : (1 : ℝ) ≤ K * (L + 1) := by nlinarith
    nlinarith
  have hlogN : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (K * n * (L + 1)) :=
    Real.logb_le_logb_of_le (by norm_num) hn0 hN
  -- the denominator: (1/4) log₂ N ≥ ℓ/16, so √D ≥ √ℓ / 4
  have hD : ℓ / 16 ≤ (1 / 4) * Real.logb 2 (K * n * (L + 1)) := by linarith
  have hsqrtD : Real.sqrt ℓ / 4 ≤ Real.sqrt ((1 / 4) * Real.logb 2 (K * n * (L + 1))) := by
    have h : Real.sqrt ((Real.sqrt ℓ / 4) ^ 2) ≤
        Real.sqrt ((1 / 4) * Real.logb 2 (K * n * (L + 1))) := by
      apply Real.sqrt_le_sqrt
      rw [div_pow, Real.sq_sqrt hℓpos.le]
      linarith
    rwa [Real.sqrt_sq (by positivity)] at h
  have hSpos : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 hℓpos
  have hAnn : 0 ≤ c₀ * Real.sqrt 2 * 3 * (K * n * (L + 1)) := by positivity
  -- main estimate
  have step1 : c₀ * Real.sqrt 2 * 3 * (K * n * (L + 1)) /
      Real.sqrt ((1 / 4) * Real.logb 2 (K * n * (L + 1))) ≤
      c₀ * Real.sqrt 2 * 3 * (K * n * (L + 1)) / (Real.sqrt ℓ / 4) :=
    div_le_div_of_nonneg_left hAnn (by positivity) hsqrtD
  have step2 : c₀ * Real.sqrt 2 * 3 * (K * n * (L + 1)) / (Real.sqrt ℓ / 4) ≤
      8 * c₀ * Real.sqrt 2 * 3 * K * (n * L / Real.sqrt ℓ) := by
    rw [div_le_iff₀ (by positivity)]
    have hid : 8 * c₀ * Real.sqrt 2 * 3 * K * (n * L / Real.sqrt ℓ) * (Real.sqrt ℓ / 4) =
        2 * c₀ * Real.sqrt 2 * 3 * K * (n * L) := by
      field_simp
      ring
    rw [hid]
    have hpos : 0 ≤ c₀ * Real.sqrt 2 * 3 * K * n := by positivity
    nlinarith
  unfold RingCSPSpecTspRand.trRate
  calc c₀ * Real.sqrt 2 * 3 * (K * n * (L + 1)) /
        Real.sqrt ((1 / 4) * Real.logb 2 (K * n * (L + 1)))
      ≤ c₀ * Real.sqrt 2 * 3 * (K * n * (L + 1)) / (Real.sqrt ℓ / 4) := step1
    _ ≤ 8 * c₀ * Real.sqrt 2 * 3 * K * (n * L / Real.sqrt ℓ) := step2
    _ = 8 * c₀ * Real.sqrt 2 * 3 * K * (↑n * Real.logb 2 (Real.logb 2 (↑n + 4)) /
          Real.sqrt (Real.logb 2 (↑n + 4))) := by rfl

end RingCSP.TspRand
