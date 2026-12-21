module

public import RingCSP.Rcsp.PartGF
public import RingCSP.Rcsp.PartLogU

@[expose] public section

namespace RingCSP.Rcsp

theorem hr_upper (n : ℕ) : Real.log (pcount n) ≤ Real.pi * Real.sqrt (2 * n / 3) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : pcount 0 = 1 := by
      unfold pcount
      exact Fintype.card_unique
    simp [h0]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hRHS : 0 ≤ Real.pi * Real.sqrt (2 * n / 3) := by positivity
  rcases Nat.eq_zero_or_pos (pcount n) with hc | hc
  · rw [hc]
    simpa using hRHS
  have hcR : (0 : ℝ) < pcount n := by exact_mod_cast hc
  -- s = √(6n), t = π / s, x = e^{-t}
  obtain ⟨s, hs_def⟩ : ∃ s, s = Real.sqrt (6 * n) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 6 * n := by rw [hs_def]; exact Real.sq_sqrt (by positivity)
  obtain ⟨t, ht_def⟩ : ∃ t, t = Real.pi / s := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht_def]; exact div_pos Real.pi_pos hs0
  obtain ⟨x, hx_def⟩ : ∃ x, x = Real.exp (-t) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx_def]; exact Real.exp_pos _
  have hx1 : x < 1 := by rw [hx_def, Real.exp_lt_one_iff]; linarith
  have hxe : x * Real.exp t = 1 := by rw [hx_def, ← Real.exp_add]; simp
  -- the product bound from gf_upper, then take logs
  have hgf := gf_upper n x hx0 hx1
  have hterm_pos : ∀ k ∈ Finset.Icc 1 n, 1 / (1 - x ^ k) ≠ 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hxk : x ^ k < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
    have : 0 < 1 - x ^ k := by linarith
    exact (div_pos one_pos this).ne'
  have hlog := Real.log_le_log (mul_pos hcR (pow_pos hx0 n)) hgf
  rw [Real.log_mul hcR.ne' (pow_pos hx0 n).ne', Real.log_pow, Real.log_prod hterm_pos] at hlog
  have hterm : ∑ k ∈ Finset.Icc 1 n, Real.log (1 / (1 - x ^ k))
      = ∑ k ∈ Finset.Icc 1 n, -Real.log (1 - x ^ k) :=
    Finset.sum_congr rfl fun k _ => by rw [one_div, Real.log_inv]
  rw [hterm] at hlog
  have hlogx : Real.log x = -t := by rw [hx_def, Real.log_exp]
  rw [hlogx] at hlog
  have hL := log_prod_upper n x hx0 hx1
  -- x/(1-x) ≤ 1/t, from 1 + t ≤ e^t
  have hxq : x / (1 - x) ≤ 1 / t := by
    have h1x : 0 < 1 - x := by linarith
    rw [div_le_div_iff₀ h1x ht0]
    have h1 := Real.add_one_le_exp t
    nlinarith [mul_le_mul_of_nonneg_left h1 hx0.le]
  have hpi : 0 ≤ Real.pi ^ 2 / 6 := by positivity
  have hfinal : Real.log (pcount n) ≤ n * t + Real.pi ^ 2 / 6 * (1 / t) := by
    have := mul_le_mul_of_nonneg_left hxq hpi
    linarith
  -- arithmetic identity
  have hsq : Real.sqrt (2 * n / 3) = s / 3 := by
    rw [show (2 : ℝ) * n / 3 = (s / 3) ^ 2 by rw [div_pow, hs2]; ring]
    exact Real.sqrt_sq (by positivity)
  have hn' : (n : ℝ) = s ^ 2 / 6 := by rw [hs2]; ring
  have hkey : (n : ℝ) * t + Real.pi ^ 2 / 6 * (1 / t) = Real.pi * Real.sqrt (2 * n / 3) := by
    rw [hsq, ht_def, hn']
    field_simp
    ring
  linarith [hfinal, hkey]

end RingCSP.Rcsp
