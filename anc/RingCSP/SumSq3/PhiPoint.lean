module

public import RingCSP.A3.A3Defs

@[expose] public section

namespace RingCSP.SumSq3

open RingCSPSpecA3 RingCSP.A3

/-- The correction factor `φ(m) = 1 − 256/√(m + 2^18)` (frozen). -/
noncomputable def phiS (m : ℝ) : ℝ := 1 - 256 / Real.sqrt (m + 262144)

/-- The majorant of the partial sums of the partition function,
`g(m) = e^{c√m}/√(m+1) · φ(m)`, `c = π√(2/3)` (frozen). -/
noncomputable def gS (m : ℝ) : ℝ :=
  Real.exp (cHR * Real.sqrt m) / Real.sqrt (m + 1) * phiS m

theorem phiS_ge (m : ℝ) (hm : 0 ≤ m) : 1 / 2 ≤ phiS m := by
  unfold phiS
  have h512 : Real.sqrt 262144 = 512 := by
    rw [show (262144:ℝ) = 512 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hs : (512:ℝ) ≤ Real.sqrt (m + 262144) := by
    rw [← h512]
    exact Real.sqrt_le_sqrt (by linarith)
  have hpos : 0 < Real.sqrt (m + 262144) := by linarith
  have h2 : 256 / Real.sqrt (m + 262144) ≤ 1 / 2 := by
    rw [div_le_iff₀ hpos]
    linarith
  linarith

theorem phiS_le_one (m : ℝ) (hm : 0 ≤ m) : phiS m ≤ 1 := by
  unfold phiS
  have : 0 ≤ 256 / Real.sqrt (m + 262144) := by positivity
  linarith

theorem gS_pos (m : ℝ) (hm : 0 ≤ m) : 0 < gS m := by
  unfold gS
  have h1 := phiS_ge m hm
  have hpos : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr (by linarith)
  apply mul_pos (div_pos (Real.exp_pos _) hpos)
  linarith

/-- The pointwise decay of `φ`: for `n = s²`, `s ≥ 1000`, `0 ≤ k ≤ n`,
`φ(n − k) ≤ φ(n) e^{−64k/s³}`. -/
theorem phi_point (s k : ℝ) (hs : 1000 ≤ s) (hk0 : 0 ≤ k) (hk : k ≤ s ^ 2) :
    phiS (s ^ 2 - k) ≤ phiS (s ^ 2) * Real.exp (-(64 / s ^ 3 * k)) := by
  have hge := phiS_ge (s ^ 2) (by positivity)
  have hle := phiS_le_one (s ^ 2) (by positivity)
  unfold phiS at hge hle ⊢
  have hs0 : 0 < s := by linarith
  have hs2 : (10:ℝ) ^ 6 ≤ s ^ 2 := by nlinarith
  have hxpos : (0:ℝ) < s ^ 2 + 262144 := by positivity
  have hdpos : (0:ℝ) < s ^ 2 - k + 262144 := by linarith
  have hq2 : Real.sqrt (s ^ 2 + 262144) ^ 2 = s ^ 2 + 262144 := Real.sq_sqrt hxpos.le
  have hp2 : Real.sqrt (s ^ 2 - k + 262144) ^ 2 = s ^ 2 - k + 262144 := Real.sq_sqrt hdpos.le
  have hqpos : 0 < Real.sqrt (s ^ 2 + 262144) := Real.sqrt_pos.mpr hxpos
  have hppos : 0 < Real.sqrt (s ^ 2 - k + 262144) := Real.sqrt_pos.mpr hdpos
  set q := Real.sqrt (s ^ 2 + 262144) with hqdef
  set p := Real.sqrt (s ^ 2 - k + 262144) with hpdef
  have hpq : p ^ 2 = q ^ 2 - k := by rw [hp2, hq2]; ring
  -- p (2q² + k) ≤ 2q³, by squaring: (q² - k)(2q² + k)² = 4q⁶ - 3q²k² - k³
  have hA2 : (p * (2 * q ^ 2 + k)) ^ 2 ≤ (2 * q ^ 3) ^ 2 := by
    have e : (p * (2 * q ^ 2 + k)) ^ 2 = (q ^ 2 - k) * (2 * q ^ 2 + k) ^ 2 := by
      rw [mul_pow, hpq]
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg q) (sq_nonneg k), pow_nonneg hk0 3]
  have hB : (0:ℝ) ≤ 2 * q ^ 3 := by positivity
  have hA : (0:ℝ) ≤ p * (2 * q ^ 2 + k) := by positivity
  have key1 : p * (2 * q ^ 2 + k) ≤ 2 * q ^ 3 := by
    nlinarith [hA2, hA, hB]
  have step1 : 128 * (2 * q ^ 2 + k) / q ^ 3 ≤ 256 / p := by
    rw [div_le_div_iff₀ (by positivity) hppos]
    nlinarith [key1]
  have eq1 : 128 * (2 * q ^ 2 + k) / q ^ 3 = 256 / q + 128 * k / q ^ 3 := by
    field_simp
    ring
  -- q³ ≤ 2s³, from q² ≤ 1.27 s² (as a ≤ 0.27 s²) and 1.27³ ≤ 4
  have hq2le : q ^ 2 ≤ 127 / 100 * s ^ 2 := by
    rw [hq2]
    linarith
  have hq6 : (q ^ 2) ^ 3 ≤ (127 / 100 * s ^ 2) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hq2le 3
  have hsix : (127 / 100 * s ^ 2) ^ 3 ≤ (2 * s ^ 3) ^ 2 := by
    have h6 : (0:ℝ) ≤ s ^ 6 := by positivity
    nlinarith [h6]
  have hq3 : q ^ 3 ≤ 2 * s ^ 3 := by
    have hA' : (q ^ 3) ^ 2 ≤ (2 * s ^ 3) ^ 2 := by
      have e6 : (q ^ 3) ^ 2 = (q ^ 2) ^ 3 := by ring
      rw [e6]
      linarith [hq6, hsix]
    nlinarith [hA', pow_nonneg hqpos.le 3, (by positivity : (0:ℝ) ≤ 2 * s ^ 3)]
  have hq3pos : 0 < q ^ 3 := by positivity
  have hu : 64 / s ^ 3 * k ≤ 128 * k / q ^ 3 := by
    have e2 : 64 / s ^ 3 * k = 128 * k / (2 * s ^ 3) := by
      field_simp
      ring
    rw [e2]
    exact div_le_div_of_nonneg_left (by positivity) hq3pos hq3
  have hu0 : 0 ≤ 64 / s ^ 3 * k := by positivity
  have hmain : 1 - 256 / p ≤ (1 - 256 / q) - 64 / s ^ 3 * k := by
    linarith [step1, eq1, hu]
  have hE := Real.add_one_le_exp (-(64 / s ^ 3 * k))
  have hφ0 : 0 ≤ 1 - 256 / q := by linarith
  have hφ1 : 0 ≤ 1 - (1 - 256 / q) := by linarith
  have hEpos : 0 ≤ Real.exp (-(64 / s ^ 3 * k)) - (1 - 64 / s ^ 3 * k) := by
    linarith
  have hfin : (1 - 256 / q) - 64 / s ^ 3 * k ≤ (1 - 256 / q) * Real.exp (-(64 / s ^ 3 * k)) := by
    nlinarith [mul_nonneg hφ0 hEpos, mul_nonneg hu0 hφ1]
  linarith [hmain, hfin]

end RingCSP.SumSq3
