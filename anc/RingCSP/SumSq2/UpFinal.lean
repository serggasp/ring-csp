module

public import RingCSP.A3.A3Defs

@[expose] public section

namespace RingCSP.SumSq2

theorem up_final (s c S0 S1 S2 S4 : ℝ) (hs : 1000 ≤ s) (hc2 : 2 ≤ c) (hc3 : c ≤ 3)
    (h0 : S0 ≤ s ^ 2 - s / c + 1 / 24)
    (h1 : S1 ≤ 4 * s ^ 3 / c)
    (h2 : 24 * s ^ 4 / c ^ 2 - 16 * s ^ 3 / c ^ 3 ≤ S2)
    (h4 : S4 ≤ 24 * (4 * s / c) ^ 4 * (4 * s ^ 2 + 1 / 24)) :
    S0 + 1 / (2 * (s ^ 2 + 1)) * S1 + (1 / (s ^ 2 + 1) ^ 2 - c / (8 * s ^ 3)) * S2 +
      3 * c ^ 2 / (256 * s ^ 6) * S4 ≤ s ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hc0 : 0 < c := by linarith
  have hs2 : 0 < s ^ 2 + 1 := by positivity
  have hs4 : 4 ≤ s := by linarith
  have hc4 : 4 ≤ c ^ 2 := by nlinarith
  have hcinv : 1 / c ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hc4
  have hcinv0 : 0 < 1 / c ^ 2 := by positivity
  -- term 1: 1/(2(s²+1)) * S1 ≤ 2s/c
  have hT1 : 1 / (2 * (s ^ 2 + 1)) * S1 ≤ 2 * s / c := by
    have hpos : 0 ≤ 1 / (2 * (s ^ 2 + 1)) := by positivity
    have h := mul_le_mul_of_nonneg_left h1 hpos
    have e : 1 / (2 * (s ^ 2 + 1)) * (4 * s ^ 3 / c) = 2 * s / c * (s ^ 2 / (s ^ 2 + 1)) := by
      field_simp
      ring
    have f : s ^ 2 / (s ^ 2 + 1) ≤ 1 := by rw [div_le_one hs2]; linarith
    have g : 0 ≤ 2 * s / c := by positivity
    have := mul_le_mul_of_nonneg_left f g
    linarith
  -- term 2: q2 * S2 ≤ q2 * L, with q2 ≤ 0
  have hq2 : 1 / (s ^ 2 + 1) ^ 2 - c / (8 * s ^ 3) ≤ 0 := by
    rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 : 8 * s ^ 3 ≤ 2 * s ^ 4 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hs4) (by positivity : (0:ℝ) ≤ s ^ 3)]
    have h9 : 2 * s ^ 4 ≤ c * s ^ 4 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hc2) (by positivity : (0:ℝ) ≤ s ^ 4)]
    have h10 : s ^ 4 ≤ (s ^ 2 + 1) ^ 2 := by nlinarith
    nlinarith
  have hT2 := mul_le_mul_of_nonpos_left h2 hq2
  have e2 : (1 / (s ^ 2 + 1) ^ 2 - c / (8 * s ^ 3)) *
      (24 * s ^ 4 / c ^ 2 - 16 * s ^ 3 / c ^ 3) =
      (24 * (s ^ 4 / (s ^ 2 + 1) ^ 2) * (1 / c ^ 2) - 16 * (s ^ 3 / (s ^ 2 + 1) ^ 2) * (1 / c ^ 2) * (1 / c)) -
        (3 * s / c - 2 / c ^ 2) := by
    field_simp
    ring
  have hw1 : s ^ 4 / (s ^ 2 + 1) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hw0 : 0 ≤ s ^ 3 / (s ^ 2 + 1) ^ 2 := by positivity
  have hcc : 0 ≤ 1 / c ^ 2 * (1 / c) := by positivity
  have hL : 24 * (s ^ 4 / (s ^ 2 + 1) ^ 2) * (1 / c ^ 2) ≤ 6 := by
    have : 24 * (s ^ 4 / (s ^ 2 + 1) ^ 2) ≤ 24 := by linarith
    nlinarith
  have hL2 : 0 ≤ 16 * (s ^ 3 / (s ^ 2 + 1) ^ 2) * (1 / c ^ 2) * (1 / c) := by positivity
  -- term 3: q4 * S4 ≤ q4 * U, with q4 ≥ 0
  have hq4 : 0 ≤ 3 * c ^ 2 / (256 * s ^ 6) := by positivity
  have hT4 := mul_le_mul_of_nonneg_left h4 hq4
  have e4 : 3 * c ^ 2 / (256 * s ^ 6) * (24 * (4 * s / c) ^ 4 * (4 * s ^ 2 + 1 / 24)) =
      288 * (1 / c ^ 2) + 3 * (1 / c ^ 2) * (1 / s ^ 2) := by
    field_simp
    ring
  have hsq : 0 ≤ 1 / s ^ 2 := by positivity
  have hsq1 : 1 / s ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hcs : 1 / c ^ 2 * (1 / s ^ 2) ≤ 1 / c ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq1 hcinv0.le
    linarith
  -- the s-linear term
  have hsc : s / 3 ≤ s / c := div_le_div_of_nonneg_left hs0.le hc0 hc3
  have hsc' : 333 ≤ s / c := by linarith
  have e0 : 2 * s / c = 2 * (s / c) := by ring
  have e1 : 3 * s / c = 3 * (s / c) := by ring
  have e3 : 2 / c ^ 2 = 2 * (1 / c ^ 2) := by ring
  have e5 : 2 * s / c = 2 * (s / c) := by ring
  nlinarith

end RingCSP.SumSq2
