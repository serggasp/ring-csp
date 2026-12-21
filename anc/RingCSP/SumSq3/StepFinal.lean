module

public import RingCSP.A3.A3Defs

@[expose] public section

namespace RingCSP.SumSq3

set_option maxHeartbeats 1000000 in
theorem step_final (s c b S0 S1 S2 S4 T0 T1 T4 : ℝ) (hs : 1000 ≤ s) (hc2 : 2 ≤ c) (hc3 : c ≤ 3)
    (hb : b = c / (2 * s) + 64 / s ^ 3)
    (h0 : S0 ≤ c ^ 2 / 4 * (b⁻¹) ^ 2 - 1 / 2 * b⁻¹ + 1 / 24)
    (h1 : S1 ≤ c ^ 2 / 2 * (b⁻¹) ^ 3)
    (h2 : 3 * c ^ 2 / 2 * (b⁻¹) ^ 4 - 2 * (b⁻¹) ^ 3 ≤ S2)
    (h4 : S4 ≤ 24 * (4 * s / c) ^ 4 * (4 * s ^ 2 + 1 / 24))
    (hT0 : T0 ≤ (1 + b) / b) (hT1 : T1 ≤ ((1 + b) / b) ^ 2)
    (hT4 : T4 ≤ 24 * ((1 + b) / b) ^ 5) :
    S0 + 1 / (2 * (s ^ 2 + 1)) * S1 + (1 / (s ^ 2 + 1) ^ 2 - c / (8 * s ^ 3)) * S2 +
        3 * c ^ 2 / (256 * s ^ 6) * S4 +
      (T0 + 1 / (2 * (s ^ 2 + 1)) * T1 + 3 * c ^ 2 / (256 * s ^ 6) * T4) ≤ s ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hc0 : 0 < c := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hs4 : 4 ≤ s := by linarith
  have hs2 : 1000000 ≤ s ^ 2 := by nlinarith
  have hc4 : 4 ≤ c ^ 2 := by nlinarith
  -- b = (c s² + 128)/(2 s³), so b⁻¹ = 2 s³/(c s² + 128)
  have hbform : b = (c * s ^ 2 + 128) / (2 * s ^ 3) := by
    rw [hb]; field_simp; ring
  have hbpos : 0 < b := by rw [hbform]; positivity
  have hbne : b ≠ 0 := hbpos.ne'
  have hBform : b⁻¹ = 2 * s ^ 3 / (c * s ^ 2 + 128) := by
    rw [hbform, inv_div]
  have hT0e : (1 + b) / b = 1 + b⁻¹ := by field_simp; ring
  rw [hT0e] at hT0 hT1 hT4
  set B := b⁻¹ with hBdef
  set e := 128 / (c * s ^ 2) with hedef
  have hBpos : 0 < B := inv_pos.mpr hbpos
  have he0 : 0 < e := by rw [hedef]; positivity
  have he1 : e ≤ 1 / 10 := by
    rw [hedef, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul hc2 hs2 (by norm_num) (by positivity)]
  have hBe : B * (1 + e) = 2 * (s / c) := by
    rw [hBform, hedef]; field_simp
  have hx0 : 0 ≤ s / c := by positivity
  have hBle : B ≤ 2 * (s / c) := by linarith [mul_pos hBpos he0]
  have hBlo : 2 * (s / c) * (1 - e) ≤ B := by
    refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 1 + e by linarith)
    linarith [mul_nonneg hx0 (sq_nonneg e)]
  have hBup2 : B ≤ 2 * (s / c) * (1 - e + e ^ 2) := by
    refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 1 + e by linarith)
    linarith [mul_nonneg hx0 (pow_nonneg he0.le 3)]
  -- bound for S0: c²B²/4 ≤ s² - 256/c + 49152/(c² s²)
  have hBsq : c ^ 2 / 4 * B ^ 2 ≤ s ^ 2 * (1 - 2 * e + 3 * e ^ 2) := by
    have hcx : c * (2 * (s / c) * (1 - e + e ^ 2)) = 2 * s * (1 - e + e ^ 2) := by
      field_simp
    have h1' : c * B / 2 ≤ s * (1 - e + e ^ 2) := by
      linarith [mul_le_mul_of_nonneg_left hBup2 hc0.le]
    have hp : 0 ≤ c * B / 2 := by positivity
    have h2' : c * B / 2 * (c * B / 2) ≤ s * (1 - e + e ^ 2) * (s * (1 - e + e ^ 2)) :=
      mul_le_mul h1' h1' hp (le_trans hp h1')
    linarith [mul_nonneg (mul_nonneg (sq_nonneg s) (pow_nonneg he0.le 3))
      (by linarith : (0:ℝ) ≤ 2 - e)]
  have hkey : s ^ 2 * (1 - 2 * e + 3 * e ^ 2) = s ^ 2 - 256 / c + 49152 / (c ^ 2 * s ^ 2) := by
    rw [hedef]; field_simp; ring
  have hxe : 2 * (s / c) * (1 - e) = 2 * (s / c) - 256 / (c ^ 2 * s) := by
    rw [hedef]; field_simp; ring
  have hBlo2 : 2 * (s / c) - 256 / (c ^ 2 * s) ≤ B := by
    rw [← hxe]; exact hBlo
  have hS0 : S0 ≤ s ^ 2 - 256 / c + 49152 / (c ^ 2 * s ^ 2) - s / c
      + 1 / 2 * (256 / (c ^ 2 * s)) + 1 / 24 := by
    linarith [h0, hBsq, hkey, hBlo2]
  -- term S1
  have hS1 : S1 ≤ 4 * s ^ 3 / c := by
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBpos.le hBle 3)
      (by positivity : (0:ℝ) ≤ c ^ 2 / 2)
    have e3 : c ^ 2 / 2 * (2 * (s / c)) ^ 3 = 4 * s ^ 3 / c := by
      field_simp; ring
    linarith [h1, h3, e3]
  have hq1 : 0 ≤ 1 / (2 * (s ^ 2 + 1)) := by positivity
  have hq1S1 : 1 / (2 * (s ^ 2 + 1)) * S1 ≤ 2 * (s / c) := by
    have h := mul_le_mul_of_nonneg_left hS1 hq1
    have e' : 1 / (2 * (s ^ 2 + 1)) * (4 * s ^ 3 / c) = 2 * (s / c) * (s ^ 2 / (s ^ 2 + 1)) := by
      field_simp; ring
    have hf : s ^ 2 / (s ^ 2 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith [mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ 2 * (s / c))]
  -- term S2 (q2 ≤ 0)
  have hq2 : 1 / (s ^ 2 + 1) ^ 2 - c / (8 * s ^ 3) ≤ 0 := by
    rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 : 8 * s ^ 3 ≤ 2 * s ^ 4 := by
      linarith [mul_nonneg (sub_nonneg.2 hs4) (by positivity : (0:ℝ) ≤ s ^ 3)]
    have h9 : 2 * s ^ 4 ≤ c * s ^ 4 := by
      linarith [mul_nonneg (sub_nonneg.2 hc2) (by positivity : (0:ℝ) ≤ s ^ 4)]
    have h10 : s ^ 4 ≤ (s ^ 2 + 1) ^ 2 := by linarith [sq_nonneg s]
    linarith [mul_le_mul_of_nonneg_left h10 hc0.le]
  have hLup : 3 * c ^ 2 / 2 * B ^ 4 - 2 * B ^ 3 ≤ 24 * s ^ 4 / c ^ 2 := by
    have h4B := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBpos.le hBle 4)
      (by positivity : (0:ℝ) ≤ 3 * c ^ 2 / 2)
    have e : 3 * c ^ 2 / 2 * (2 * (s / c)) ^ 4 = 24 * s ^ 4 / c ^ 2 := by
      field_simp; ring
    have hB3 : 0 ≤ B ^ 3 := by positivity
    linarith
  have hLlo : 24 * s ^ 4 / c ^ 2 - 12288 * s ^ 2 / c ^ 3 - 16 * s ^ 3 / c ^ 3 ≤
      3 * c ^ 2 / 2 * B ^ 4 - 2 * B ^ 3 := by
    have hx1 : 0 ≤ 2 * (s / c) * (1 - e) := mul_nonneg (by positivity) (by linarith)
    have hB4 : (2 * (s / c) * (1 - e)) ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ hx1 hBlo 4
    have hbern : 1 - 4 * e ≤ (1 - e) ^ 4 := by
      linarith [mul_nonneg (sq_nonneg e) (by linarith [sq_nonneg e] : (0:ℝ) ≤ 6 - 4 * e + e ^ 2)]
    have hB4' : (2 * (s / c)) ^ 4 * (1 - 4 * e) ≤ B ^ 4 := by
      have h5 := mul_le_mul_of_nonneg_left hbern (pow_nonneg (by positivity : (0:ℝ) ≤ 2 * (s / c)) 4)
      have e2 : (2 * (s / c) * (1 - e)) ^ 4 = (2 * (s / c)) ^ 4 * (1 - e) ^ 4 := by ring
      linarith
    have h3 := mul_le_mul_of_nonneg_left hB4' (by positivity : (0:ℝ) ≤ 3 * c ^ 2 / 2)
    have hE : 3 * c ^ 2 / 2 * ((2 * (s / c)) ^ 4 * (1 - 4 * e)) =
        24 * s ^ 4 / c ^ 2 - 12288 * s ^ 2 / c ^ 3 := by
      rw [hedef]; field_simp; ring
    have hx3 : B ^ 3 ≤ (2 * (s / c)) ^ 3 := pow_le_pow_left₀ hBpos.le hBle 3
    have hx3' : 2 * (2 * (s / c)) ^ 3 = 16 * s ^ 3 / c ^ 3 := by
      field_simp; ring
    linarith
  have hq2S2 : (1 / (s ^ 2 + 1) ^ 2 - c / (8 * s ^ 3)) * S2 ≤
      (1 / (s ^ 2 + 1) ^ 2 - c / (8 * s ^ 3)) * (3 * c ^ 2 / 2 * B ^ 4 - 2 * B ^ 3) :=
    mul_le_mul_of_nonpos_left h2 hq2
  have hA : 1 / (s ^ 2 + 1) ^ 2 * (24 * s ^ 4 / c ^ 2) ≤ 24 / c ^ 2 := by
    have hf : s ^ 4 / (s ^ 2 + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [sq_nonneg s]
    have e : 1 / (s ^ 2 + 1) ^ 2 * (24 * s ^ 4 / c ^ 2) =
        24 / c ^ 2 * (s ^ 4 / (s ^ 2 + 1) ^ 2) := by ring
    rw [e]
    linarith [mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ 24 / c ^ 2)]
  have hA' : 1 / (s ^ 2 + 1) ^ 2 * (3 * c ^ 2 / 2 * B ^ 4 - 2 * B ^ 3) ≤ 24 / c ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hLup (by positivity)) hA
  have hC : c / (8 * s ^ 3) * (24 * s ^ 4 / c ^ 2 - 12288 * s ^ 2 / c ^ 3 - 16 * s ^ 3 / c ^ 3) =
      3 * (s / c) - 1536 / (c ^ 2 * s) - 2 / c ^ 2 := by
    field_simp; ring
  have hB' := mul_le_mul_of_nonneg_left hLlo (by positivity : (0:ℝ) ≤ c / (8 * s ^ 3))
  have hq2S2' : (1 / (s ^ 2 + 1) ^ 2 - c / (8 * s ^ 3)) * S2 ≤
      24 / c ^ 2 - 3 * (s / c) + 1536 / (c ^ 2 * s) + 2 / c ^ 2 := by
    linarith [hq2S2, hA', hC, hB']
  -- term S4
  have hq4 : 0 ≤ 3 * c ^ 2 / (256 * s ^ 6) := by positivity
  have hq4S4 : 3 * c ^ 2 / (256 * s ^ 6) * S4 ≤ 288 / c ^ 2 + 3 / (c ^ 2 * s ^ 2) := by
    have h := mul_le_mul_of_nonneg_left h4 hq4
    have e : 3 * c ^ 2 / (256 * s ^ 6) * (24 * (4 * s / c) ^ 4 * (4 * s ^ 2 + 1 / 24)) =
        288 / c ^ 2 + 3 / (c ^ 2 * s ^ 2) := by
      field_simp; ring
    linarith
  -- terms T0, T1, T4 (T_j ≤ ((1+b)/b)^(j+1) with (1+b)/b = 1 + B ≤ 2s)
  have hxs : 2 * (s / c) ≤ s := by
    have hsc : s / c * c = s := by field_simp
    linarith [mul_nonneg hx0 (sub_nonneg.2 hc2)]
  have h1B : 1 + B ≤ 2 * s := by linarith
  have hT0' : T0 ≤ 1 + 2 * (s / c) := by linarith
  have hq1T1 : 1 / (2 * (s ^ 2 + 1)) * T1 ≤ 1 := by
    have hT1s : T1 ≤ (1 + s) ^ 2 :=
      le_trans hT1 (pow_le_pow_left₀ (by linarith) (by linarith : 1 + B ≤ 1 + s) 2)
    have h := mul_le_mul_of_nonneg_left hT1s hq1
    have h' : 1 / (2 * (s ^ 2 + 1)) * (1 + s) ^ 2 ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith [sq_nonneg (s - 1)]
    linarith
  have hq4T4 : 3 * c ^ 2 / (256 * s ^ 6) * T4 ≤ 1 / 10 := by
    have hT4s : T4 ≤ 24 * (2 * s) ^ 5 :=
      le_trans hT4 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1B 5) (by norm_num))
    have h := mul_le_mul_of_nonneg_left hT4s hq4
    have e : 3 * c ^ 2 / (256 * s ^ 6) * (24 * (2 * s) ^ 5) = 9 * c ^ 2 / s := by
      field_simp; ring
    have h' : 9 * c ^ 2 / s ≤ 1 / 10 := by
      rw [div_le_iff₀ hs0]; linarith [mul_nonneg hc0.le (by linarith : (0:ℝ) ≤ 3 - c)]
    linarith
  -- constant part and smallness
  have hfinal_c : 2 / c ^ 2 + 24 / c ^ 2 + 288 / c ^ 2 - 256 / c ≤ -5 := by
    have e : 2 / c ^ 2 + 24 / c ^ 2 + 288 / c ^ 2 - 256 / c = (314 - 256 * c) / c ^ 2 := by
      field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg (sub_nonneg.2 hc2) (sub_nonneg.2 hc3)]
  have hsmall1 : 1 / 2 * (256 / (c ^ 2 * s)) + 1536 / (c ^ 2 * s) ≤ 1 / 2 := by
    rw [show 1 / 2 * (256 / (c ^ 2 * s)) + 1536 / (c ^ 2 * s) = 1664 / (c ^ 2 * s) by ring,
      div_le_iff₀ (by positivity)]
    linarith [mul_le_mul hc4 hs (by norm_num) (by positivity)]
  have hsmall2 : 49152 / (c ^ 2 * s ^ 2) + 3 / (c ^ 2 * s ^ 2) ≤ 1 / 10 := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul hc4 hs2 (by norm_num) (by positivity)]
  linarith [hS0, hq1S1, hq2S2', hq4S4, hT0', hq1T1, hq4T4, hfinal_c, hsmall1, hsmall2]

end RingCSP.SumSq3
