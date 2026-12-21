module

public import RingCSP.A3.A3Defs

@[expose] public section

namespace RingCSP.SumSq2

/-- The polynomial factor of the pointwise bound:
`1 + k/(2(s²+1)) + k²/(s²+1)² − c k²/(8s³) + (3/4)(c k²/(8s³))²`. -/
noncomputable def upQ (s c k : ℝ) : ℝ :=
  1 + k / (2 * (s ^ 2 + 1)) + k ^ 2 / (s ^ 2 + 1) ^ 2 - c * k ^ 2 / (8 * s ^ 3) +
    3 / 4 * (c * k ^ 2 / (8 * s ^ 3)) ^ 2

private lemma UpPoint_quad (y : ℝ) : 2 / 3 ≤ 1 - y + 3 / 4 * y ^ 2 := by
  nlinarith [sq_nonneg (y - 2 / 3)]

theorem upQ_pos (s c k : ℝ) (hs : 0 < s) (hk : 0 ≤ k) : 0 < upQ s c k := by
  have h1 : 0 ≤ k / (2 * (s ^ 2 + 1)) := div_nonneg hk (by positivity)
  have h2 : 0 ≤ k ^ 2 / (s ^ 2 + 1) ^ 2 := by positivity
  unfold upQ
  linarith [UpPoint_quad (c * k ^ 2 / (8 * s ^ 3))]

theorem upQ_ge (s c k : ℝ) (hs : 0 < s) (hk : 0 ≤ k) : 2 / 3 ≤ upQ s c k := by
  have h1 : 0 ≤ k / (2 * (s ^ 2 + 1)) := div_nonneg hk (by positivity)
  have h2 : 0 ≤ k ^ 2 / (s ^ 2 + 1) ^ 2 := by positivity
  unfold upQ
  linarith [UpPoint_quad (c * k ^ 2 / (8 * s ^ 3))]

/-- `√(1 − v) ≤ 1 − v/2 − v²/8` on `[0, 1]`. -/
private lemma UpPoint_sqrt_le (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    Real.sqrt (1 - v) ≤ 1 - v / 2 - v ^ 2 / 8 := by
  have hb : 0 ≤ 1 - v / 2 - v ^ 2 / 8 := by
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  have hid : (1 - v / 2 - v ^ 2 / 8) ^ 2 - (1 - v) = v ^ 3 / 8 + v ^ 4 / 64 := by ring
  have hnn : 0 ≤ v ^ 3 / 8 + v ^ 4 / 64 := by
    have := pow_nonneg h0 3
    have := pow_nonneg h0 4
    linarith
  have hsq : 1 - v ≤ (1 - v / 2 - v ^ 2 / 8) ^ 2 := by linarith
  calc Real.sqrt (1 - v) ≤ Real.sqrt ((1 - v / 2 - v ^ 2 / 8) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 1 - v / 2 - v ^ 2 / 8 := Real.sqrt_sq hb

/-- `e^{c√(s²−k)} ≤ e^{cs} e^{−ck/(2s)} e^{−ck²/(8s³)}` for `0 ≤ k ≤ s²`, `c ≥ 0`. -/
private lemma UpPoint_exp_le (s k c : ℝ) (hs : 0 < s) (hk0 : 0 ≤ k) (hk : k ≤ s ^ 2) (hc : 0 ≤ c) :
    Real.exp (c * Real.sqrt (s ^ 2 - k)) ≤
      Real.exp (c * s) * Real.exp (-(c / (2 * s) * k)) * Real.exp (-(c * k ^ 2 / (8 * s ^ 3))) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hsne : s ≠ 0 := hs.ne'
  have hs2 : 0 < s ^ 2 := by positivity
  have hv0 : 0 ≤ k / s ^ 2 := div_nonneg hk0 hs2.le
  have hv1 : k / s ^ 2 ≤ 1 := (div_le_one hs2).2 hk
  have hb := UpPoint_sqrt_le (k / s ^ 2) hv0 hv1
  have hrw : Real.sqrt (s ^ 2 - k) = s * Real.sqrt (1 - k / s ^ 2) := by
    have e : s ^ 2 - k = s ^ 2 * (1 - k / s ^ 2) := by field_simp
    rw [e, Real.sqrt_mul hs2.le, Real.sqrt_sq hs.le]
  have hcs : 0 ≤ c * s := mul_nonneg hc hs.le
  have h3 : c * Real.sqrt (s ^ 2 - k) ≤ c * s * (1 - k / s ^ 2 / 2 - (k / s ^ 2) ^ 2 / 8) := by
    have := mul_le_mul_of_nonneg_left hb hcs
    rw [hrw]
    linarith [this]
  have h4 : c * s * (1 - k / s ^ 2 / 2 - (k / s ^ 2) ^ 2 / 8) =
      c * s - c / (2 * s) * k - c * k ^ 2 / (8 * s ^ 3) := by
    field_simp
  linarith

/-- Key bound, case `2k ≤ n = s²`: `e^{−y} √(n+1) ≤ upQ √(n−k+1)`, `y = c k²/(8s³)`. -/
private lemma UpPoint_keyA (s c k : ℝ) (hs : 0 < s) (hc : 0 ≤ c) (hk0 : 0 ≤ k)
    (h2k : 2 * k ≤ s ^ 2) :
    Real.exp (-(c * k ^ 2 / (8 * s ^ 3))) * Real.sqrt (s ^ 2 + 1) ≤
      upQ s c k * Real.sqrt (s ^ 2 - k + 1) := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = c * k ^ 2 / (8 * s ^ 3) := ⟨_, rfl⟩
  rw [← hy]
  have hn1 : 0 < s ^ 2 + 1 := by positivity
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact div_nonneg (mul_nonneg hc (sq_nonneg k)) (mul_pos (by norm_num) (pow_pos hs 3)).le
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = k / (s ^ 2 + 1) := ⟨_, rfl⟩
  have hk_eq : k = u * (s ^ 2 + 1) := by rw [hu, div_mul_cancel₀ k hn1.ne']
  have hu0 : 0 ≤ u := by rw [hu]; exact div_nonneg hk0 hn1.le
  have hu1 : u ≤ 1 / 2 := by nlinarith [hk_eq, hn1]
  have hu3 : u ^ 3 ≤ 1 / 8 := by
    have := pow_le_pow_left₀ hu0 hu1 3
    norm_num at this
    linarith
  have hpoly : 0 ≤ 5 / 4 - 5 / 4 * u - u ^ 3 := by linarith
  have hid : (1 + u / 2 + u ^ 2) ^ 2 * (1 - u) - 1 = u ^ 2 * (5 / 4 - 5 / 4 * u - u ^ 3) := by
    ring
  -- square-root factor: √(n−k+1) = √(n+1) √(1−u)
  have hv : s ^ 2 - k + 1 = (s ^ 2 + 1) * (1 - u) := by rw [hk_eq]; ring
  have hq0 : 0 ≤ Real.sqrt (1 - u) := Real.sqrt_nonneg _
  have hq2 : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hsqrt : Real.sqrt (s ^ 2 - k + 1) = Real.sqrt (s ^ 2 + 1) * Real.sqrt (1 - u) := by
    rw [hv, Real.sqrt_mul hn1.le]
  have hTq : 1 ≤ (1 + u / 2 + u ^ 2) * Real.sqrt (1 - u) := by
    have hsq : 1 ≤ ((1 + u / 2 + u ^ 2) * Real.sqrt (1 - u)) ^ 2 := by
      rw [mul_pow, hq2]
      nlinarith [mul_nonneg (sq_nonneg u) hpoly]
    have hnn : 0 ≤ (1 + u / 2 + u ^ 2) * Real.sqrt (1 - u) :=
      mul_nonneg (by nlinarith [sq_nonneg u]) hq0
    nlinarith
  -- exponential factor: e^{−y} ≤ 1 − y + y²/2
  have hEpos : 0 < 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (1 - y)]
  have hexp_le : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
    have hexpq : 1 + y + y ^ 2 / 2 ≤ Real.exp y := Real.quadratic_le_exp_of_nonneg hy0
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos y)]
    nlinarith [mul_le_mul_of_nonneg_left hexpq hEpos.le, pow_two_nonneg (y ^ 2)]
  have hw0 : 0 ≤ u / 2 + u ^ 2 := by nlinarith [sq_nonneg u]
  have hw1 : u / 2 + u ^ 2 ≤ 1 / 2 := by nlinarith [mul_le_mul hu1 hu1 hu0 (by norm_num)]
  have hupQ : (1 - y + y ^ 2 / 2) * (1 + u / 2 + u ^ 2) ≤ upQ s c k := by
    have e1 : k / (2 * (s ^ 2 + 1)) = u / 2 := by
      rw [hu, div_div, mul_comm (s ^ 2 + 1) 2]
    have e2 : k ^ 2 / (s ^ 2 + 1) ^ 2 = u ^ 2 := by rw [hu, div_pow]
    unfold upQ
    rw [← hy, e1, e2]
    nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 hw1), mul_nonneg hy0 hw0]
  have hfin : Real.exp (-y) ≤ upQ s c k * Real.sqrt (1 - u) := by
    calc Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := hexp_le
      _ ≤ (1 - y + y ^ 2 / 2) * ((1 + u / 2 + u ^ 2) * Real.sqrt (1 - u)) :=
          le_mul_of_one_le_right hEpos.le hTq
      _ = ((1 - y + y ^ 2 / 2) * (1 + u / 2 + u ^ 2)) * Real.sqrt (1 - u) := by ring
      _ ≤ upQ s c k * Real.sqrt (1 - u) := mul_le_mul_of_nonneg_right hupQ hq0
  have hsn1 : 0 ≤ Real.sqrt (s ^ 2 + 1) := Real.sqrt_nonneg _
  rw [hsqrt]
  nlinarith [mul_le_mul_of_nonneg_right hfin hsn1]

/-- Key bound, case `2k > n = s²`: `e^{−y} √(n+1) ≤ 2/3 ≤ upQ ≤ upQ √(n−k+1)`. -/
private lemma UpPoint_keyB (s c k : ℝ) (hs : 1000 ≤ s) (hc2 : 2 ≤ c) (hk0 : 0 ≤ k)
    (hk : k ≤ s ^ 2) (h2k : s ^ 2 ≤ 2 * k) :
    Real.exp (-(c * k ^ 2 / (8 * s ^ 3))) * Real.sqrt (s ^ 2 + 1) ≤
      upQ s c k * Real.sqrt (s ^ 2 - k + 1) := by
  have hs0 : 0 < s := by linarith
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = c * k ^ 2 / (8 * s ^ 3) := ⟨_, rfl⟩
  rw [← hy]
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact div_nonneg (mul_nonneg hc0 (sq_nonneg k)) (mul_pos (by norm_num) (pow_pos hs0 3)).le
  have hk' : s ^ 2 / 2 ≤ k := by linarith
  have hk2 : (s ^ 2 / 2) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by positivity) hk' 2
  have hyk : c * s / 32 ≤ y := by
    rw [hy, le_div_iff₀ (mul_pos (by norm_num) (pow_pos hs0 3))]
    nlinarith [mul_le_mul_of_nonneg_left hk2 hc0]
  have hys : s / 16 ≤ y := by
    nlinarith [mul_nonneg (sub_nonneg.2 hc2) hs0.le]
  have hy2 : s ^ 2 / 256 ≤ y ^ 2 := by
    have := mul_le_mul hys hys (by linarith) hy0
    nlinarith [this]
  have hexpq : 1 + y + y ^ 2 / 2 ≤ Real.exp y := Real.quadratic_le_exp_of_nonneg hy0
  have hexp_y : Real.exp (-y) * Real.sqrt (s ^ 2 + 1) ≤ 2 / 3 := by
    have hpos := Real.exp_pos y
    have hsq : Real.sqrt (s ^ 2 + 1) ≤ s + 1 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have e : Real.exp (-y) * Real.sqrt (s ^ 2 + 1) = Real.sqrt (s ^ 2 + 1) / Real.exp y := by
      rw [Real.exp_neg]; ring
    rw [e, div_le_iff₀ hpos]
    nlinarith [mul_nonneg hs0.le (sub_nonneg.2 hs), hexpq, hy2, hsq]
  have hup := upQ_ge s c k hs0 hk0
  have hupnn : 0 ≤ upQ s c k := by linarith
  have h1 : 1 ≤ Real.sqrt (s ^ 2 - k + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ s ^ 2 - k + 1 by linarith)
    rwa [Real.sqrt_one] at this
  nlinarith [mul_le_mul_of_nonneg_left h1 hupnn]

/-- The pointwise upper bound: with `f(m) = e^{c√m}/√(m+1)`, `n = s²`, `β = c/(2s)`,
`σ f(n−k) ≤ f(n) · σ e^{−βk} upQ(s, c, k)` for `0 ≤ k ≤ n`. -/
theorem up_point (n s c σ k : ℝ) (hs : 1000 ≤ s) (hsn : s ^ 2 = n) (hc2 : 2 ≤ c) (hc3 : c ≤ 3)
    (hσ : 0 ≤ σ) (hk0 : 0 ≤ k) (hk : k ≤ n) :
    σ * (Real.exp (c * Real.sqrt (n - k)) / Real.sqrt (n - k + 1)) ≤
      Real.exp (c * s) / Real.sqrt (n + 1) *
        (σ * Real.exp (-(c / (2 * s) * k)) * upQ s c k) := by
  subst hsn
  have hs0 : 0 < s := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hexp := UpPoint_exp_le s k c hs0 hk0 hk hc0
  have hkey : Real.exp (-(c * k ^ 2 / (8 * s ^ 3))) * Real.sqrt (s ^ 2 + 1) ≤
      upQ s c k * Real.sqrt (s ^ 2 - k + 1) := by
    rcases le_total (2 * k) (s ^ 2) with h2 | h2
    · exact UpPoint_keyA s c k hs0 hc0 hk0 h2
    · exact UpPoint_keyB s c k hs hc2 hk0 hk h2
  have hD1 : 0 < Real.sqrt (s ^ 2 - k + 1) := Real.sqrt_pos.2 (by linarith)
  have hD2 : 0 < Real.sqrt (s ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have hP : 0 ≤ Real.exp (c * s) * Real.exp (-(c / (2 * s) * k)) :=
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hAB : Real.exp (c * Real.sqrt (s ^ 2 - k)) / Real.sqrt (s ^ 2 - k + 1) ≤
      Real.exp (c * s) / Real.sqrt (s ^ 2 + 1) * (Real.exp (-(c / (2 * s) * k)) * upQ s c k) := by
    have h1 : Real.exp (c * Real.sqrt (s ^ 2 - k)) / Real.sqrt (s ^ 2 - k + 1) ≤
        Real.exp (c * s) * Real.exp (-(c / (2 * s) * k)) * Real.exp (-(c * k ^ 2 / (8 * s ^ 3))) /
          Real.sqrt (s ^ 2 - k + 1) :=
      div_le_div_of_nonneg_right hexp hD1.le
    have e : Real.exp (c * s) / Real.sqrt (s ^ 2 + 1) * (Real.exp (-(c / (2 * s) * k)) * upQ s c k) =
        Real.exp (c * s) * Real.exp (-(c / (2 * s) * k)) * upQ s c k / Real.sqrt (s ^ 2 + 1) := by
      ring
    rw [e]
    refine h1.trans ?_
    rw [div_le_div_iff₀ hD1 hD2]
    nlinarith [mul_le_mul_of_nonneg_left hkey hP]
  calc σ * (Real.exp (c * Real.sqrt (s ^ 2 - k)) / Real.sqrt (s ^ 2 - k + 1))
      ≤ σ * (Real.exp (c * s) / Real.sqrt (s ^ 2 + 1) *
          (Real.exp (-(c / (2 * s) * k)) * upQ s c k)) := mul_le_mul_of_nonneg_left hAB hσ
    _ = Real.exp (c * s) / Real.sqrt (s ^ 2 + 1) *
          (σ * Real.exp (-(c / (2 * s) * k)) * upQ s c k) := by ring

end RingCSP.SumSq2
