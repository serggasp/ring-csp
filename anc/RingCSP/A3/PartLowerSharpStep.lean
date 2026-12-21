module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.PartLowerSharpSigma

/-!
# The induction step for `p(n) ≥ e^{c√n − b}/(n+2)` (towards `PartLower 1 b`)

With `g(m) = e^{c√m}/(m+2)`, `s = √n`, `β = c/(2s)`, for `k ≤ n/2`:
`g(n−k)/g(n) ≥ e^{−βk} P(k)`, where `P = plsP s c` is the explicit polynomial
`1 + q₁k − q₂k² − q₃k³ + q₄k⁴ − q₆k⁶` (sharper Taylor bounds for `√(1−u)`, `e^{−x}` to third
order, `1/(1−t) ≥ 1+t+t²`), and `P(k) ≤ 0` for `k > n/2`. Summing with `σ(k)` and the sharp
`S_j` bounds of `PartLowerSharpSigma`, the order-`s` terms cancel and the constant term is
`1/24 + 2/c² ≈ 0.35 > 0`, which absorbs the `O(1/s)` errors for `n ≥ 10^10`.
-/

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

private lemma pls_c_sq : cHR ^ 2 = 2 * Real.pi ^ 2 / 3 := by
  unfold cHR; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

private lemma pls_c_bounds : 2 ≤ cHR ∧ cHR ≤ 3 := by
  have h := pls_c_sq
  have hp := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  have hc0 : 0 ≤ cHR := by unfold cHR; positivity
  constructor <;> nlinarith

private lemma pls_exp_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  let f (t : ℝ) : ℝ := (1 - t + t ^ 2 / 2 - t ^ 3 / 6) * Real.exp t
  have hderiv (t : ℝ) : deriv f t = -(t ^ 3 / 6) * Real.exp t := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    rw [hderiv]
    have : 0 < t := ht
    have := Real.exp_pos t
    have : 0 ≤ t ^ 3 / 6 * Real.exp t := by positivity
    linarith
  have h0 : f x ≤ f 0 := hmono (by simp) (by simpa using hx) hx
  simp only [f] at h0
  norm_num at h0
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos x)]
  linarith

private lemma pls_sqrt_aux (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    1 - u / 2 - u ^ 2 / 8 - u ^ 3 / 16 - u ^ 4 / 8 ≤ Real.sqrt (1 - u) := by
  have hb : 0 ≤ 44 - 36 * u - 9 * u ^ 2 - 4 * u ^ 3 - 4 * u ^ 4 := by
    have : u ^ 2 ≤ 1 / 4 := by nlinarith
    have : u ^ 3 ≤ 1 / 8 := by nlinarith
    have : u ^ 4 ≤ 1 / 16 := by nlinarith
    nlinarith
  have hsq : (1 - u / 2 - u ^ 2 / 8 - u ^ 3 / 16 - u ^ 4 / 8) ^ 2 ≤ 1 - u := by
    have : 1 - u - (1 - u / 2 - u ^ 2 / 8 - u ^ 3 / 16 - u ^ 4 / 8) ^ 2 =
        u ^ 4 * (44 - 36 * u - 9 * u ^ 2 - 4 * u ^ 3 - 4 * u ^ 4) / 256 := by ring
    have : 0 ≤ u ^ 4 * (44 - 36 * u - 9 * u ^ 2 - 4 * u ^ 3 - 4 * u ^ 4) / 256 := by positivity
    linarith
  calc _ ≤ |1 - u / 2 - u ^ 2 / 8 - u ^ 3 / 16 - u ^ 4 / 8| := le_abs_self _
    _ = Real.sqrt ((1 - u / 2 - u ^ 2 / 8 - u ^ 3 / 16 - u ^ 4 / 8) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (1 - u) := Real.sqrt_le_sqrt hsq

private lemma pls_sqrt_sub (s k : ℝ) (hs : 0 < s) (hk0 : 0 ≤ k) (hk : 2 * k ≤ s ^ 2) :
    s - k / (2 * s) - k ^ 2 / (8 * s ^ 3) - k ^ 3 / (16 * s ^ 5) - k ^ 4 / (8 * s ^ 7) ≤
      Real.sqrt (s ^ 2 - k) := by
  have hrk : s ^ 2 - k = s ^ 2 * (1 - k / s ^ 2) := by field_simp
  rw [hrk, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hL : s - k / (2 * s) - k ^ 2 / (8 * s ^ 3) - k ^ 3 / (16 * s ^ 5) - k ^ 4 / (8 * s ^ 7) =
      s * (1 - (k / s ^ 2) / 2 - (k / s ^ 2) ^ 2 / 8 - (k / s ^ 2) ^ 3 / 16 -
        (k / s ^ 2) ^ 4 / 8) := by
    field_simp
  rw [hL]
  have hu0 : 0 ≤ k / s ^ 2 := div_nonneg hk0 (sq_nonneg s)
  have hu1 : k / s ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact mul_le_mul_of_nonneg_left (pls_sqrt_aux _ hu0 hu1) hs.le

/-- The comparison polynomial. -/
noncomputable def plsP (s c k : ℝ) : ℝ :=
  1 + (1 / s ^ 2 - 2 / s ^ 4) * k - (c / (8 * s ^ 3) - 1 / s ^ 4 + 4 / s ^ 6) * k ^ 2 -
    3 * c / (16 * s ^ 5) * k ^ 3 + (c ^ 2 / (128 * s ^ 6) - 7 * c / (16 * s ^ 7)) * k ^ 4 -
    9 * c ^ 3 / (8192 * s ^ 9) * k ^ 6

/-- The polynomial inequality behind `plsP ≤ E(x) + (t + t²)(1 − x)`, in the variables
`r = k/s²`, `x₁ = ck²/(8s³)`. -/
private lemma pls_abstract (r x1 x t S : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (hx1 : 0 ≤ x1)
    (hS : 4 ≤ S) (hx : x = x1 * (1 + r / 2 + r ^ 2)) (ht1 : r - 2 * r / S ≤ t) (ht2 : t ≤ r) :
    1 + r - 2 * r / S + r ^ 2 - 4 * r ^ 2 / S - x1 - 3 / 2 * x1 * r - 7 / 2 * x1 * r ^ 2 +
        x1 ^ 2 / 2 - 9 / 16 * x1 ^ 3 ≤
      1 - x + x ^ 2 / 2 - x ^ 3 / 6 + t + t ^ 2 - x * t - x * t ^ 2 := by
  have hS0 : 0 < S := by linarith
  set a := 2 * r / S with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ r / 2 := by rw [ha, div_le_iff₀ hS0]; nlinarith
  have har : 4 * r ^ 2 / S = 2 * r * a := by rw [ha]; ring
  have hx_ge : x1 ≤ x := by rw [hx]; nlinarith
  have hx_le : x ≤ 3 / 2 * x1 := by
    have : r / 2 + r ^ 2 ≤ 1 / 2 := by nlinarith
    rw [hx]; nlinarith [mul_le_mul_of_nonneg_left this hx1]
  have hx0 : 0 ≤ x := by linarith
  have e1 : x1 ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hx1 hx_ge 2
  have e2 : x ^ 3 ≤ (3 / 2 * x1) ^ 3 := pow_le_pow_left₀ hx0 hx_le 3
  have ht0 : 0 ≤ r - a := by linarith
  have e4 : (r - a) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ht0 ht1 2
  have ht0' : 0 ≤ t := by linarith
  have e5 : x * t ≤ x * r := mul_le_mul_of_nonneg_left ht2 hx0
  have e5' : x * r ≤ x1 * r + x1 * r ^ 2 := by
    rw [hx]
    have : x1 * r ^ 3 ≤ x1 * (r ^ 2 / 2) := by
      apply mul_le_mul_of_nonneg_left _ hx1; nlinarith
    nlinarith
  have e6 : t ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ht0' ht2 2
  have e6' : x * t ^ 2 ≤ 3 / 2 * x1 * r ^ 2 := by
    calc x * t ^ 2 ≤ x * r ^ 2 := mul_le_mul_of_nonneg_left e6 hx0
      _ ≤ 3 / 2 * x1 * r ^ 2 := mul_le_mul_of_nonneg_right hx_le (sq_nonneg r)
  have hxr : x = x1 + x1 * r / 2 + x1 * r ^ 2 := by rw [hx]; ring
  rw [har]
  nlinarith

private lemma pls_poly (s c k : ℝ) (hs : 2 ≤ s) (hc : 0 < c) (hk0 : 0 ≤ k) (hk : 2 * k ≤ s ^ 2) :
    plsP s c k ≤
      1 - (c * k ^ 2 / (8 * s ^ 3) + c * k ^ 3 / (16 * s ^ 5) + c * k ^ 4 / (8 * s ^ 7)) +
        (c * k ^ 2 / (8 * s ^ 3) + c * k ^ 3 / (16 * s ^ 5) + c * k ^ 4 / (8 * s ^ 7)) ^ 2 / 2 -
        (c * k ^ 2 / (8 * s ^ 3) + c * k ^ 3 / (16 * s ^ 5) + c * k ^ 4 / (8 * s ^ 7)) ^ 3 / 6 +
        k / (s ^ 2 + 2) + (k / (s ^ 2 + 2)) ^ 2 -
        (c * k ^ 2 / (8 * s ^ 3) + c * k ^ 3 / (16 * s ^ 5) + c * k ^ 4 / (8 * s ^ 7)) *
          (k / (s ^ 2 + 2)) -
        (c * k ^ 2 / (8 * s ^ 3) + c * k ^ 3 / (16 * s ^ 5) + c * k ^ 4 / (8 * s ^ 7)) *
          (k / (s ^ 2 + 2)) ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hS : (4 : ℝ) ≤ s ^ 2 := by nlinarith
  have hr0 : 0 ≤ k / s ^ 2 := by positivity
  have hr1 : k / s ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hx1 : 0 ≤ c * k ^ 2 / (8 * s ^ 3) := by positivity
  have hx : c * k ^ 2 / (8 * s ^ 3) + c * k ^ 3 / (16 * s ^ 5) + c * k ^ 4 / (8 * s ^ 7) =
      c * k ^ 2 / (8 * s ^ 3) * (1 + k / s ^ 2 / 2 + (k / s ^ 2) ^ 2) := by
    field_simp; ring
  have ht2 : k / (s ^ 2 + 2) ≤ k / s ^ 2 :=
    div_le_div_of_nonneg_left hk0 (by positivity) (by linarith)
  have ht1 : k / s ^ 2 - 2 * (k / s ^ 2) / s ^ 2 ≤ k / (s ^ 2 + 2) := by
    rw [show k / s ^ 2 - 2 * (k / s ^ 2) / s ^ 2 = k * (s ^ 2 - 2) / (s ^ 2 * s ^ 2) by
      field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hk0 (by positivity : (0 : ℝ) ≤ 4)]
  have hA := pls_abstract (k / s ^ 2) (c * k ^ 2 / (8 * s ^ 3)) _ (k / (s ^ 2 + 2)) (s ^ 2)
    hr0 hr1 hx1 hS hx ht1 ht2
  have hP : plsP s c k = 1 + k / s ^ 2 - 2 * (k / s ^ 2) / s ^ 2 + (k / s ^ 2) ^ 2 -
      4 * (k / s ^ 2) ^ 2 / s ^ 2 - c * k ^ 2 / (8 * s ^ 3) -
      3 / 2 * (c * k ^ 2 / (8 * s ^ 3)) * (k / s ^ 2) -
      7 / 2 * (c * k ^ 2 / (8 * s ^ 3)) * (k / s ^ 2) ^ 2 + (c * k ^ 2 / (8 * s ^ 3)) ^ 2 / 2 -
      9 / 16 * (c * k ^ 2 / (8 * s ^ 3)) ^ 3 := by
    unfold plsP; field_simp; ring
  rw [hP]
  exact hA

/-- `P(k) ≤ 0` once `2k > s²`. -/
private lemma pls_neg (s c k : ℝ) (hs : 1 ≤ s) (hc : 0 < c) (hw : 200 ≤ c * s)
    (hk : s ^ 2 < 2 * k) : plsP s c k ≤ 0 := by
  have hs0 : 0 < s := by linarith
  set r := k / s ^ 2 with hr
  have hkr : k = r * s ^ 2 := by rw [hr]; field_simp
  have hr2 : 1 / 2 < r := by rw [hr, lt_div_iff₀ (by positivity)]; linarith
  set w := c * s with hwdef
  have hP : plsP s c k = 1 + r - 2 * r / s ^ 2 - (w / 8 - 1 + 4 / s ^ 2) * r ^ 2 -
      3 * w / 16 * r ^ 3 + (w ^ 2 / 128 - 7 * w / 16) * r ^ 4 - 9 * w ^ 3 / 8192 * r ^ 6 := by
    rw [hkr, hwdef]; unfold plsP; field_simp; ring
  rw [hP]
  have hr0 : 0 < r := by linarith
  have h1 : 0 ≤ 2 * r / s ^ 2 := by positivity
  have h2 : 0 ≤ 4 / s ^ 2 * r ^ 2 := by positivity
  have h3 : 0 ≤ 3 * w / 16 * r ^ 3 := by positivity
  have h4 : 0 ≤ 7 * w / 16 * r ^ 4 := by positivity
  have hrr : 1 / 4 < r ^ 2 := by nlinarith
  have h5 : w ^ 2 / 128 * r ^ 4 ≤ 9 * w ^ 3 / 8192 * r ^ 6 := by
    have : 9 * w ^ 3 / 8192 * r ^ 6 - w ^ 2 / 128 * r ^ 4 =
        w ^ 2 * r ^ 4 / 8192 * (9 * w * r ^ 2 - 64) := by ring
    have : 0 ≤ 9 * w * r ^ 2 - 64 := by nlinarith
    have : 0 ≤ w ^ 2 * r ^ 4 / 8192 * (9 * w * r ^ 2 - 64) := by positivity
    linarith
  have h6 : 1 + r + r ^ 2 ≤ w / 8 * r ^ 2 := by nlinarith
  have : (w / 8 - 1 + 4 / s ^ 2) * r ^ 2 = w / 8 * r ^ 2 - r ^ 2 + 4 / s ^ 2 * r ^ 2 := by ring
  have : (w ^ 2 / 128 - 7 * w / 16) * r ^ 4 = w ^ 2 / 128 * r ^ 4 - 7 * w / 16 * r ^ 4 := by ring
  linarith

/-- The pointwise lower bound for `2k ≤ n`. -/
private lemma pls_point (n s c σ k : ℝ) (hs : 2 ≤ s) (hsn : s ^ 2 = n) (hc : 0 < c) (hσ : 0 ≤ σ)
    (hk0 : 0 ≤ k) (hk : 2 * k ≤ n) :
    Real.exp (c * s) / (n + 2) * (σ * Real.exp (-(c / (2 * s) * k)) * plsP s c k)
      ≤ σ * (Real.exp (c * Real.sqrt (n - k)) / (n - k + 2)) := by
  have hs0 : 0 < s := by linarith
  have hn0 : 0 < n := by rw [← hsn]; positivity
  have h1 := pls_sqrt_sub s k hs0 hk0 (by rw [hsn]; exact hk)
  rw [hsn] at h1
  set x := c * k ^ 2 / (8 * s ^ 3) + c * k ^ 3 / (16 * s ^ 5) + c * k ^ 4 / (8 * s ^ 7) with hx
  have hx0 : 0 ≤ x := by positivity
  have e1 : c * s - c / (2 * s) * k - x ≤ c * Real.sqrt (n - k) := by
    have := mul_le_mul_of_nonneg_left h1 hc.le
    have eq : c * (s - k / (2 * s) - k ^ 2 / (8 * s ^ 3) - k ^ 3 / (16 * s ^ 5) -
        k ^ 4 / (8 * s ^ 7)) = c * s - c / (2 * s) * k - x := by rw [hx]; field_simp; ring
    linarith
  have e2 : Real.exp (c * s) * Real.exp (-(c / (2 * s) * k)) * Real.exp (-x) ≤
      Real.exp (c * Real.sqrt (n - k)) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have e3 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have e3' := pls_exp_cubic hx0
  set t := k / (s ^ 2 + 2) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by rw [ht, div_lt_one (by positivity)]; nlinarith
  set R := (n + 2) / (n - k + 2) with hR
  have hden : 0 < n - k + 2 := by linarith
  have e4 : 1 + t + t ^ 2 ≤ R := by
    have h1t : 1 - t = (n - k + 2) / (n + 2) := by
      rw [ht, hsn]; field_simp; ring
    have hRt : R = 1 / (1 - t) := by
      rw [h1t, hR, one_div_div]
    rw [hRt, le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg ht0 3]
  have hP : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + t + t ^ 2 - x * t - x * t ^ 2 ≤
      Real.exp (-x) * R := by
    have hE := Real.exp_pos (-x)
    have : Real.exp (-x) * (1 + t + t ^ 2) ≤ Real.exp (-x) * R :=
      mul_le_mul_of_nonneg_left e4 hE.le
    have : (t + t ^ 2) * (1 - x) ≤ (t + t ^ 2) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_left e3 (by positivity)
    nlinarith
  have hbr := pls_poly s c k hs hc hk0 (by rw [hsn]; exact hk)
  rw [← hx, ← ht] at hbr
  have hfac : 0 ≤ Real.exp (c * s) / (n + 2) * (σ * Real.exp (-(c / (2 * s) * k))) := by
    positivity
  calc Real.exp (c * s) / (n + 2) * (σ * Real.exp (-(c / (2 * s) * k)) * plsP s c k)
      = Real.exp (c * s) / (n + 2) * (σ * Real.exp (-(c / (2 * s) * k))) * plsP s c k := by
        ring
    _ ≤ Real.exp (c * s) / (n + 2) * (σ * Real.exp (-(c / (2 * s) * k))) *
        (Real.exp (-x) * R) := mul_le_mul_of_nonneg_left (hbr.trans hP) hfac
    _ = σ * (Real.exp (c * s) * Real.exp (-(c / (2 * s) * k)) * Real.exp (-x) / (n - k + 2)) := by
        rw [hR]; field_simp
    _ ≤ σ * (Real.exp (c * Real.sqrt (n - k)) / (n - k + 2)) := by
        gcongr

/-- The final numerical inequality. -/
private lemma pls_final (s c S0 S1 S2 S3 S4 S6 : ℝ) (hs : 100000 ≤ s) (hc2 : 2 ≤ c)
    (h0 : s ^ 2 - s / c + 1 / 24 - 1 / 1000 ≤ S0)
    (h1 : 4 * s ^ 3 / c - 2 * s ^ 2 / c ^ 2 - 2 * s / c ≤ S1)
    (h2 : S2 ≤ 24 * s ^ 4 / c ^ 2 - 8 * s ^ 3 / c ^ 3 + 8 * s ^ 3 / (10000 * c ^ 3))
    (h3 : S3 ≤ 192 * s ^ 5 / c ^ 3)
    (h4 : 1920 * s ^ 6 / c ^ 4 - 416 * s ^ 5 / c ^ 5 ≤ S4)
    (h6 : S6 ≤ 720 * (4 * s / c) ^ 6 * (4 * s ^ 2 + 1 / 24)) :
    s ^ 2 ≤ S0 + (1 / s ^ 2 - 2 / s ^ 4) * S1 - (c / (8 * s ^ 3) - 1 / s ^ 4 + 4 / s ^ 6) * S2 -
      3 * c / (16 * s ^ 5) * S3 + (c ^ 2 / (128 * s ^ 6) - 7 * c / (16 * s ^ 7)) * S4 -
      9 * c ^ 3 / (8192 * s ^ 9) * S6 := by
  have hs0 : 0 < s := by linarith
  have hc0 : 0 < c := by linarith
  have hcs : 200000 ≤ c * s := by nlinarith
  -- coefficients
  have hq1 : 0 ≤ 1 / s ^ 2 - 2 / s ^ 4 := by
    have : 2 ≤ s ^ 2 := by nlinarith
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hq2 : 0 ≤ c / (8 * s ^ 3) - 1 / s ^ 4 + 4 / s ^ 6 := by
    have : 1 / s ^ 4 ≤ c / (8 * s ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 < s ^ 3 := by positivity
      nlinarith
    have : 0 ≤ 4 / s ^ 6 := by positivity
    linarith
  have hq4 : 0 ≤ c ^ 2 / (128 * s ^ 6) - 7 * c / (16 * s ^ 7) := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < c * s ^ 6 := by positivity
    nlinarith
  -- atoms
  set A := 1 / (c * s) with hA
  set B := 1 / (c ^ 3 * s) with hB
  set D := 1 / (c ^ 2 * s ^ 2) with hD
  set E := 1 / (c ^ 3 * s ^ 3) with hE
  set G := 1 / c ^ 2 with hG
  have hA1 : A ≤ 1 / 200000 := by
    rw [hA]; exact one_div_le_one_div_of_le (by norm_num) hcs
  have hB1 : B ≤ 1 / 800000 := by
    rw [hB]; apply one_div_le_one_div_of_le (by norm_num)
    have : 4 ≤ c ^ 2 := by nlinarith
    nlinarith
  have hD0 : 0 ≤ D := by positivity
  have hD1 : D ≤ 1 / 10 ^ 10 := by
    rw [hD]; apply one_div_le_one_div_of_le (by norm_num)
    have : (c * s) ^ 2 = c ^ 2 * s ^ 2 := by ring
    nlinarith
  have hE0 : 0 ≤ E := by positivity
  have hE1 : E ≤ 1 / 10 ^ 10 := by
    rw [hE]; apply one_div_le_one_div_of_le (by norm_num)
    have : (c * s) ^ 3 = c ^ 3 * s ^ 3 := by ring
    have : (200000 : ℝ) ^ 3 ≤ (c * s) ^ 3 := pow_le_pow_left₀ (by norm_num) hcs 3
    nlinarith
  have hG0 : 0 < G := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  -- term 1
  have t1 : 4 * s / c - 2 * G - 10 * A ≤ (1 / s ^ 2 - 2 / s ^ 4) * S1 := by
    have e : (1 / s ^ 2 - 2 / s ^ 4) * (4 * s ^ 3 / c - 2 * s ^ 2 / c ^ 2 - 2 * s / c) =
        4 * s / c - 2 * G - 10 * A + 4 * D + 4 / (c * s ^ 3) := by
      rw [hG, hA, hD]; field_simp; ring
    have : 0 ≤ 4 / (c * s ^ 3) := by positivity
    have := mul_le_mul_of_nonneg_left h1 hq1
    linarith
  -- term 2
  have t2 : (c / (8 * s ^ 3) - 1 / s ^ 4 + 4 / s ^ 6) * S2 ≤
      3 * s / c - 25 * G + G / 10000 + 8 * B + 96 * D := by
    have e : (c / (8 * s ^ 3) - 1 / s ^ 4 + 4 / s ^ 6) *
        (24 * s ^ 4 / c ^ 2 - 8 * s ^ 3 / c ^ 3 + 8 * s ^ 3 / (10000 * c ^ 3)) =
        3 * s / c - 25 * G + G / 10000 + 8 * B - 8 * B / 10000 + 96 * D - 32 * E +
          32 * E / 10000 := by
      rw [hG, hB, hD, hE]; field_simp; ring
    have := mul_le_mul_of_nonneg_left h2 hq2
    linarith
  -- term 3
  have t3 : 3 * c / (16 * s ^ 5) * S3 ≤ 36 * G := by
    have e : 3 * c / (16 * s ^ 5) * (192 * s ^ 5 / c ^ 3) = 36 * G := by
      rw [hG]; field_simp; ring
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 3 * c / (16 * s ^ 5))
    linarith
  -- term 4
  have t4 : 15 * G - 844 * B ≤ (c ^ 2 / (128 * s ^ 6) - 7 * c / (16 * s ^ 7)) * S4 := by
    have e : (c ^ 2 / (128 * s ^ 6) - 7 * c / (16 * s ^ 7)) *
        (1920 * s ^ 6 / c ^ 4 - 416 * s ^ 5 / c ^ 5) =
        15 * G - 3.25 * B - 840 * B + 182 / (c ^ 4 * s ^ 2) := by
      rw [hG, hB]; field_simp; ring
    have : 0 ≤ 182 / (c ^ 4 * s ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left h4 hq4
    linarith
  -- term 6
  have t6 : 9 * c ^ 3 / (8192 * s ^ 9) * S6 ≤ 12960 * B + 135 * E := by
    have e : 9 * c ^ 3 / (8192 * s ^ 9) * (720 * (4 * s / c) ^ 6 * (4 * s ^ 2 + 1 / 24)) =
        12960 * B + 135 * E := by
      rw [hB, hE]; field_simp; ring
    have := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 9 * c ^ 3 / (8192 * s ^ 9))
    linarith
  have hsc : s / c = s * (1 / c) := by ring
  have h4s : 4 * s / c = 4 * (s / c) := by ring
  have h3s : 3 * s / c = 3 * (s / c) := by ring
  rw [h4s] at t1
  rw [h3s] at t2
  linarith

set_option maxHeartbeats 800000 in
open ArithmeticFunction in
/-- The induction step for `g(m) = e^{c√m}/(m+2)`, `n ≥ 10^10`. -/
theorem sharp_step (n : ℕ) (hn : 10 ^ 10 ≤ n) :
    (n : ℝ) * (Real.exp (cHR * Real.sqrt n) / ((n : ℝ) + 2)) ≤
      ∑ k ∈ Finset.Icc 1 n, (sigma 1 k : ℝ) *
        (Real.exp (cHR * Real.sqrt ((n - k : ℕ) : ℝ)) / (((n - k : ℕ) : ℝ) + 2)) := by
  obtain ⟨hc2, hc3⟩ := pls_c_bounds
  have hcsq := pls_c_sq
  set c := cHR with hc
  have hc0 : 0 < c := by linarith
  have hnr : (10 ^ 10 : ℝ) ≤ n := by exact_mod_cast hn
  set s := Real.sqrt (n : ℝ) with hs_def
  have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hsnn : 0 ≤ s := Real.sqrt_nonneg _
  have hs : 100000 ≤ s := by nlinarith
  have hs0 : 0 < s := by linarith
  have hcs : 200 ≤ c * s := by nlinarith
  set β := c / (2 * s) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one (by positivity)]; linarith
  have hβi : β⁻¹ = 2 * s / c := by rw [hβ, inv_div]
  set q1 := 1 / s ^ 2 - 2 / s ^ 4 with hq1
  set q2 := c / (8 * s ^ 3) - 1 / s ^ 4 + 4 / s ^ 6 with hq2
  set q3 := 3 * c / (16 * s ^ 5) with hq3
  set q4 := c ^ 2 / (128 * s ^ 6) - 7 * c / (16 * s ^ 7) with hq4
  set q6 := 9 * c ^ 3 / (8192 * s ^ 9) with hq6
  set F := Real.exp (c * s) / ((n : ℝ) + 2) with hF
  have hF0 : 0 ≤ F := by positivity
  have m0 := sharpS_summable 0 hβ0
  have m1 := sharpS_summable 1 hβ0
  have m2 := sharpS_summable 2 hβ0
  have m3 := sharpS_summable 3 hβ0
  have m4 := sharpS_summable 4 hβ0
  have m6 := sharpS_summable 6 hβ0
  have M1 := m0.add (m1.mul_left q1)
  have M2 := M1.sub (m2.mul_left q2)
  have M3 := M2.sub (m3.mul_left q3)
  have M4 := M3.add (m4.mul_left q4)
  set h : ℕ → ℝ := fun k => (sigma 1 k : ℝ) * (k : ℝ) ^ 0 * Real.exp (-(β * k)) +
    q1 * ((sigma 1 k : ℝ) * (k : ℝ) ^ 1 * Real.exp (-(β * k))) -
    q2 * ((sigma 1 k : ℝ) * (k : ℝ) ^ 2 * Real.exp (-(β * k))) -
    q3 * ((sigma 1 k : ℝ) * (k : ℝ) ^ 3 * Real.exp (-(β * k))) +
    q4 * ((sigma 1 k : ℝ) * (k : ℝ) ^ 4 * Real.exp (-(β * k))) -
    q6 * ((sigma 1 k : ℝ) * (k : ℝ) ^ 6 * Real.exp (-(β * k))) with hh
  have hhs : Summable h := M4.sub (m6.mul_left q6)
  have htsum : ∑' k, h k = sharpS 0 β + q1 * sharpS 1 β - q2 * sharpS 2 β - q3 * sharpS 3 β +
      q4 * sharpS 4 β - q6 * sharpS 6 β := by
    simp only [sharpS]
    rw [hh, Summable.tsum_sub M4 (m6.mul_left q6), Summable.tsum_add M3 (m4.mul_left q4),
      Summable.tsum_sub M2 (m3.mul_left q3), Summable.tsum_sub M1 (m2.mul_left q2),
      Summable.tsum_add m0 (m1.mul_left q1), tsum_mul_left, tsum_mul_left, tsum_mul_left,
      tsum_mul_left, tsum_mul_left]
  have hform : ∀ k : ℕ, h k = (sigma 1 k : ℝ) * Real.exp (-(c / (2 * s) * k)) *
      plsP s c k := by
    intro k; rw [hh]; unfold plsP; ring
  have hpi : Real.pi ^ 2 = 3 * c ^ 2 / 2 := by rw [hcsq]; ring
  have k0 : (n : ℝ) ≤ ∑' k, h k := by
    rw [htsum, ← hs2]
    apply pls_final s c _ _ _ _ _ _ hs hc2
    · have := sharpS0_lower β hβ0 hβ1
      have e0 : Real.pi ^ 2 / 6 * (β⁻¹) ^ 2 - 1 / 2 * β⁻¹ + 1 / 24 - 1 / 1000 =
          s ^ 2 - s / c + 1 / 24 - 1 / 1000 := by rw [hpi, hβi]; field_simp; ring
      linarith
    · have := sharpS1_lower β hβ0 hβ1
      have e0 : Real.pi ^ 2 / 3 * (β⁻¹) ^ 3 - 1 / 2 * (β⁻¹) ^ 2 - β⁻¹ =
          4 * s ^ 3 / c - 2 * s ^ 2 / c ^ 2 - 2 * s / c := by rw [hpi, hβi]; field_simp; ring
      linarith
    · have := sharpS2_upper β hβ0 hβ1
      have e0 : Real.pi ^ 2 * (β⁻¹) ^ 4 - (β⁻¹) ^ 3 + (β⁻¹) ^ 3 / 10000 =
          24 * s ^ 4 / c ^ 2 - 8 * s ^ 3 / c ^ 3 + 8 * s ^ 3 / (10000 * c ^ 3) := by
        rw [hpi, hβi]; field_simp; ring
      linarith
    · have := sharpS3_upper β hβ0 hβ1
      have e0 : 4 * Real.pi ^ 2 * (β⁻¹) ^ 5 = 192 * s ^ 5 / c ^ 3 := by
        rw [hpi, hβi]; field_simp; ring
      linarith
    · have := sharpS4_lower β hβ0 hβ1
      have e0 : 20 * Real.pi ^ 2 * (β⁻¹) ^ 6 - 13 * (β⁻¹) ^ 5 =
          1920 * s ^ 6 / c ^ 4 - 416 * s ^ 5 / c ^ 5 := by
        rw [hpi, hβi]; field_simp; ring
      linarith
    · have h6 := sharpS_high 6 hβ0
      have hb2 : 0 < β / 2 := by positivity
      have h0u := sharpS0_upper (β / 2) hb2
      have hb2i : (β / 2)⁻¹ = 4 * s / c := by rw [hβ]; field_simp; ring
      have e0 : Real.pi ^ 2 / 6 * ((β / 2)⁻¹) ^ 2 + 1 / 24 = 4 * s ^ 2 + 1 / 24 := by
        rw [hpi, hb2i]; field_simp; ring
      have hf : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [hf, hβi] at h6
      have h2s : 2 * (2 * s / c) = 4 * s / c := by ring
      rw [h2s] at h6
      have := mul_le_mul_of_nonneg_left (h0u.trans e0.le)
        (by positivity : (0 : ℝ) ≤ 720 * (4 * s / c) ^ 6)
      linarith
  have hneg : ∀ k : ℕ, n < 2 * k → h k ≤ 0 := by
    intro k hk
    rw [hform]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply pls_neg s c k (by linarith) hc0 hcs
    rw [hs2]; exact_mod_cast hk
  have k1 : ∑' k, h k ≤ ∑ k ∈ Finset.range (n + 1), h k := by
    rw [← hhs.sum_add_tsum_nat_add (n + 1)]
    have : ∑' i : ℕ, h (i + (n + 1)) ≤ 0 := tsum_nonpos fun i => hneg _ (by omega)
    linarith
  have k2 : ∑ k ∈ Finset.range (n + 1), h k = ∑ k ∈ Finset.Icc 1 n, h k := by
    symm
    apply Finset.sum_subset
    · intro x hx; simp only [Finset.mem_Icc] at hx; simp only [Finset.mem_range]; omega
    · intro x hxr hx
      have : x = 0 := by
        simp only [Finset.mem_range] at hxr
        simp only [Finset.mem_Icc, not_and_or] at hx; omega
      subst this; simp [hh]
  have k3 : ∀ k ∈ Finset.Icc 1 n, F * h k ≤ (sigma 1 k : ℝ) *
      (Real.exp (c * Real.sqrt ((n - k : ℕ) : ℝ)) / (((n - k : ℕ) : ℝ) + 2)) := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [Nat.cast_sub hkn]
    by_cases h2k : 2 * k ≤ n
    · rw [hform, hF]
      exact pls_point n s c _ k (by linarith) hs2 hc0 (by positivity) (by positivity)
        (by exact_mod_cast h2k)
    · have : h k ≤ 0 := hneg k (by omega)
      have h1 : F * h k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hF0 this
      have hkr : (k : ℝ) ≤ n := by exact_mod_cast hkn
      have : 0 ≤ (sigma 1 k : ℝ) *
          (Real.exp (c * Real.sqrt ((n : ℝ) - k)) / ((n : ℝ) - k + 2)) := by
        apply mul_nonneg (by positivity)
        apply div_nonneg (Real.exp_pos _).le (by linarith)
      linarith
  calc (n : ℝ) * F ≤ (∑' k, h k) * F := mul_le_mul_of_nonneg_right k0 hF0
    _ ≤ (∑ k ∈ Finset.Icc 1 n, h k) * F := by rw [← k2]; exact mul_le_mul_of_nonneg_right k1 hF0
    _ = ∑ k ∈ Finset.Icc 1 n, F * h k := by rw [Finset.sum_mul]; simp only [mul_comm]
    _ ≤ _ := Finset.sum_le_sum k3

end RingCSP.A3
