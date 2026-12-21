module

public import RingCSP.A3.A3Defs
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Sharp bounds for `S_j(β) = Σ σ(k) k^j e^{−βk}`, `j ≤ 4` (for `PartLower 1 b`)

The machinery (exact `E₂` transformation law and its first derivatives) is copied from
`SigmaSums.lean` (where it is private), with the prefix `shs_`; one more derivative (`shs_I4`) is
added. Public results: `sharpS0_lower` (with the constant `1/24`), `sharpS0_upper`,
`sharpS1_lower`, `sharpS2_upper` (with the second-order term `−1/β³`), `sharpS3_upper`,
`sharpS4_lower`, and the crude `sharpS_high` (`S_j(β) ≤ j! (2/β)^j S_0(β/2)`).
-/

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

open ArithmeticFunction in
/-- `S_j(β) = Σ_k σ(k) k^j e^{-βk}`. -/
noncomputable def sharpS (j : ℕ) (β : ℝ) : ℝ :=
  ∑' k : ℕ, (sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(β * k))

open ArithmeticFunction in
private lemma shs_sigma_le (k : ℕ) : (sigma 1 k : ℝ) ≤ (k : ℝ) ^ 2 := by
  have : sigma 1 k ≤ k * k := by
    rw [sigma_one_apply]
    calc ∑ d ∈ k.divisors, d ≤ ∑ _d ∈ k.divisors, k :=
          Finset.sum_le_sum (fun d hd => Nat.divisor_le hd)
      _ = k.divisors.card * k := by simp
      _ ≤ k * k := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self k)
  have h2 : ((sigma 1 k : ℕ) : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at h2
  nlinarith

open ArithmeticFunction in
private lemma shs_term_le (j k : ℕ) (β : ℝ) :
    (sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(β * k)) ≤
      (k : ℝ) ^ (j + 2) * Real.exp (-β * k) := by
  have := shs_sigma_le k
  rw [neg_mul]
  calc (sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(β * k))
      ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ j * Real.exp (-(β * k)) := by gcongr
    _ = _ := by ring

open ArithmeticFunction in
private lemma shs_summable (j : ℕ) {β : ℝ} (hβ : 0 < β) :
    Summable (fun k : ℕ => (sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(β * k))) :=
  (Real.summable_pow_mul_exp_neg_nat_mul (j + 2) hβ).of_nonneg_of_le
    (fun k => by positivity) (fun k => shs_term_le j k β)

private lemma sharpS_nonneg (j : ℕ) (β : ℝ) : 0 ≤ sharpS j β :=
  tsum_nonneg (fun k => by positivity)

open ArithmeticFunction in
private lemma sharpS_hasDerivAt (j : ℕ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (sharpS j) (-sharpS (j + 1) β) β := by
  have hb2 : 0 < β / 2 := by positivity
  have key := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (F := ℝ) (t := Set.Ioi (β / 2))
    (y₀ := β) (y := β)
    (g := fun k (y : ℝ) => (sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(y * k)))
    (g' := fun k (y : ℝ) => (sigma 1 k : ℝ) * (k : ℝ) ^ j * (Real.exp (-(y * k)) * (-(k : ℝ))))
    (u := fun k : ℕ => (sigma 1 k : ℝ) * (k : ℝ) ^ (j + 1) * Real.exp (-(β / 2 * k)))
    (shs_summable (j + 1) hb2) isOpen_Ioi isPreconnected_Ioi
    (fun k y _ => by
      have := ((hasDerivAt_id y).mul_const (k : ℝ)).neg.exp
      simpa using this.const_mul ((sigma 1 k : ℝ) * (k : ℝ) ^ j))
    (fun k y hy => by
      have hy' : β / 2 < y := hy
      rw [Real.norm_eq_abs, abs_of_nonpos (by
        have : 0 ≤ (sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(y * k)) := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) k])]
      have : Real.exp (-(y * k)) ≤ Real.exp (-(β / 2 * k)) := by
        apply Real.exp_le_exp.mpr
        have := Nat.cast_nonneg (α := ℝ) k
        nlinarith
      calc -((sigma 1 k : ℝ) * (k : ℝ) ^ j * (Real.exp (-(y * k)) * (-(k : ℝ))))
          = (sigma 1 k : ℝ) * (k : ℝ) ^ (j + 1) * Real.exp (-(y * k)) := by ring
        _ ≤ _ := by gcongr)
    (show β ∈ Set.Ioi (β / 2) by simp only [Set.mem_Ioi]; linarith) (shs_summable j hβ)
    (show β ∈ Set.Ioi (β / 2) by simp only [Set.mem_Ioi]; linarith)
  unfold sharpS
  convert key using 1
  rw [← tsum_neg]
  congr 1
  ext k
  ring

open ArithmeticFunction Complex in
private lemma shs_qsum (a : ℝ) (ha : 0 < a) :
    ∑' n : ℕ+, (sigma 1 n : ℂ) * cexp (2 * Real.pi * I * (I * a)) ^ (n : ℕ) =
      ((sharpS 0 (2 * Real.pi * a) : ℝ) : ℂ) := by
  have hq : cexp (2 * Real.pi * I * (I * a)) = ((Real.exp (-(2 * Real.pi * a)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [hq]
  have hs := shs_summable 0 (show 0 < 2 * Real.pi * a by positivity)
  unfold sharpS
  rw [Complex.ofReal_tsum, (Complex.summable_ofReal.mpr hs).tsum_eq_zero_add,
    tsum_pnat_eq_tsum_succ
    (f := fun n : ℕ => (sigma 1 n : ℂ) * ((Real.exp (-(2 * Real.pi * a)) : ℝ) : ℂ) ^ n)]
  simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul, zero_add, Complex.ofReal_zero]
  push_cast
  congr 1
  ext n
  rw [pow_zero, mul_one, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

open ArithmeticFunction Complex in
/-- The transformation law of `E₂` on the imaginary axis:
`S₀(β) = π²/(6β²) − 1/(2β) + 1/24 − (4π²/β²) S₀(4π²/β)`. -/
private lemma shs_ident {β : ℝ} (hβ : 0 < β) :
    sharpS 0 β = Real.pi ^ 2 / (6 * β ^ 2) - 1 / (2 * β) + 1 / 24 -
      4 * Real.pi ^ 2 / β ^ 2 * sharpS 0 (4 * Real.pi ^ 2 / β) := by
  have hpi := Real.pi_pos
  set t : ℝ := β / (2 * Real.pi) with ht_def
  have ht : 0 < t := by positivity
  let z : UpperHalfPlane := ⟨I * t, by simp [ht]⟩
  have h := EisensteinSeries.G2_S_transform z
  rw [EisensteinSeries.G2_eq_tsum_cexp, EisensteinSeries.G2_eq_tsum_cexp, riemannZeta_two] at h
  have hSz : ((ModularGroup.S • z : UpperHalfPlane) : ℂ) = I * ((1 / t : ℝ) : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    have : (z : ℂ) = I * t := rfl
    show (-(z : ℂ))⁻¹ = _
    rw [this]
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    push_cast
    field_simp
    rw [I_sq]
  rw [hSz] at h
  have hz : (z : ℂ) = I * t := rfl
  rw [hz, shs_qsum t ht, shs_qsum (1 / t) (by positivity)] at h
  have e1 : 2 * Real.pi * t = β := by rw [ht_def]; field_simp
  have e2 : 2 * Real.pi * (1 / t) = 4 * Real.pi ^ 2 / β := by rw [ht_def]; field_simp; ring
  rw [e1, e2] at h
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hz2 : ((I * (t : ℂ)) ^ 2)⁻¹ = -(((1 / t ^ 2 : ℝ)) : ℂ) := by
    push_cast
    rw [mul_pow, I_sq]
    field_simp
  have hz1 : -2 * (Real.pi : ℂ) * I / (I * t) = -((2 * Real.pi / t : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [hz2, hz1] at h
  have hreal : Real.pi ^ 2 / 3 - 8 * Real.pi ^ 2 * sharpS 0 β =
      -(1 / t ^ 2) * (Real.pi ^ 2 / 3 - 8 * Real.pi ^ 2 * sharpS 0 (4 * Real.pi ^ 2 / β)) +
        2 * Real.pi / t := by
    have : (((Real.pi ^ 2 / 3 - 8 * Real.pi ^ 2 * sharpS 0 β : ℝ)) : ℂ) =
        ((-(1 / t ^ 2) * (Real.pi ^ 2 / 3 - 8 * Real.pi ^ 2 * sharpS 0 (4 * Real.pi ^ 2 / β)) +
          2 * Real.pi / t : ℝ) : ℂ) := by
      push_cast
      push_cast at h
      linear_combination h
    exact_mod_cast this
  rw [ht_def] at hreal
  field_simp at hreal
  field_simp
  linear_combination (-12) * hreal

private lemma shs_P (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y⁻¹) ^ n) (-(n : ℝ) * (x⁻¹) ^ (n + 1)) x := by
  have h := (hasDerivAt_inv hx.ne').pow n
  convert h using 1
  rw [← inv_pow]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

private lemma shs_L (n j : ℕ) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y⁻¹) ^ n * sharpS j (c * y⁻¹))
      (-(n : ℝ) * (x⁻¹) ^ (n + 1) * sharpS j (c * x⁻¹) +
        c * ((x⁻¹) ^ (n + 2) * sharpS (j + 1) (c * x⁻¹))) x := by
  have hcx : 0 < c * x⁻¹ := by positivity
  have h1 := shs_P n hx
  have h2 : HasDerivAt (fun y : ℝ => sharpS j (c * y⁻¹))
      (-sharpS (j + 1) (c * x⁻¹) * (c * -(x ^ 2)⁻¹)) x := by
    have h3 : HasDerivAt (fun y : ℝ => c * y⁻¹) (c * -(x ^ 2)⁻¹) x :=
      (hasDerivAt_inv hx.ne').const_mul c
    exact HasDerivAt.comp (h₂ := sharpS j) x (sharpS_hasDerivAt j hcx) h3
  convert h1.mul h2 using 1
  rw [← inv_pow]
  ring

/-- `I₀` in the variable `u = x⁻¹`. -/
private lemma shs_I0 {x : ℝ} (hx : 0 < x) :
    sharpS 0 x = Real.pi ^ 2 / 6 * (x⁻¹) ^ 2 - 1 / 2 * (x⁻¹) ^ 1 + 1 / 24 -
      4 * Real.pi ^ 2 * ((x⁻¹) ^ 2 * sharpS 0 (4 * Real.pi ^ 2 * x⁻¹)) := by
  rw [shs_ident hx, div_eq_mul_inv (4 * Real.pi ^ 2) x]
  field_simp

private lemma shs_I1 {x : ℝ} (hx : 0 < x) :
    sharpS 1 x = Real.pi ^ 2 / 3 * (x⁻¹) ^ 3 - 1 / 2 * (x⁻¹) ^ 2 -
      2 * (4 * Real.pi ^ 2) * ((x⁻¹) ^ 3 * sharpS 0 (4 * Real.pi ^ 2 * x⁻¹)) +
      (4 * Real.pi ^ 2) ^ 2 * ((x⁻¹) ^ 4 * sharpS 1 (4 * Real.pi ^ 2 * x⁻¹)) := by
  have hc : 0 < 4 * Real.pi ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => Real.pi ^ 2 / 6 * (y⁻¹) ^ 2 - 1 / 2 * (y⁻¹) ^ 1 + 1 / 24 -
      4 * Real.pi ^ 2 * ((y⁻¹) ^ 2 * sharpS 0 (4 * Real.pi ^ 2 * y⁻¹))) (-sharpS 1 x) x := by
    apply (sharpS_hasDerivAt 0 hx).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (shs_I0 hy).symm
  have h2 := ((((shs_P 2 hx).const_mul (Real.pi ^ 2 / 6)).sub
    ((shs_P 1 hx).const_mul (1 / 2))).add_const (1 / 24)).sub
    ((shs_L 2 0 hc hx).const_mul (4 * Real.pi ^ 2))
  have := h1.unique h2
  push_cast at this
  linear_combination -this

private lemma shs_I2 {x : ℝ} (hx : 0 < x) :
    sharpS 2 x = Real.pi ^ 2 * (x⁻¹) ^ 4 - (x⁻¹) ^ 3 -
      6 * (4 * Real.pi ^ 2) * ((x⁻¹) ^ 4 * sharpS 0 (4 * Real.pi ^ 2 * x⁻¹)) +
      6 * (4 * Real.pi ^ 2) ^ 2 * ((x⁻¹) ^ 5 * sharpS 1 (4 * Real.pi ^ 2 * x⁻¹)) -
      (4 * Real.pi ^ 2) ^ 3 * ((x⁻¹) ^ 6 * sharpS 2 (4 * Real.pi ^ 2 * x⁻¹)) := by
  have hc : 0 < 4 * Real.pi ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => Real.pi ^ 2 / 3 * (y⁻¹) ^ 3 - 1 / 2 * (y⁻¹) ^ 2 -
      2 * (4 * Real.pi ^ 2) * ((y⁻¹) ^ 3 * sharpS 0 (4 * Real.pi ^ 2 * y⁻¹)) +
      (4 * Real.pi ^ 2) ^ 2 * ((y⁻¹) ^ 4 * sharpS 1 (4 * Real.pi ^ 2 * y⁻¹))) (-sharpS 2 x) x := by
    apply (sharpS_hasDerivAt 1 hx).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (shs_I1 hy).symm
  have h2 := ((((shs_P 3 hx).const_mul (Real.pi ^ 2 / 3)).sub
    ((shs_P 2 hx).const_mul (1 / 2))).sub
    ((shs_L 3 0 hc hx).const_mul (2 * (4 * Real.pi ^ 2)))).add
    ((shs_L 4 1 hc hx).const_mul ((4 * Real.pi ^ 2) ^ 2))
  have := h1.unique h2
  push_cast at this
  linear_combination -this

private lemma shs_I3 {x : ℝ} (hx : 0 < x) :
    sharpS 3 x = 4 * Real.pi ^ 2 * (x⁻¹) ^ 5 - 3 * (x⁻¹) ^ 4 -
      24 * (4 * Real.pi ^ 2) * ((x⁻¹) ^ 5 * sharpS 0 (4 * Real.pi ^ 2 * x⁻¹)) +
      36 * (4 * Real.pi ^ 2) ^ 2 * ((x⁻¹) ^ 6 * sharpS 1 (4 * Real.pi ^ 2 * x⁻¹)) -
      12 * (4 * Real.pi ^ 2) ^ 3 * ((x⁻¹) ^ 7 * sharpS 2 (4 * Real.pi ^ 2 * x⁻¹)) +
      (4 * Real.pi ^ 2) ^ 4 * ((x⁻¹) ^ 8 * sharpS 3 (4 * Real.pi ^ 2 * x⁻¹)) := by
  have hc : 0 < 4 * Real.pi ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => Real.pi ^ 2 * (y⁻¹) ^ 4 - (y⁻¹) ^ 3 -
      6 * (4 * Real.pi ^ 2) * ((y⁻¹) ^ 4 * sharpS 0 (4 * Real.pi ^ 2 * y⁻¹)) +
      6 * (4 * Real.pi ^ 2) ^ 2 * ((y⁻¹) ^ 5 * sharpS 1 (4 * Real.pi ^ 2 * y⁻¹)) -
      (4 * Real.pi ^ 2) ^ 3 * ((y⁻¹) ^ 6 * sharpS 2 (4 * Real.pi ^ 2 * y⁻¹))) (-sharpS 3 x) x := by
    apply (sharpS_hasDerivAt 2 hx).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (shs_I2 hy).symm
  have h2 := (((((shs_P 4 hx).const_mul (Real.pi ^ 2)).sub (shs_P 3 hx)).sub
    ((shs_L 4 0 hc hx).const_mul (6 * (4 * Real.pi ^ 2)))).add
    ((shs_L 5 1 hc hx).const_mul (6 * (4 * Real.pi ^ 2) ^ 2))).sub
    ((shs_L 6 2 hc hx).const_mul ((4 * Real.pi ^ 2) ^ 3))
  have := h1.unique h2
  push_cast at this
  linear_combination -this

private lemma shs_I4 {x : ℝ} (hx : 0 < x) :
    sharpS 4 x = 20 * Real.pi ^ 2 * (x⁻¹) ^ 6 - 12 * (x⁻¹) ^ 5 -
      120 * (4 * Real.pi ^ 2) * ((x⁻¹) ^ 6 * sharpS 0 (4 * Real.pi ^ 2 * x⁻¹)) +
      240 * (4 * Real.pi ^ 2) ^ 2 * ((x⁻¹) ^ 7 * sharpS 1 (4 * Real.pi ^ 2 * x⁻¹)) -
      120 * (4 * Real.pi ^ 2) ^ 3 * ((x⁻¹) ^ 8 * sharpS 2 (4 * Real.pi ^ 2 * x⁻¹)) +
      20 * (4 * Real.pi ^ 2) ^ 4 * ((x⁻¹) ^ 9 * sharpS 3 (4 * Real.pi ^ 2 * x⁻¹)) -
      (4 * Real.pi ^ 2) ^ 5 * ((x⁻¹) ^ 10 * sharpS 4 (4 * Real.pi ^ 2 * x⁻¹)) := by
  have hc : 0 < 4 * Real.pi ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => 4 * Real.pi ^ 2 * (y⁻¹) ^ 5 - 3 * (y⁻¹) ^ 4 -
      24 * (4 * Real.pi ^ 2) * ((y⁻¹) ^ 5 * sharpS 0 (4 * Real.pi ^ 2 * y⁻¹)) +
      36 * (4 * Real.pi ^ 2) ^ 2 * ((y⁻¹) ^ 6 * sharpS 1 (4 * Real.pi ^ 2 * y⁻¹)) -
      12 * (4 * Real.pi ^ 2) ^ 3 * ((y⁻¹) ^ 7 * sharpS 2 (4 * Real.pi ^ 2 * y⁻¹)) +
      (4 * Real.pi ^ 2) ^ 4 * ((y⁻¹) ^ 8 * sharpS 3 (4 * Real.pi ^ 2 * y⁻¹))) (-sharpS 4 x) x := by
    apply (sharpS_hasDerivAt 3 hx).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (shs_I3 hy).symm
  have h2 := ((((((shs_P 5 hx).const_mul (4 * Real.pi ^ 2)).sub ((shs_P 4 hx).const_mul 3)).sub
    ((shs_L 5 0 hc hx).const_mul (24 * (4 * Real.pi ^ 2)))).add
    ((shs_L 6 1 hc hx).const_mul (36 * (4 * Real.pi ^ 2) ^ 2))).sub
    ((shs_L 7 2 hc hx).const_mul (12 * (4 * Real.pi ^ 2) ^ 3))).add
    ((shs_L 8 3 hc hx).const_mul ((4 * Real.pi ^ 2) ^ 4))
  have := h1.unique h2
  push_cast at this
  linear_combination -this

private lemma shs_exp9 : Real.exp (-9) ≤ 1 / 7600 := by
  have h1 := Real.exp_one_gt_d9
  have h9 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
  have : (7600 : ℝ) ≤ Real.exp 9 := by
    rw [h9]
    calc (7600 : ℝ) ≤ 2.7182818283 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := by gcongr
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) this

open ArithmeticFunction in
private lemma shs_term_small (j : ℕ) (hj : j ≤ 4) {γ : ℝ} (hγ : 36 ≤ γ) (k : ℕ) :
    γ ^ 6 * ((sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(γ * k))) ≤
      46080 * Real.exp (-9) ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul, mul_zero]
    positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hγ0 : 0 < γ := by linarith
  have hs := shs_sigma_le k
  have hpow : (k : ℝ) ^ 2 * (k : ℝ) ^ j ≤ (k : ℝ) ^ 6 := by
    rw [← pow_add]; exact pow_le_pow_right₀ hk1 (by omega)
  have he := Real.pow_div_factorial_le_exp (γ * k / 2) (by positivity) 6
  have hexp : Real.exp (γ * k / 2) * Real.exp (-(γ * k)) ≤ Real.exp (-9) ^ (k + 1) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have hfac : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfac] at he
  have hE : 0 < Real.exp (-(γ * k)) := Real.exp_pos _
  calc γ ^ 6 * ((sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(γ * k)))
      ≤ γ ^ 6 * ((k : ℝ) ^ 6 * Real.exp (-(γ * k))) := by
        gcongr
        calc (sigma 1 k : ℝ) * (k : ℝ) ^ j ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ j := by gcongr
          _ ≤ _ := hpow
    _ = (γ * k) ^ 6 * Real.exp (-(γ * k)) := by ring
    _ ≤ 46080 * (Real.exp (γ * k / 2) * Real.exp (-(γ * k))) := by
        have : (γ * k) ^ 6 ≤ 46080 * Real.exp (γ * k / 2) := by
          have : (γ * k) ^ 6 = 64 * (γ * k / 2) ^ 6 := by ring
          rw [this]; linarith
        nlinarith
    _ ≤ _ := by gcongr

open ArithmeticFunction in
private lemma shs_small (j : ℕ) (hj : j ≤ 4) {γ : ℝ} (hγ : 36 ≤ γ) :
    γ ^ 6 * sharpS j γ ≤ 7 := by
  have hr := shs_exp9
  have hr0 : 0 ≤ Real.exp (-9) := (Real.exp_pos _).le
  have hr1 : Real.exp (-9) < 1 := by linarith
  have hg : Summable (fun k : ℕ => 46080 * Real.exp (-9) ^ (k + 1)) := by
    have := (summable_geometric_of_lt_one hr0 hr1).mul_left (46080 * Real.exp (-9))
    exact this.congr (fun k => by ring)
  unfold sharpS
  rw [← tsum_mul_left]
  calc ∑' k : ℕ, γ ^ 6 * ((sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(γ * k)))
      ≤ ∑' k : ℕ, 46080 * Real.exp (-9) ^ (k + 1) :=
        ((shs_summable j (by linarith)).mul_left _).tsum_le_tsum (shs_term_small j hj hγ) hg
    _ = 46080 * (Real.exp (-9) * (1 - Real.exp (-9))⁻¹) := by
        rw [tsum_mul_left]
        congr 1
        simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    _ ≤ 7 := by
        rw [← div_eq_mul_inv, ← mul_div_assoc]
        rw [div_le_iff₀ (by linarith)]
        nlinarith

private lemma shs_c36 : 36 ≤ 4 * Real.pi ^ 2 := by
  have := Real.pi_gt_three
  nlinarith

/-- For `0 < β ≤ 1` and `γ = 4π²/β ≥ 36`, `γ^i S_j(γ) ≤ 7/36^{6−i}`. -/
private lemma shs_small' (j : ℕ) (hj : j ≤ 4) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (i : ℕ)
    (hi : i ≤ 6) :
    (4 * Real.pi ^ 2 * β⁻¹) ^ i * sharpS j (4 * Real.pi ^ 2 * β⁻¹) ≤ 7 / 36 ^ (6 - i) := by
  have hu : 1 ≤ β⁻¹ := one_le_inv_iff₀.mpr ⟨hβ0, hβ1⟩
  have hγ : 36 ≤ 4 * Real.pi ^ 2 * β⁻¹ := by
    have := shs_c36; nlinarith
  have h6 := shs_small j hj hγ
  have hS := sharpS_nonneg j (4 * Real.pi ^ 2 * β⁻¹)
  set γ := 4 * Real.pi ^ 2 * β⁻¹
  have hp : (36 : ℝ) ^ (6 - i) * γ ^ i ≤ γ ^ 6 := by
    have : γ ^ 6 = γ ^ (6 - i) * γ ^ i := by rw [← pow_add]; congr 1; omega
    rw [this]
    gcongr
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hp hS]

open ArithmeticFunction in
theorem sharpS_summable (j : ℕ) {β : ℝ} (hβ : 0 < β) :
    Summable (fun k : ℕ => (sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(β * k))) :=
  shs_summable j hβ

theorem sharpS_nonneg' (j : ℕ) (β : ℝ) : 0 ≤ sharpS j β := sharpS_nonneg j β

theorem sharpS0_lower (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    Real.pi ^ 2 / 6 * (β⁻¹) ^ 2 - 1 / 2 * β⁻¹ + 1 / 24 - 1 / 1000 ≤ sharpS 0 β := by
  rw [shs_I0 hβ0]
  have h2 := shs_small' 0 (by norm_num) hβ0 hβ1 2 (by norm_num)
  have hc := shs_c36
  have hS := sharpS_nonneg 0 (4 * Real.pi ^ 2 * β⁻¹)
  set s := sharpS 0 (4 * Real.pi ^ 2 * β⁻¹)
  have : (4 * Real.pi ^ 2 * β⁻¹) ^ 2 * s = 4 * Real.pi ^ 2 * (4 * Real.pi ^ 2 * (β⁻¹ ^ 2 * s)) := by
    ring
  rw [this] at h2
  simp only [Nat.reduceSub] at h2
  have hX : 0 ≤ 4 * Real.pi ^ 2 * (β⁻¹ ^ 2 * s) := by positivity
  nlinarith

theorem sharpS0_upper (β : ℝ) (hβ0 : 0 < β) :
    sharpS 0 β ≤ Real.pi ^ 2 / 6 * (β⁻¹) ^ 2 + 1 / 24 := by
  rw [shs_I0 hβ0]
  have hS := sharpS_nonneg 0 (4 * Real.pi ^ 2 * β⁻¹)
  have : 0 ≤ 4 * Real.pi ^ 2 * (β⁻¹ ^ 2 * sharpS 0 (4 * Real.pi ^ 2 * β⁻¹)) := by positivity
  have : 0 ≤ β⁻¹ := by positivity
  linarith

theorem sharpS1_lower (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    Real.pi ^ 2 / 3 * (β⁻¹) ^ 3 - 1 / 2 * (β⁻¹) ^ 2 - β⁻¹ ≤ sharpS 1 β := by
  rw [shs_I1 hβ0]
  have h2 := shs_small' 0 (by norm_num) hβ0 hβ1 2 (by norm_num)
  have hc := shs_c36
  have hS0 := sharpS_nonneg 0 (4 * Real.pi ^ 2 * β⁻¹)
  have hS1 := sharpS_nonneg 1 (4 * Real.pi ^ 2 * β⁻¹)
  set s := sharpS 0 (4 * Real.pi ^ 2 * β⁻¹)
  have hu : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hX1 : 4 * Real.pi ^ 2 * (β⁻¹ ^ 2 * s) ≤ 1 / 2 := by
    have : (4 * Real.pi ^ 2 * β⁻¹) ^ 2 * s =
        4 * Real.pi ^ 2 * (4 * Real.pi ^ 2 * (β⁻¹ ^ 2 * s)) := by ring
    rw [this] at h2
    simp only [Nat.reduceSub] at h2
    nlinarith
  have hT : 2 * (4 * Real.pi ^ 2) * (β⁻¹ ^ 3 * s) ≤ β⁻¹ := by
    have : 2 * (4 * Real.pi ^ 2) * (β⁻¹ ^ 3 * s) = 2 * β⁻¹ * (4 * Real.pi ^ 2 * (β⁻¹ ^ 2 * s)) := by
      ring
    rw [this]
    nlinarith
  have hP : 0 ≤ (4 * Real.pi ^ 2) ^ 2 * (β⁻¹ ^ 4 * sharpS 1 (4 * Real.pi ^ 2 * β⁻¹)) := by
    positivity
  linarith

theorem sharpS2_upper (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    sharpS 2 β ≤ Real.pi ^ 2 * (β⁻¹) ^ 4 - (β⁻¹) ^ 3 + (β⁻¹) ^ 3 / 10000 := by
  rw [shs_I2 hβ0]
  have h2 := shs_small' 1 (by norm_num) hβ0 hβ1 2 (by norm_num)
  simp only [Nat.reduceSub] at h2
  have hS0 := sharpS_nonneg 0 (4 * Real.pi ^ 2 * β⁻¹)
  have hS2 := sharpS_nonneg 2 (4 * Real.pi ^ 2 * β⁻¹)
  have hu : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hA : 0 ≤ 6 * (4 * Real.pi ^ 2) * (β⁻¹ ^ 4 * sharpS 0 (4 * Real.pi ^ 2 * β⁻¹)) := by
    positivity
  have hB : 0 ≤ (4 * Real.pi ^ 2) ^ 3 * (β⁻¹ ^ 6 * sharpS 2 (4 * Real.pi ^ 2 * β⁻¹)) := by
    positivity
  have hT : 6 * (4 * Real.pi ^ 2) ^ 2 * (β⁻¹ ^ 5 * sharpS 1 (4 * Real.pi ^ 2 * β⁻¹)) ≤
      (β⁻¹) ^ 3 / 10000 := by
    have : 6 * (4 * Real.pi ^ 2) ^ 2 * (β⁻¹ ^ 5 * sharpS 1 (4 * Real.pi ^ 2 * β⁻¹)) =
        6 * β⁻¹ ^ 3 * ((4 * Real.pi ^ 2 * β⁻¹) ^ 2 * sharpS 1 (4 * Real.pi ^ 2 * β⁻¹)) := by ring
    rw [this]
    have hu3 : 0 < β⁻¹ ^ 3 := by positivity
    nlinarith
  linarith

theorem sharpS3_upper (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    sharpS 3 β ≤ 4 * Real.pi ^ 2 * (β⁻¹) ^ 5 := by
  rw [shs_I3 hβ0]
  have h1 := shs_small' 1 (by norm_num) hβ0 hβ1 2 (by norm_num)
  have h3 := shs_small' 3 (by norm_num) hβ0 hβ1 4 (by norm_num)
  norm_num at h1 h3
  have hS0 := sharpS_nonneg 0 (4 * Real.pi ^ 2 * β⁻¹)
  have hS2 := sharpS_nonneg 2 (4 * Real.pi ^ 2 * β⁻¹)
  have hu : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hu1 : 1 ≤ β⁻¹ := one_le_inv_iff₀.mpr ⟨hβ0, hβ1⟩
  have hu4 : 0 < β⁻¹ ^ 4 := by positivity
  have hA : 0 ≤ 24 * (4 * Real.pi ^ 2) * (β⁻¹ ^ 5 * sharpS 0 (4 * Real.pi ^ 2 * β⁻¹)) := by
    positivity
  have hB : 0 ≤ 12 * (4 * Real.pi ^ 2) ^ 3 * (β⁻¹ ^ 7 * sharpS 2 (4 * Real.pi ^ 2 * β⁻¹)) := by
    positivity
  have hT1 : 36 * (4 * Real.pi ^ 2) ^ 2 * (β⁻¹ ^ 6 * sharpS 1 (4 * Real.pi ^ 2 * β⁻¹)) ≤
      β⁻¹ ^ 4 := by
    have : 36 * (4 * Real.pi ^ 2) ^ 2 * (β⁻¹ ^ 6 * sharpS 1 (4 * Real.pi ^ 2 * β⁻¹)) =
        36 * β⁻¹ ^ 4 * ((4 * Real.pi ^ 2 * β⁻¹) ^ 2 * sharpS 1 (4 * Real.pi ^ 2 * β⁻¹)) := by ring
    rw [this]
    nlinarith
  have hT3 : (4 * Real.pi ^ 2) ^ 4 * (β⁻¹ ^ 8 * sharpS 3 (4 * Real.pi ^ 2 * β⁻¹)) ≤
      β⁻¹ ^ 4 := by
    have : (4 * Real.pi ^ 2) ^ 4 * (β⁻¹ ^ 8 * sharpS 3 (4 * Real.pi ^ 2 * β⁻¹)) =
        β⁻¹ ^ 4 * ((4 * Real.pi ^ 2 * β⁻¹) ^ 4 * sharpS 3 (4 * Real.pi ^ 2 * β⁻¹)) := by ring
    rw [this]
    nlinarith
  linarith

theorem sharpS4_lower (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    20 * Real.pi ^ 2 * (β⁻¹) ^ 6 - 13 * (β⁻¹) ^ 5 ≤ sharpS 4 β := by
  rw [shs_I4 hβ0]
  have h0 := shs_small' 0 (by norm_num) hβ0 hβ1 1 (by norm_num)
  have h2 := shs_small' 2 (by norm_num) hβ0 hβ1 3 (by norm_num)
  have h4 := shs_small' 4 (by norm_num) hβ0 hβ1 5 (by norm_num)
  norm_num at h0 h2 h4
  have hS1 := sharpS_nonneg 1 (4 * Real.pi ^ 2 * β⁻¹)
  have hS3 := sharpS_nonneg 3 (4 * Real.pi ^ 2 * β⁻¹)
  have hu : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hu5 : 0 < β⁻¹ ^ 5 := by positivity
  have hA : 0 ≤ 240 * (4 * Real.pi ^ 2) ^ 2 * (β⁻¹ ^ 7 * sharpS 1 (4 * Real.pi ^ 2 * β⁻¹)) := by
    positivity
  have hB : 0 ≤ 20 * (4 * Real.pi ^ 2) ^ 4 * (β⁻¹ ^ 9 * sharpS 3 (4 * Real.pi ^ 2 * β⁻¹)) := by
    positivity
  set γ := 4 * Real.pi ^ 2 * β⁻¹ with hγ
  have e0 : 120 * (4 * Real.pi ^ 2) * (β⁻¹ ^ 6 * sharpS 0 γ) =
      120 * β⁻¹ ^ 5 * (γ * sharpS 0 γ) := by rw [hγ]; ring
  have e2 : 120 * (4 * Real.pi ^ 2) ^ 3 * (β⁻¹ ^ 8 * sharpS 2 γ) =
      120 * β⁻¹ ^ 5 * (γ ^ 3 * sharpS 2 γ) := by rw [hγ]; ring
  have e4 : (4 * Real.pi ^ 2) ^ 5 * (β⁻¹ ^ 10 * sharpS 4 γ) =
      β⁻¹ ^ 5 * (γ ^ 5 * sharpS 4 γ) := by rw [hγ]; ring
  rw [e0, e2, e4]
  have t0 := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 120 * β⁻¹ ^ 5)
  have t2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 120 * β⁻¹ ^ 5)
  have t4 := mul_le_mul_of_nonneg_left h4 (le_of_lt hu5)
  nlinarith

open ArithmeticFunction in
/-- Crude bound for high moments: `S_j(β) ≤ j! (2/β)^j S_0(β/2)`. -/
theorem sharpS_high (j : ℕ) {β : ℝ} (hβ : 0 < β) :
    sharpS j β ≤ (j.factorial : ℝ) * (2 * β⁻¹) ^ j * sharpS 0 (β / 2) := by
  have hb2 : 0 < β / 2 := by positivity
  unfold sharpS
  rw [← tsum_mul_left]
  apply (shs_summable j hβ).tsum_le_tsum _ ((shs_summable 0 hb2).mul_left _)
  intro k
  have he := Real.pow_div_factorial_le_exp (β / 2 * k) (by positivity) j
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hk : (k : ℝ) ^ j = (2 * β⁻¹) ^ j * (β / 2 * k) ^ j := by
    rw [← mul_pow]; congr 1; field_simp
  have hx : (β / 2 * k) ^ j ≤ (j.factorial : ℝ) * Real.exp (β / 2 * k) := by
    rw [div_le_iff₀ hf] at he; linarith
  have hexp : Real.exp (β / 2 * k) * Real.exp (-(β * k)) = Real.exp (-(β / 2 * k)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [pow_zero, mul_one]
  rw [hk]
  have hσ : (0 : ℝ) ≤ (sigma 1 k : ℝ) := by positivity
  calc (sigma 1 k : ℝ) * ((2 * β⁻¹) ^ j * (β / 2 * k) ^ j) * Real.exp (-(β * k))
      ≤ (sigma 1 k : ℝ) * ((2 * β⁻¹) ^ j * ((j.factorial : ℝ) * Real.exp (β / 2 * k))) *
          Real.exp (-(β * k)) := by gcongr
    _ = (j.factorial : ℝ) * (2 * β⁻¹) ^ j * ((sigma 1 k : ℝ) *
          (Real.exp (β / 2 * k) * Real.exp (-(β * k)))) := by ring
    _ = _ := by rw [hexp]

end RingCSP.A3
