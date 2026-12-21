module

public import RingCSP.A3.A3Defs
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

open ArithmeticFunction in
/-- `S_j(β) = Σ_k σ(k) k^j e^{-βk}`. -/
private noncomputable def h2S (j : ℕ) (β : ℝ) : ℝ :=
  ∑' k : ℕ, (sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(β * k))

open ArithmeticFunction in
private lemma h2_sigma_le (k : ℕ) : (sigma 1 k : ℝ) ≤ (k : ℝ) ^ 2 := by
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
private lemma h2_term_le (j k : ℕ) (β : ℝ) :
    (sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(β * k)) ≤
      (k : ℝ) ^ (j + 2) * Real.exp (-β * k) := by
  have := h2_sigma_le k
  rw [neg_mul]
  calc (sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(β * k))
      ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ j * Real.exp (-(β * k)) := by gcongr
    _ = _ := by ring

open ArithmeticFunction in
private lemma h2_summable (j : ℕ) {β : ℝ} (hβ : 0 < β) :
    Summable (fun k : ℕ => (sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(β * k))) :=
  (Real.summable_pow_mul_exp_neg_nat_mul (j + 2) hβ).of_nonneg_of_le
    (fun k => by positivity) (fun k => h2_term_le j k β)

private lemma h2S_nonneg (j : ℕ) (β : ℝ) : 0 ≤ h2S j β :=
  tsum_nonneg (fun k => by positivity)

open ArithmeticFunction in
private lemma h2S_hasDerivAt (j : ℕ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (h2S j) (-h2S (j + 1) β) β := by
  have hb2 : 0 < β / 2 := by positivity
  have key := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (F := ℝ) (t := Set.Ioi (β / 2))
    (y₀ := β) (y := β)
    (g := fun k (y : ℝ) => (sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(y * k)))
    (g' := fun k (y : ℝ) => (sigma 1 k : ℝ) * (k : ℝ) ^ j * (Real.exp (-(y * k)) * (-(k : ℝ))))
    (u := fun k : ℕ => (sigma 1 k : ℝ) * (k : ℝ) ^ (j + 1) * Real.exp (-(β / 2 * k)))
    (h2_summable (j + 1) hb2) isOpen_Ioi isPreconnected_Ioi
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
    (show β ∈ Set.Ioi (β / 2) by simp only [Set.mem_Ioi]; linarith) (h2_summable j hβ)
    (show β ∈ Set.Ioi (β / 2) by simp only [Set.mem_Ioi]; linarith)
  unfold h2S
  convert key using 1
  rw [← tsum_neg]
  congr 1
  ext k
  ring

open ArithmeticFunction Complex in
private lemma h2_qsum (a : ℝ) (ha : 0 < a) :
    ∑' n : ℕ+, (sigma 1 n : ℂ) * cexp (2 * Real.pi * I * (I * a)) ^ (n : ℕ) =
      ((h2S 0 (2 * Real.pi * a) : ℝ) : ℂ) := by
  have hq : cexp (2 * Real.pi * I * (I * a)) = ((Real.exp (-(2 * Real.pi * a)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [hq]
  have hs := h2_summable 0 (show 0 < 2 * Real.pi * a by positivity)
  unfold h2S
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
private lemma h2_ident {β : ℝ} (hβ : 0 < β) :
    h2S 0 β = Real.pi ^ 2 / (6 * β ^ 2) - 1 / (2 * β) + 1 / 24 -
      4 * Real.pi ^ 2 / β ^ 2 * h2S 0 (4 * Real.pi ^ 2 / β) := by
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
  rw [hz, h2_qsum t ht, h2_qsum (1 / t) (by positivity)] at h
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
  have hreal : Real.pi ^ 2 / 3 - 8 * Real.pi ^ 2 * h2S 0 β =
      -(1 / t ^ 2) * (Real.pi ^ 2 / 3 - 8 * Real.pi ^ 2 * h2S 0 (4 * Real.pi ^ 2 / β)) +
        2 * Real.pi / t := by
    have : (((Real.pi ^ 2 / 3 - 8 * Real.pi ^ 2 * h2S 0 β : ℝ)) : ℂ) =
        ((-(1 / t ^ 2) * (Real.pi ^ 2 / 3 - 8 * Real.pi ^ 2 * h2S 0 (4 * Real.pi ^ 2 / β)) +
          2 * Real.pi / t : ℝ) : ℂ) := by
      push_cast
      push_cast at h
      linear_combination h
    exact_mod_cast this
  rw [ht_def] at hreal
  field_simp at hreal
  field_simp
  linear_combination (-12) * hreal

private lemma h2_P (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y⁻¹) ^ n) (-(n : ℝ) * (x⁻¹) ^ (n + 1)) x := by
  have h := (hasDerivAt_inv hx.ne').pow n
  convert h using 1
  rw [← inv_pow]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

private lemma h2_L (n j : ℕ) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y⁻¹) ^ n * h2S j (c * y⁻¹))
      (-(n : ℝ) * (x⁻¹) ^ (n + 1) * h2S j (c * x⁻¹) +
        c * ((x⁻¹) ^ (n + 2) * h2S (j + 1) (c * x⁻¹))) x := by
  have hcx : 0 < c * x⁻¹ := by positivity
  have h1 := h2_P n hx
  have h2 : HasDerivAt (fun y : ℝ => h2S j (c * y⁻¹))
      (-h2S (j + 1) (c * x⁻¹) * (c * -(x ^ 2)⁻¹)) x := by
    have h3 : HasDerivAt (fun y : ℝ => c * y⁻¹) (c * -(x ^ 2)⁻¹) x :=
      (hasDerivAt_inv hx.ne').const_mul c
    exact HasDerivAt.comp (h₂ := h2S j) x (h2S_hasDerivAt j hcx) h3
  convert h1.mul h2 using 1
  rw [← inv_pow]
  ring

/-- `I₀` in the variable `u = x⁻¹`. -/
private lemma h2_I0 {x : ℝ} (hx : 0 < x) :
    h2S 0 x = Real.pi ^ 2 / 6 * (x⁻¹) ^ 2 - 1 / 2 * (x⁻¹) ^ 1 + 1 / 24 -
      4 * Real.pi ^ 2 * ((x⁻¹) ^ 2 * h2S 0 (4 * Real.pi ^ 2 * x⁻¹)) := by
  rw [h2_ident hx, div_eq_mul_inv (4 * Real.pi ^ 2) x]
  field_simp

private lemma h2_I1 {x : ℝ} (hx : 0 < x) :
    h2S 1 x = Real.pi ^ 2 / 3 * (x⁻¹) ^ 3 - 1 / 2 * (x⁻¹) ^ 2 -
      2 * (4 * Real.pi ^ 2) * ((x⁻¹) ^ 3 * h2S 0 (4 * Real.pi ^ 2 * x⁻¹)) +
      (4 * Real.pi ^ 2) ^ 2 * ((x⁻¹) ^ 4 * h2S 1 (4 * Real.pi ^ 2 * x⁻¹)) := by
  have hc : 0 < 4 * Real.pi ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => Real.pi ^ 2 / 6 * (y⁻¹) ^ 2 - 1 / 2 * (y⁻¹) ^ 1 + 1 / 24 -
      4 * Real.pi ^ 2 * ((y⁻¹) ^ 2 * h2S 0 (4 * Real.pi ^ 2 * y⁻¹))) (-h2S 1 x) x := by
    apply (h2S_hasDerivAt 0 hx).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (h2_I0 hy).symm
  have h2 := ((((h2_P 2 hx).const_mul (Real.pi ^ 2 / 6)).sub
    ((h2_P 1 hx).const_mul (1 / 2))).add_const (1 / 24)).sub
    ((h2_L 2 0 hc hx).const_mul (4 * Real.pi ^ 2))
  have := h1.unique h2
  push_cast at this
  linear_combination -this

private lemma h2_I2 {x : ℝ} (hx : 0 < x) :
    h2S 2 x = Real.pi ^ 2 * (x⁻¹) ^ 4 - (x⁻¹) ^ 3 -
      6 * (4 * Real.pi ^ 2) * ((x⁻¹) ^ 4 * h2S 0 (4 * Real.pi ^ 2 * x⁻¹)) +
      6 * (4 * Real.pi ^ 2) ^ 2 * ((x⁻¹) ^ 5 * h2S 1 (4 * Real.pi ^ 2 * x⁻¹)) -
      (4 * Real.pi ^ 2) ^ 3 * ((x⁻¹) ^ 6 * h2S 2 (4 * Real.pi ^ 2 * x⁻¹)) := by
  have hc : 0 < 4 * Real.pi ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => Real.pi ^ 2 / 3 * (y⁻¹) ^ 3 - 1 / 2 * (y⁻¹) ^ 2 -
      2 * (4 * Real.pi ^ 2) * ((y⁻¹) ^ 3 * h2S 0 (4 * Real.pi ^ 2 * y⁻¹)) +
      (4 * Real.pi ^ 2) ^ 2 * ((y⁻¹) ^ 4 * h2S 1 (4 * Real.pi ^ 2 * y⁻¹))) (-h2S 2 x) x := by
    apply (h2S_hasDerivAt 1 hx).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (h2_I1 hy).symm
  have h2 := ((((h2_P 3 hx).const_mul (Real.pi ^ 2 / 3)).sub
    ((h2_P 2 hx).const_mul (1 / 2))).sub
    ((h2_L 3 0 hc hx).const_mul (2 * (4 * Real.pi ^ 2)))).add
    ((h2_L 4 1 hc hx).const_mul ((4 * Real.pi ^ 2) ^ 2))
  have := h1.unique h2
  push_cast at this
  linear_combination -this

private lemma h2_I3 {x : ℝ} (hx : 0 < x) :
    h2S 3 x = 4 * Real.pi ^ 2 * (x⁻¹) ^ 5 - 3 * (x⁻¹) ^ 4 -
      24 * (4 * Real.pi ^ 2) * ((x⁻¹) ^ 5 * h2S 0 (4 * Real.pi ^ 2 * x⁻¹)) +
      36 * (4 * Real.pi ^ 2) ^ 2 * ((x⁻¹) ^ 6 * h2S 1 (4 * Real.pi ^ 2 * x⁻¹)) -
      12 * (4 * Real.pi ^ 2) ^ 3 * ((x⁻¹) ^ 7 * h2S 2 (4 * Real.pi ^ 2 * x⁻¹)) +
      (4 * Real.pi ^ 2) ^ 4 * ((x⁻¹) ^ 8 * h2S 3 (4 * Real.pi ^ 2 * x⁻¹)) := by
  have hc : 0 < 4 * Real.pi ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => Real.pi ^ 2 * (y⁻¹) ^ 4 - (y⁻¹) ^ 3 -
      6 * (4 * Real.pi ^ 2) * ((y⁻¹) ^ 4 * h2S 0 (4 * Real.pi ^ 2 * y⁻¹)) +
      6 * (4 * Real.pi ^ 2) ^ 2 * ((y⁻¹) ^ 5 * h2S 1 (4 * Real.pi ^ 2 * y⁻¹)) -
      (4 * Real.pi ^ 2) ^ 3 * ((y⁻¹) ^ 6 * h2S 2 (4 * Real.pi ^ 2 * y⁻¹))) (-h2S 3 x) x := by
    apply (h2S_hasDerivAt 2 hx).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (h2_I2 hy).symm
  have h2 := (((((h2_P 4 hx).const_mul (Real.pi ^ 2)).sub (h2_P 3 hx)).sub
    ((h2_L 4 0 hc hx).const_mul (6 * (4 * Real.pi ^ 2)))).add
    ((h2_L 5 1 hc hx).const_mul (6 * (4 * Real.pi ^ 2) ^ 2))).sub
    ((h2_L 6 2 hc hx).const_mul ((4 * Real.pi ^ 2) ^ 3))
  have := h1.unique h2
  push_cast at this
  linear_combination -this

private lemma h2_exp9 : Real.exp (-9) ≤ 1 / 7600 := by
  have h1 := Real.exp_one_gt_d9
  have h9 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
  have : (7600 : ℝ) ≤ Real.exp 9 := by
    rw [h9]
    calc (7600 : ℝ) ≤ 2.7182818283 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := by gcongr
  rw [Real.exp_neg]
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) this

open ArithmeticFunction in
private lemma h2_term_small (j : ℕ) (hj : j ≤ 3) {γ : ℝ} (hγ : 36 ≤ γ) (k : ℕ) :
    γ ^ 4 * ((sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(γ * k))) ≤
      3840 / 36 * Real.exp (-9) ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul, mul_zero]
    positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hγ0 : 0 < γ := by linarith
  have hs := h2_sigma_le k
  have hpow : (k : ℝ) ^ 2 * (k : ℝ) ^ j ≤ (k : ℝ) ^ 5 := by
    rw [← pow_add]; exact pow_le_pow_right₀ hk1 (by omega)
  have he := Real.pow_div_factorial_le_exp (γ * k / 2) (by positivity) 5
  have hexp : Real.exp (γ * k / 2) * Real.exp (-(γ * k)) ≤ Real.exp (-9) ^ (k + 1) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have hfac : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hfac] at he
  have hE : 0 < Real.exp (-(γ * k)) := Real.exp_pos _
  calc γ ^ 4 * ((sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(γ * k)))
      ≤ γ ^ 4 * ((k : ℝ) ^ 5 * Real.exp (-(γ * k))) := by
        gcongr
        calc (sigma 1 k : ℝ) * (k : ℝ) ^ j ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ j := by gcongr
          _ ≤ _ := hpow
    _ ≤ (γ * k) ^ 5 / 36 * Real.exp (-(γ * k)) := by
        rw [mul_pow]
        have : γ ^ 4 * 36 ≤ γ ^ 5 := by nlinarith [pow_pos hγ0 4]
        have hk5 : 0 ≤ (k : ℝ) ^ 5 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hk5 hE.le)]
    _ ≤ 3840 / 36 * (Real.exp (γ * k / 2) * Real.exp (-(γ * k))) := by
        have : (γ * k) ^ 5 ≤ 3840 * Real.exp (γ * k / 2) := by
          have : (γ * k) ^ 5 = 32 * (γ * k / 2) ^ 5 := by ring
          rw [this]; linarith
        nlinarith
    _ ≤ _ := by gcongr

open ArithmeticFunction in
private lemma h2_small (j : ℕ) (hj : j ≤ 3) {γ : ℝ} (hγ : 36 ≤ γ) :
    γ ^ 4 * h2S j γ ≤ 1 / 50 := by
  have hr := h2_exp9
  have hr0 : 0 ≤ Real.exp (-9) := (Real.exp_pos _).le
  have hr1 : Real.exp (-9) < 1 := by linarith
  have hg : Summable (fun k : ℕ => 3840 / 36 * Real.exp (-9) ^ (k + 1)) := by
    have := (summable_geometric_of_lt_one hr0 hr1).mul_left (3840 / 36 * Real.exp (-9))
    exact this.congr (fun k => by ring)
  unfold h2S
  rw [← tsum_mul_left]
  calc ∑' k : ℕ, γ ^ 4 * ((sigma 1 k : ℝ) * (k : ℝ) ^ j * Real.exp (-(γ * k)))
      ≤ ∑' k : ℕ, 3840 / 36 * Real.exp (-9) ^ (k + 1) :=
        ((h2_summable j (by linarith)).mul_left _).tsum_le_tsum (h2_term_small j hj hγ) hg
    _ = 3840 / 36 * (Real.exp (-9) * (1 - Real.exp (-9))⁻¹) := by
        rw [tsum_mul_left]
        congr 1
        simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    _ ≤ 1 / 50 := by
        rw [← div_eq_mul_inv, ← mul_div_assoc]
        rw [div_le_iff₀ (by linarith)]
        nlinarith

private lemma h2_c36 : 36 ≤ 4 * Real.pi ^ 2 := by
  have := Real.pi_gt_three
  nlinarith

/-- For `0 < β ≤ 1`, `γ = 4π²/β` satisfies `γ² S_j(γ) ≤ γ⁴ S_j(γ) ≤ 1/50`. -/
private lemma h2_small' (j : ℕ) (hj : j ≤ 3) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (4 * Real.pi ^ 2 * β⁻¹) ^ 4 * h2S j (4 * Real.pi ^ 2 * β⁻¹) ≤ 1 / 50 ∧
    (4 * Real.pi ^ 2 * β⁻¹) ^ 2 * h2S j (4 * Real.pi ^ 2 * β⁻¹) ≤ 1 / 50 / 1296 := by
  have hu : 1 ≤ β⁻¹ := one_le_inv_iff₀.mpr ⟨hβ0, hβ1⟩
  have hγ : 36 ≤ 4 * Real.pi ^ 2 * β⁻¹ := by
    have := h2_c36; nlinarith
  have h4 := h2_small j hj hγ
  refine ⟨h4, ?_⟩
  have hS := h2S_nonneg j (4 * Real.pi ^ 2 * β⁻¹)
  set γ := 4 * Real.pi ^ 2 * β⁻¹
  have hg2 : 1296 ≤ γ ^ 2 := by nlinarith
  have : γ ^ 2 * 1296 ≤ γ ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hg2 (sq_nonneg γ)]
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right this hS]

open ArithmeticFunction in
theorem sigma_sum0_lower (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    Summable (fun k : ℕ => (sigma 1 k : ℝ) * Real.exp (-(β * k))) ∧
    Real.pi ^ 2 / (6 * β ^ 2) - 1 / (2 * β) - 1 ≤
      ∑' k : ℕ, (sigma 1 k : ℝ) * Real.exp (-(β * k)) := by
  have hsum := h2_summable 0 hβ0
  refine ⟨by simpa using hsum, ?_⟩
  have heq : ∑' k : ℕ, (sigma 1 k : ℝ) * Real.exp (-(β * k)) = h2S 0 β := by simp [h2S]
  rw [heq, h2_I0 hβ0]
  obtain ⟨-, h2⟩ := h2_small' 0 (by norm_num) hβ0 hβ1
  have hc := h2_c36
  have hS := h2S_nonneg 0 (4 * Real.pi ^ 2 * β⁻¹)
  set s := h2S 0 (4 * Real.pi ^ 2 * β⁻¹)
  have hX : 0 ≤ β⁻¹ ^ 2 * s := by positivity
  have hX1 : 4 * Real.pi ^ 2 * (β⁻¹ ^ 2 * s) ≤ 1 := by
    have : (4 * Real.pi ^ 2 * β⁻¹) ^ 2 * s = 4 * Real.pi ^ 2 * (4 * Real.pi ^ 2 * (β⁻¹ ^ 2 * s)) := by
      ring
    rw [this] at h2
    nlinarith
  have e1 : Real.pi ^ 2 / (6 * β ^ 2) = Real.pi ^ 2 / 6 * β⁻¹ ^ 2 := by field_simp
  have e2 : 1 / (2 * β) = 1 / 2 * β⁻¹ ^ 1 := by field_simp
  rw [e1, e2]
  linarith

open ArithmeticFunction in
theorem sigma_sum1_lower (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    Summable (fun k : ℕ => (sigma 1 k : ℝ) * k * Real.exp (-(β * k))) ∧
    Real.pi ^ 2 / (3 * β ^ 3) - 1 / (2 * β ^ 2) - 1 / β ≤
      ∑' k : ℕ, (sigma 1 k : ℝ) * k * Real.exp (-(β * k)) := by
  have hsum := h2_summable 1 hβ0
  refine ⟨by simpa using hsum, ?_⟩
  have heq : ∑' k : ℕ, (sigma 1 k : ℝ) * k * Real.exp (-(β * k)) = h2S 1 β := by simp [h2S]
  rw [heq, h2_I1 hβ0]
  obtain ⟨-, h2⟩ := h2_small' 0 (by norm_num) hβ0 hβ1
  have hc := h2_c36
  have hS0 := h2S_nonneg 0 (4 * Real.pi ^ 2 * β⁻¹)
  have hS1 := h2S_nonneg 1 (4 * Real.pi ^ 2 * β⁻¹)
  set s := h2S 0 (4 * Real.pi ^ 2 * β⁻¹)
  have hu : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hX : 0 ≤ β⁻¹ ^ 2 * s := by positivity
  have hX1 : 4 * Real.pi ^ 2 * (β⁻¹ ^ 2 * s) ≤ 1 / 2 := by
    have : (4 * Real.pi ^ 2 * β⁻¹) ^ 2 * s =
        4 * Real.pi ^ 2 * (4 * Real.pi ^ 2 * (β⁻¹ ^ 2 * s)) := by ring
    rw [this] at h2
    nlinarith
  have hT : 2 * (4 * Real.pi ^ 2) * (β⁻¹ ^ 3 * s) ≤ β⁻¹ := by
    have : 2 * (4 * Real.pi ^ 2) * (β⁻¹ ^ 3 * s) = 2 * β⁻¹ * (4 * Real.pi ^ 2 * (β⁻¹ ^ 2 * s)) := by
      ring
    rw [this]
    nlinarith
  have hP : 0 ≤ (4 * Real.pi ^ 2) ^ 2 * (β⁻¹ ^ 4 * h2S 1 (4 * Real.pi ^ 2 * β⁻¹)) := by positivity
  have e1 : Real.pi ^ 2 / (3 * β ^ 3) = Real.pi ^ 2 / 3 * β⁻¹ ^ 3 := by field_simp
  have e2 : 1 / (2 * β ^ 2) = 1 / 2 * β⁻¹ ^ 2 := by field_simp
  have e3 : 1 / β = β⁻¹ := one_div β
  rw [e1, e2, e3]
  linarith

open ArithmeticFunction in
theorem sigma_sum2_upper (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    Summable (fun k : ℕ => (sigma 1 k : ℝ) * k ^ 2 * Real.exp (-(β * k))) ∧
    ∑' k : ℕ, (sigma 1 k : ℝ) * k ^ 2 * Real.exp (-(β * k)) ≤ Real.pi ^ 2 / β ^ 4 := by
  have hsum := h2_summable 2 hβ0
  refine ⟨by simpa using hsum, ?_⟩
  have heq : ∑' k : ℕ, (sigma 1 k : ℝ) * k ^ 2 * Real.exp (-(β * k)) = h2S 2 β := by simp [h2S]
  rw [heq, h2_I2 hβ0]
  obtain ⟨-, h2⟩ := h2_small' 1 (by norm_num) hβ0 hβ1
  have hS0 := h2S_nonneg 0 (4 * Real.pi ^ 2 * β⁻¹)
  have hS1 := h2S_nonneg 1 (4 * Real.pi ^ 2 * β⁻¹)
  have hS2 := h2S_nonneg 2 (4 * Real.pi ^ 2 * β⁻¹)
  have hu : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hA : 0 ≤ 6 * (4 * Real.pi ^ 2) * (β⁻¹ ^ 4 * h2S 0 (4 * Real.pi ^ 2 * β⁻¹)) := by
    positivity
  have hB : 0 ≤ (4 * Real.pi ^ 2) ^ 3 * (β⁻¹ ^ 6 * h2S 2 (4 * Real.pi ^ 2 * β⁻¹)) := by
    positivity
  have hT : 6 * (4 * Real.pi ^ 2) ^ 2 * (β⁻¹ ^ 5 * h2S 1 (4 * Real.pi ^ 2 * β⁻¹)) ≤ β⁻¹ ^ 3 := by
    have : 6 * (4 * Real.pi ^ 2) ^ 2 * (β⁻¹ ^ 5 * h2S 1 (4 * Real.pi ^ 2 * β⁻¹)) =
        6 * β⁻¹ ^ 3 * ((4 * Real.pi ^ 2 * β⁻¹) ^ 2 * h2S 1 (4 * Real.pi ^ 2 * β⁻¹)) := by ring
    rw [this]
    have hu3 : 0 < β⁻¹ ^ 3 := by positivity
    nlinarith
  have e1 : Real.pi ^ 2 / β ^ 4 = Real.pi ^ 2 * β⁻¹ ^ 4 := by field_simp
  rw [e1]
  linarith

open ArithmeticFunction in
theorem sigma_sum3_upper (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    Summable (fun k : ℕ => (sigma 1 k : ℝ) * k ^ 3 * Real.exp (-(β * k))) ∧
    ∑' k : ℕ, (sigma 1 k : ℝ) * k ^ 3 * Real.exp (-(β * k)) ≤ 4 * Real.pi ^ 2 / β ^ 5 := by
  have hsum := h2_summable 3 hβ0
  refine ⟨by simpa using hsum, ?_⟩
  have heq : ∑' k : ℕ, (sigma 1 k : ℝ) * k ^ 3 * Real.exp (-(β * k)) = h2S 3 β := by simp [h2S]
  rw [heq, h2_I3 hβ0]
  obtain ⟨-, h1⟩ := h2_small' 1 (by norm_num) hβ0 hβ1
  obtain ⟨h3, -⟩ := h2_small' 3 (by norm_num) hβ0 hβ1
  have hS0 := h2S_nonneg 0 (4 * Real.pi ^ 2 * β⁻¹)
  have hS2 := h2S_nonneg 2 (4 * Real.pi ^ 2 * β⁻¹)
  have hu : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hu4 : 0 < β⁻¹ ^ 4 := by positivity
  have hA : 0 ≤ 24 * (4 * Real.pi ^ 2) * (β⁻¹ ^ 5 * h2S 0 (4 * Real.pi ^ 2 * β⁻¹)) := by
    positivity
  have hB : 0 ≤ 12 * (4 * Real.pi ^ 2) ^ 3 * (β⁻¹ ^ 7 * h2S 2 (4 * Real.pi ^ 2 * β⁻¹)) := by
    positivity
  have hT1 : 36 * (4 * Real.pi ^ 2) ^ 2 * (β⁻¹ ^ 6 * h2S 1 (4 * Real.pi ^ 2 * β⁻¹)) ≤
      β⁻¹ ^ 4 := by
    have : 36 * (4 * Real.pi ^ 2) ^ 2 * (β⁻¹ ^ 6 * h2S 1 (4 * Real.pi ^ 2 * β⁻¹)) =
        36 * β⁻¹ ^ 4 * ((4 * Real.pi ^ 2 * β⁻¹) ^ 2 * h2S 1 (4 * Real.pi ^ 2 * β⁻¹)) := by ring
    rw [this]
    nlinarith
  have hT3 : (4 * Real.pi ^ 2) ^ 4 * (β⁻¹ ^ 8 * h2S 3 (4 * Real.pi ^ 2 * β⁻¹)) ≤ β⁻¹ ^ 4 := by
    have : (4 * Real.pi ^ 2) ^ 4 * (β⁻¹ ^ 8 * h2S 3 (4 * Real.pi ^ 2 * β⁻¹)) =
        β⁻¹ ^ 4 * ((4 * Real.pi ^ 2 * β⁻¹) ^ 4 * h2S 3 (4 * Real.pi ^ 2 * β⁻¹)) := by ring
    rw [this]
    nlinarith
  have e1 : 4 * Real.pi ^ 2 / β ^ 5 = 4 * Real.pi ^ 2 * β⁻¹ ^ 5 := by field_simp
  rw [e1]
  linarith

end RingCSP.A3
