module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.SqBoundH
public import RingCSP.Rcsp.PcA4Rank
public import RingCSP.Rcsp.PartHRL

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open RingCSP.Rcsp RingCSP.Rcsp.Pc

/-- Monotonicity of `x ↦ x^{1/4} √(log x)`. -/
private lemma sqrh_T_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log x) ≤
      y ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log y) :=
  mul_le_mul (Real.rpow_le_rpow (by linarith) hxy (by norm_num))
    (Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hxy))
    (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _)

private lemma sqrh_log_ge_one {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have he : Real.exp 1 ≤ x := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have := Real.log_le_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at this

private lemma sqrh_logb_ge {x : ℝ} (hx : 1 ≤ Real.log x) :
    Real.log x ≤ Real.logb 2 x := by
  have hℓ0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hℓ1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  unfold Real.logb
  rw [le_div_iff₀ hℓ0]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ Real.log x by linarith)
    (show (0 : ℝ) ≤ 1 - Real.log 2 by linarith)]

private lemma sqrh_TQ (M lam : ℝ) (hM : 1 ≤ M) (hl : 1 ≤ lam) :
    (M * (lam + 1) ^ 2) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (M * (lam + 1) ^ 2)) ≤
      (M ^ ((1 : ℝ) / 4) * Real.sqrt 2 * Real.sqrt (Real.log M + 2)) *
        (Real.sqrt lam * Real.logb 2 (lam + 2)) := by
  have hℓ0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : 1 ≤ Real.log (lam + 2) := sqrh_log_ge_one (by linarith)
  have hL1 : Real.log (lam + 1) ≤ Real.log (lam + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hLM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hM0 : M ≠ 0 := (show (0 : ℝ) < M by linarith).ne'
  have hlam1 : (lam + 1) ^ 2 ≠ 0 := (pow_pos (show (0 : ℝ) < lam + 1 by linarith) 2).ne'
  have hlogQ : Real.log (M * (lam + 1) ^ 2) = Real.log M + 2 * Real.log (lam + 1) := by
    rw [Real.log_mul hM0 hlam1, Real.log_pow]; push_cast; ring
  have hlogQle : Real.log (M * (lam + 1) ^ 2) ≤ (Real.log M + 2) * Real.log (lam + 2) := by
    rw [hlogQ]; nlinarith [mul_nonneg hLM (sub_nonneg.2 hL2)]
  have hsqrtQ : Real.sqrt (Real.log (M * (lam + 1) ^ 2)) ≤
      Real.sqrt (Real.log M + 2) * Real.logb 2 (lam + 2) := by
    have h1 := Real.sqrt_le_sqrt hlogQle
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ Real.log M + 2 by linarith)] at h1
    have h2 : Real.sqrt (Real.log (lam + 2)) ≤ Real.log (lam + 2) := by
      have := Real.sqrt_le_sqrt (show Real.log (lam + 2) ≤ Real.log (lam + 2) ^ 2 by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    have h3 : Real.log (lam + 2) ≤ Real.logb 2 (lam + 2) := sqrh_logb_ge (by linarith)
    calc Real.sqrt (Real.log (M * (lam + 1) ^ 2))
        ≤ Real.sqrt (Real.log M + 2) * Real.sqrt (Real.log (lam + 2)) := h1
      _ ≤ Real.sqrt (Real.log M + 2) * Real.logb 2 (lam + 2) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (Real.sqrt_nonneg _)
  have hMq : 0 ≤ M ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by linarith) _
  have hQ : (M * (lam + 1) ^ 2) ^ ((1 : ℝ) / 4) = M ^ ((1 : ℝ) / 4) * Real.sqrt (lam + 1) := by
    rw [Real.mul_rpow (show (0 : ℝ) ≤ M by linarith)
        (pow_nonneg (show (0 : ℝ) ≤ lam + 1 by linarith) 2),
      Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (show (0 : ℝ) ≤ lam + 1 by linarith)]
    norm_num
  have hsq2 : Real.sqrt (lam + 1) ≤ Real.sqrt 2 * Real.sqrt lam := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [hQ]
  calc M ^ ((1 : ℝ) / 4) * Real.sqrt (lam + 1) * Real.sqrt (Real.log (M * (lam + 1) ^ 2))
      ≤ M ^ ((1 : ℝ) / 4) * (Real.sqrt 2 * Real.sqrt lam) *
          (Real.sqrt (Real.log M + 2) * Real.logb 2 (lam + 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq2 hMq) hsqrtQ (Real.sqrt_nonneg _)
          (mul_nonneg hMq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem sos_bound_rate : SosBoundRate := by
  obtain ⟨DP, Ch, hP⟩ := pieces_rank
  obtain ⟨DL, hDL0, hDL⟩ := hr_lower
  have hℓ0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hℓ1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  set ℓ := Real.log 2 with hℓ
  set M : ℝ := 2 * (Ch : ℝ) + 2 with hM
  have hM1 : 1 ≤ M := by rw [hM]; have : (0 : ℝ) ≤ Ch := Nat.cast_nonneg _; linarith
  set KT : ℝ := M ^ ((1 : ℝ) / 4) * Real.sqrt 2 * Real.sqrt (Real.log M + 2) with hKT
  have hKT0 : 0 ≤ KT := by
    rw [hKT]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hCh0 : (0 : ℝ) ≤ Ch := Nat.cast_nonneg _
  have hlA : 0 ≤ Real.log (4 * (Ch : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlB : 0 ≤ Real.log (2 * (Ch : ℝ) + 1) := Real.log_nonneg (by linarith)
  set K1 : ℝ := Real.log (4 * (Ch : ℝ) + 1) + Real.log (2 * (Ch : ℝ) + 1) + 4 with hK1
  have hK10 : 0 ≤ K1 := by rw [hK1]; linarith
  have hDP0 : (0 : ℝ) ≤ DP := Nat.cast_nonneg _
  set D : ℝ := K1 + DP / 2 + DL * KT / ℓ + DL / ℓ + 1 with hD
  have hD0 : 0 < D := by
    rw [hD]
    have : 0 ≤ DL * KT / ℓ := div_nonneg (mul_nonneg hDL0 hKT0) hℓ0.le
    have : 0 ≤ DL / ℓ := div_nonneg hDL0 hℓ0.le
    linarith
  refine ⟨D, hD0, fun lam hlam => ?_⟩
  have hs := hch_spec lam
  unfold sosBound
  rw [hLam_eq_hch]
  set h := hch lam with hh
  obtain ⟨hhle, hrank⟩ := hP lam hlam h hs.1 hs.2.2
  have hr := hrank (2 * h) (2 * h) (by ring)
  have hlo := hDL (2 * h) (by have := hs.1; omega)
  have hlam' : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hs.1
  have hhle' : (h : ℝ) ≤ Ch * ((lam : ℝ) + 1) ^ 2 := by exact_mod_cast hhle
  have hphi : phiA3 lam = phi lam := rfl
  have hφ1 : 1 ≤ phiA3 lam := by rw [hphi]; exact one_le_phi hlam'
  have hL2 : 1 ≤ Real.log ((lam : ℝ) + 2) := sqrh_log_ge_one (by linarith)
  have hφL : Real.log ((lam : ℝ) + 2) ≤ ℓ * phiA3 lam := by
    have hb : Real.log ((lam : ℝ) + 2) = ℓ * Real.logb 2 ((lam : ℝ) + 2) := by
      rw [Real.logb, mul_div_cancel₀ _ hℓ0.ne']
    have hlb0 : 0 ≤ Real.logb 2 ((lam : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith)
    have hs1 : 1 ≤ Real.sqrt lam := by
      have := Real.sqrt_le_sqrt hlam'
      rwa [Real.sqrt_one] at this
    have : Real.logb 2 ((lam : ℝ) + 2) ≤ phiA3 lam := by
      unfold phiA3
      nlinarith [mul_nonneg (sub_nonneg.2 hs1) hlb0]
    rw [hb]; exact mul_le_mul_of_nonneg_left this hℓ0.le
  -- the polynomial factor
  have hT1 : Real.log ((4 * (h : ℝ) + 1) * (2 * (h : ℝ) + 1)) ≤ K1 * Real.log ((lam : ℝ) + 2) := by
    have hq : ((lam : ℝ) + 1) ^ 2 ≤ ((lam : ℝ) + 2) ^ 2 := by nlinarith only [hlam']
    have hq1 : (1 : ℝ) ≤ ((lam : ℝ) + 2) ^ 2 := by nlinarith only [hlam']
    have hhq : (h : ℝ) ≤ Ch * ((lam : ℝ) + 2) ^ 2 :=
      hhle'.trans (mul_le_mul_of_nonneg_left hq hCh0)
    have hA : 4 * (h : ℝ) + 1 ≤ (4 * (Ch : ℝ) + 1) * ((lam : ℝ) + 2) ^ 2 := by linarith
    have hB : 2 * (h : ℝ) + 1 ≤ (2 * (Ch : ℝ) + 1) * ((lam : ℝ) + 2) ^ 2 := by linarith
    have hl2 : Real.log (((lam : ℝ) + 2) ^ 2) = 2 * Real.log ((lam : ℝ) + 2) := by
      rw [Real.log_pow]; push_cast; ring
    have hA' := Real.log_le_log (by positivity) hA
    have hB' := Real.log_le_log (by positivity) hB
    rw [Real.log_mul (by positivity) (by positivity), hl2] at hA' hB'
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [hK1]
    nlinarith [mul_nonneg hlA (sub_nonneg.2 hL2), mul_nonneg hlB (sub_nonneg.2 hL2)]
  -- the partition number p(2h)
  have hp1 : (1 : ℝ) ≤ pcount (2 * h) := by exact_mod_cast one_le_pcount (2 * h)
  have hlogp : Real.log (pcount (2 * h)) ≤ ℓ * (Real.sqrt 2 * lam + DP / 2 * phiA3 lam) := by
    have hH0 : (0 : ℝ) < 2 * (h : ℝ) + 1 := by positivity
    rw [Real.logb_mul hH0.ne' (by positivity)] at hr
    have h0 : 0 ≤ Real.logb 2 (2 * (h : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by linarith)
    have hb : Real.log (pcount (2 * h)) = ℓ * Real.logb 2 (pcount (2 * h)) := by
      rw [Real.logb, mul_div_cancel₀ _ hℓ0.ne']
    rw [hb]
    rw [← hphi] at hr
    have : Real.logb 2 (pcount (2 * h)) ≤ Real.sqrt 2 * lam + DP / 2 * phiA3 lam := by
      linarith
    exact mul_le_mul_of_nonneg_left this hℓ0.le
  -- the error term of `hr_lower`
  have hTq : ((2 * h : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((2 * h : ℕ) + 2)) ≤
      KT * phiA3 lam := by
    have hx : (1 : ℝ) ≤ ((2 * h : ℕ) : ℝ) + 2 := by have : (0:ℝ) ≤ ((2 * h : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
    have hQle : ((2 * h : ℕ) : ℝ) + 2 ≤ M * ((lam : ℝ) + 1) ^ 2 := by
      push_cast; rw [hM]
      have : (1 : ℝ) ≤ ((lam : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    have hr_le : ((2 * h : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (((2 * h : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hr_le
      (Real.sqrt_nonneg (Real.log (((2 * h : ℕ) : ℝ) + 2)))
    have h2 := sqrh_T_mono hx hQle
    have h3 := sqrh_TQ M lam hM1 hlam'
    rw [← hKT] at h3
    unfold phiA3
    linarith
  -- the exponent
  have hsq : 2 * Real.pi * Real.sqrt ((h : ℝ) / 3) =
      Real.pi * Real.sqrt (2 * ((2 * h : ℕ) : ℝ) / 3) := by
    push_cast
    rw [show 2 * (2 * (h : ℝ)) / 3 = 2 ^ 2 * ((h : ℝ) / 3) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hDT := mul_le_mul_of_nonneg_left hTq hDL0
  have hDφ := mul_le_mul_of_nonneg_left hφ1 hDL0
  have hK1φ := mul_le_mul_of_nonneg_left hφL hK10
  have hℓφ : 0 ≤ ℓ * phiA3 lam := by positivity
  have key : Real.log ((4 * (h : ℝ) + 1) * (2 * (h : ℝ) + 1)) +
      2 * Real.pi * Real.sqrt ((h : ℝ) / 3) ≤ ℓ * (Real.sqrt 2 * lam + D * phiA3 lam) := by
    have hexp : ℓ * (Real.sqrt 2 * lam + D * phiA3 lam) =
        ℓ * (Real.sqrt 2 * lam + DP / 2 * phiA3 lam) + K1 * (ℓ * phiA3 lam) +
          DL * (KT * phiA3 lam) + DL * phiA3 lam + ℓ * phiA3 lam := by
      rw [hD]; field_simp; ring
    rw [hexp, hsq]
    linarith
  have hP0 : (0 : ℝ) < (4 * (h : ℝ) + 1) * (2 * (h : ℝ) + 1) := by positivity
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← hℓ]
  calc (4 * (h : ℝ) + 1) * (2 * (h : ℝ) + 1) * Real.exp (2 * Real.pi * Real.sqrt ((h : ℝ) / 3))
      = Real.exp (Real.log ((4 * (h : ℝ) + 1) * (2 * (h : ℝ) + 1)) +
          2 * Real.pi * Real.sqrt ((h : ℝ) / 3)) := by
        rw [Real.exp_add, Real.exp_log hP0]
    _ ≤ _ := Real.exp_le_exp.mpr key

end RingCSP.A3
