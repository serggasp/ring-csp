module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.SumSquares
public import RingCSP.A3.PartLowerWeakU

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open RingCSP.Rcsp RingCSP.Rcsp.Pc

private lemma ssre_c_bounds : (2.5 : ℝ) ≤ cHR ∧ cHR ≤ 3 := by
  unfold cHR
  have hs0 := Real.sqrt_nonneg (2 / 3 : ℝ)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 / 3 by norm_num)
  have h1 : (0.8 : ℝ) ≤ Real.sqrt (2 / 3) := by nlinarith
  have h2 : Real.sqrt (2 / 3) ≤ 0.82 := by nlinarith
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  constructor <;> nlinarith

/-- From the weak lower bound at `x`, `x + 2 ≤ 2^112 (λ+1)²`. -/
private lemma ssre_x_le (x L lam : ℝ) (hx : 1 ≤ x) (hL0 : 0 ≤ L) (hL : L ≤ lam)
    (hkey : cHR * Real.sqrt x ≤
      L + 2 ^ 22 * x ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (x + 2)) + 2 ^ 22) :
    x + 2 ≤ 2 ^ 112 * (lam + 1) ^ 2 := by
  obtain ⟨hc1, hc2⟩ := ssre_c_bounds
  have hx2 : (0 : ℝ) < x + 2 := by linarith
  set w : ℝ := (x + 2) ^ ((1 : ℝ) / 64) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hwpow : ∀ k : ℕ, w ^ k = (x + 2) ^ ((k : ℝ) / 64) := by
    intro k
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hx2.le]
    ring_nf
  have hw64 : w ^ 64 = x + 2 := by rw [hwpow]; norm_num
  have hw16 : x ^ ((1 : ℝ) / 4) ≤ w ^ 16 := by
    rw [hwpow]
    have h := Real.rpow_le_rpow (show (0:ℝ) ≤ x by linarith) (show x ≤ x + 2 by linarith)
      (show (0:ℝ) ≤ 1 / 4 by norm_num)
    exact le_of_le_of_eq h (by norm_num)
  have hlog : Real.log (x + 2) ≤ (8 * w) ^ 2 := by
    rw [← hw64, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show 0 < w by linarith)
    push_cast
    nlinarith
  have hsl : Real.sqrt (Real.log (x + 2)) ≤ 8 * w := by
    have := Real.sqrt_le_sqrt hlog
    rwa [Real.sqrt_sq (by linarith)] at this
  have hs32 : Real.sqrt (x + 2) = w ^ 32 := by
    rw [← hw64, show w ^ 64 = (w ^ 32) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hsx : Real.sqrt (x + 2) ≤ Real.sqrt x + 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ x by linarith)
    nlinarith [Real.sqrt_nonneg x]
  have hT : x ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (x + 2)) ≤ w ^ 16 * (8 * w) :=
    mul_le_mul hw16 hsl (Real.sqrt_nonneg _) (by positivity)
  have hmain : cHR * (w ^ 32 - 2) ≤ L + 2 ^ 25 * w ^ 17 + 2 ^ 22 := by
    have h1 : cHR * (w ^ 32 - 2) ≤ cHR * Real.sqrt x := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith
    have h2 := mul_le_mul_of_nonneg_left hT (show (0 : ℝ) ≤ 2 ^ 22 by norm_num)
    have : (2 : ℝ) ^ 22 * (w ^ 16 * (8 * w)) = 2 ^ 25 * w ^ 17 := by ring
    nlinarith
  have hw15 : 1 ≤ w ^ 15 := one_le_pow₀ hw1
  have hw17 : 1 ≤ w ^ 17 := one_le_pow₀ hw1
  have hlam : (1 : ℝ) ≤ (lam + 1) ^ 2 := by nlinarith
  by_cases hA : cHR * w ^ 15 ≤ 2 ^ 26
  · have h15 : w ^ 15 < 2 ^ 25 := by nlinarith
    have h3 : w ^ 3 < 2 ^ 5 := by
      by_contra hc
      push Not at hc
      have := pow_le_pow_left₀ (by norm_num) hc 5
      rw [← pow_mul] at this
      norm_num at this
      linarith
    have hw4 : w < 4 := by
      by_contra hc
      push Not at hc
      have := pow_le_pow_left₀ (by norm_num) hc 3
      norm_num at this
      linarith
    have h63 : w ^ 63 ≤ (2 ^ 5) ^ 21 := by
      rw [show w ^ 63 = (w ^ 3) ^ 21 by ring]
      exact pow_le_pow_left₀ (by positivity) h3.le 21
    have : w ^ 64 ≤ 2 ^ 107 := by
      rw [show w ^ 64 = w ^ 63 * w by ring]
      have := mul_le_mul h63 hw4.le (by linarith) (by positivity)
      norm_num at this ⊢
      linarith
    rw [← hw64]
    nlinarith
  · push Not at hA
    have hB : 2 ^ 25 * w ^ 17 ≤ cHR / 2 * w ^ 32 := by
      have : cHR / 2 * w ^ 32 = (cHR * w ^ 15) * w ^ 17 / 2 := by ring
      rw [this]
      nlinarith
    have h32 : w ^ 32 ≤ 2 ^ 23 * (lam + 1) := by nlinarith
    rw [← hw64, show w ^ 64 = (w ^ 32) ^ 2 by ring]
    have := pow_le_pow_left₀ (by positivity) h32 2
    nlinarith

private lemma ssre_T_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log x) ≤
      y ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log y) :=
  mul_le_mul (Real.rpow_le_rpow (by linarith) hxy (by norm_num))
    (Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hxy))
    (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _)

private lemma ssre_log_ge_one {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have he : Real.exp 1 ≤ x := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have := Real.log_le_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at this

private lemma ssre_logb_ge {x : ℝ} (hx : 1 ≤ Real.log x) :
    Real.log x ≤ Real.logb 2 x := by
  have hℓ0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hℓ1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  unfold Real.logb
  rw [le_div_iff₀ hℓ0]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ Real.log x by linarith)
    (show (0 : ℝ) ≤ 1 - Real.log 2 by linarith)]

private lemma ssre_TQ (M lam : ℝ) (hM : 1 ≤ M) (hl : 1 ≤ lam) :
    (M * (lam + 1) ^ 2) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (M * (lam + 1) ^ 2)) ≤
      (M ^ ((1 : ℝ) / 4) * Real.sqrt 2 * Real.sqrt (Real.log M + 2)) *
        (Real.sqrt lam * Real.logb 2 (lam + 2)) := by
  have hL2 : 1 ≤ Real.log (lam + 2) := ssre_log_ge_one (by linarith)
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
    have h3 : Real.log (lam + 2) ≤ Real.logb 2 (lam + 2) := ssre_logb_ge (by linarith)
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

/-- The constant `KT` for `M = 2^112`. -/
private lemma ssre_KT :
    ((2 : ℝ) ^ 112) ^ ((1 : ℝ) / 4) * Real.sqrt 2 * Real.sqrt (Real.log (2 ^ 112) + 2) ≤
      9 * 2 ^ 29 := by
  have h1 : ((2 : ℝ) ^ 112) ^ ((1 : ℝ) / 4) = 2 ^ 28 := by
    rw [show ((2 : ℝ) ^ 112) = ((2 : ℝ) ^ 28) ^ (4 : ℕ) by ring,
      show ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h3 : Real.sqrt (Real.log (2 ^ 112) + 2) ≤ 9 := by
    rw [Real.sqrt_le_left (by norm_num), Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  rw [h1]
  have := mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by norm_num)
  nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (Real.log (2 ^ 112) + 2)]

set_option maxHeartbeats 800000 in
private lemma ssre_bound (lam : ℕ) (hlam : 1 ≤ lam) :
    sosBound lam ≤ (2 : ℝ) ^ (Real.sqrt 2 * lam + 2 ^ 64 * phiA3 lam) := by
  obtain ⟨hc1, hc2⟩ := ssre_c_bounds
  have hℓ0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hℓ1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  have hℓ69 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this; linarith
  set ℓ := Real.log 2 with hℓ
  have hs := hch_spec lam
  unfold sosBound
  rw [hLam_eq_hch]
  set h := hch lam with hh
  have hh2 := hs.1
  set n : ℕ := h - 1 with hn
  have hn1 : 1 ≤ n := by omega
  have hnR : (h : ℝ) = n + 1 := by
    have : h = n + 1 := by omega
    rw [this]; push_cast; ring
  have hlam' : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  clear_value n h
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hT0 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((n : ℝ) + 2)) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.sqrt_nonneg _)
  -- the weak lower bound at `n = h - 1`
  have hkey : cHR * Real.sqrt n ≤ lam * ℓ +
      2 ^ 22 * (n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((n : ℝ) + 2)) + 2 ^ 22 := by
    rcases hs.2.2 with h2 | hp
    · have : n = 1 := by omega
      rw [this]
      simp only [Nat.cast_one, Real.sqrt_one, mul_one]
      have : 0 ≤ (lam : ℝ) * ℓ := by positivity
      have h0 : 0 ≤ (2 : ℝ) ^ 22 * (1 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (1 + 2)) := by
        positivity
      linarith
    · have hw := thm_part_lower_weak n hn1
      have hp1 : (1 : ℝ) ≤ pcount n := by exact_mod_cast one_le_pcount n
      have hlog : Real.log (pcount n) < lam * ℓ := by
        have := Real.log_lt_log (by linarith) hp
        rwa [Real.log_pow] at this
      unfold pcount at hlog
      have : (2 : ℝ) ^ 22 * (n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((n : ℝ) + 2)) =
          2 ^ 22 * ((n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((n : ℝ) + 2))) := by ring
      linarith
  have hxle0 := ssre_x_le n (lam * ℓ) lam hn1' (by positivity)
    (by nlinarith) hkey
  clear hs hh hn
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ 112 := ⟨_, rfl⟩
  have hxle : (n : ℝ) + 2 ≤ M * ((lam : ℝ) + 1) ^ 2 := by rw [hM]; exact hxle0
  clear hxle0
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; norm_num
  have hlogM : Real.log M = 112 * ℓ := by rw [hM, Real.log_pow]; push_cast; ring
  obtain ⟨KT, hKT⟩ : ∃ KT : ℝ,
    KT = M ^ ((1 : ℝ) / 4) * Real.sqrt 2 * Real.sqrt (Real.log M + 2) := ⟨_, rfl⟩
  have hKTb : KT ≤ 9 * 2 ^ 29 := by rw [hKT, hM]; exact ssre_KT
  clear hM
  have hphi : phiA3 lam = phi lam := rfl
  have hφ1 : 1 ≤ phiA3 lam := by rw [hphi]; exact one_le_phi hlam'
  have hL2 : 1 ≤ Real.log ((lam : ℝ) + 2) := ssre_log_ge_one (by linarith)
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
  have hKT0 : 0 ≤ KT := by
    rw [hKT]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  -- the error term
  have hTq : (n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((n : ℝ) + 2)) ≤ KT * phiA3 lam := by
    have hr_le : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ ((n : ℝ) + 2) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hr_le
      (Real.sqrt_nonneg (Real.log ((n : ℝ) + 2)))
    have h2 := ssre_T_mono (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith) hxle
    have h3 := ssre_TQ M lam hM1 hlam'
    rw [← hKT] at h3
    unfold phiA3
    linarith
  clear hKT
  -- the exponent
  have hsq : 2 * Real.pi * Real.sqrt ((h : ℝ) / 3) = Real.sqrt 2 * cHR * Real.sqrt h := by
    have e : Real.sqrt 2 * Real.sqrt (2 / 3) * Real.sqrt h = 2 * Real.sqrt ((h : ℝ) / 3) := by
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity),
        show 2 * (2 / 3) * (h : ℝ) = 2 ^ 2 * ((h : ℝ) / 3) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    unfold cHR
    rw [show Real.sqrt 2 * (Real.pi * Real.sqrt (2 / 3)) * Real.sqrt h =
      Real.pi * (Real.sqrt 2 * Real.sqrt (2 / 3) * Real.sqrt h) by ring, e]
    ring
  have hsh : Real.sqrt h ≤ Real.sqrt n + 1 := by
    rw [Real.sqrt_le_left (by positivity), hnR]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hs2 : Real.sqrt 2 ≤ 1.5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hE : 2 * Real.pi * Real.sqrt ((h : ℝ) / 3) ≤
      Real.sqrt 2 * (lam * ℓ) + Real.sqrt 2 * (2 ^ 22 * (KT * phiA3 lam) + 2 ^ 22 + 3) := by
    rw [hsq]
    have h1 : cHR * Real.sqrt h ≤ cHR * Real.sqrt n + 3 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left hTq (show (0 : ℝ) ≤ 2 ^ 22 by norm_num)
    have h3 : cHR * Real.sqrt h ≤ lam * ℓ + (2 ^ 22 * (KT * phiA3 lam) + 2 ^ 22 + 3) := by
      nlinarith
    have := mul_le_mul_of_nonneg_left h3 hs20
    linarith
  -- the polynomial factor
  have hhM : (h : ℝ) ≤ M * ((lam : ℝ) + 2) ^ 2 := by
    have : ((lam : ℝ) + 1) ^ 2 ≤ ((lam : ℝ) + 2) ^ 2 := by nlinarith
    nlinarith
  have hP : Real.log ((4 * (h : ℝ) + 1) * (2 * (h : ℝ) + 1)) ≤ 233 * (ℓ * phiA3 lam) := by
    have hh1 : (2 : ℝ) ≤ h := by exact_mod_cast hh2
    have hq : (0 : ℝ) < ((lam : ℝ) + 2) ^ 4 := by positivity
    have hM0 : (0 : ℝ) < M := by linarith
    have hle : (4 * (h : ℝ) + 1) * (2 * (h : ℝ) + 1) ≤ 16 * (M ^ 2 * ((lam : ℝ) + 2) ^ 4) := by
      have hA : 4 * (h : ℝ) + 1 ≤ 5 * (M * ((lam : ℝ) + 2) ^ 2) := by nlinarith
      have hB : 2 * (h : ℝ) + 1 ≤ 3 * (M * ((lam : ℝ) + 2) ^ 2) := by nlinarith
      have := mul_le_mul hA hB (by positivity) (by positivity)
      nlinarith
    have hl := Real.log_le_log (by positivity) hle
    have e : Real.log (16 * (M ^ 2 * ((lam : ℝ) + 2) ^ 4)) =
        4 * ℓ + (2 * (112 * ℓ) + 4 * Real.log ((lam : ℝ) + 2)) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, hlogM, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast; ring
    rw [e] at hl
    have : 228 * ℓ ≤ 228 * (ℓ * phiA3 lam) := by nlinarith
    linarith
  have hℓφ : 0 ≤ ℓ * phiA3 lam := by positivity
  have hKφ : KT * phiA3 lam ≤ 9 * 2 ^ 29 * phiA3 lam :=
    mul_le_mul_of_nonneg_right hKTb (by linarith)
  have hX0 : 0 ≤ 2 ^ 22 * (KT * phiA3 lam) + 2 ^ 22 + 3 := by positivity
  have hX : Real.sqrt 2 * (2 ^ 22 * (KT * phiA3 lam) + 2 ^ 22 + 3) ≤
      1.5 * (2 ^ 22 * (9 * 2 ^ 29 * phiA3 lam) + 2 ^ 22 + 3) := by
    have := mul_le_mul_of_nonneg_right hs2 hX0
    nlinarith
  have hbig : (2 : ℝ) ^ 63 * phiA3 lam ≤ ℓ * (2 ^ 64 * phiA3 lam) := by nlinarith
  have key : Real.log ((4 * (h : ℝ) + 1) * (2 * (h : ℝ) + 1)) +
      2 * Real.pi * Real.sqrt ((h : ℝ) / 3) ≤ ℓ * (Real.sqrt 2 * lam + 2 ^ 64 * phiA3 lam) := by
    have e : ℓ * (Real.sqrt 2 * lam + 2 ^ 64 * phiA3 lam) =
        Real.sqrt 2 * (lam * ℓ) + ℓ * (2 ^ 64 * phiA3 lam) := by ring
    rw [e]
    nlinarith
  have hP0 : (0 : ℝ) < (4 * (h : ℝ) + 1) * (2 * (h : ℝ) + 1) := by positivity
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← hℓ]
  calc (4 * (h : ℝ) + 1) * (2 * (h : ℝ) + 1) * Real.exp (2 * Real.pi * Real.sqrt ((h : ℝ) / 3))
      = Real.exp (Real.log ((4 * (h : ℝ) + 1) * (2 * (h : ℝ) + 1)) +
          2 * Real.pi * Real.sqrt ((h : ℝ) / 3)) := by
        rw [Real.exp_add, Real.exp_log hP0]
    _ ≤ _ := Real.exp_le_exp.mpr key

theorem thm_sum_squares_rate_explicit : ThmSumSquaresRateExplicit := by
  intro lam hlam
  obtain ⟨D, _, hS⟩ := thm_sum_squares
  obtain ⟨r, F, F', hid, hr, -⟩ := hS lam hlam
  exact ⟨r, F, F', hid, hr.trans (ssre_bound lam hlam)⟩

end RingCSP.A3
