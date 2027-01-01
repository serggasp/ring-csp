module

public import RingCSP.Rcsp.PartBasic
public import RingCSP.Rcsp.PartHRL
public import RingCSP.Rcsp.PartHRU
public import RingCSP.Rcsp.SqrtPhi

@[expose] public section

namespace RingCSP.Rcsp

/-- Sublinear control of `w ^ (1/4) * √(log w)`. -/
private lemma pieces_rank_H1 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, 1 ≤ w →
      w ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log w) ≤ ε * Real.sqrt w + C := by
  refine ⟨2 / ε ^ 3, div_nonneg (by norm_num) (pow_nonneg hε.le 3), fun w hw => ?_⟩
  have hr1 : 1 ≤ w ^ ((1 : ℝ) / 4) := Real.one_le_rpow hw (by norm_num)
  have hr4 : (w ^ ((1 : ℝ) / 4)) ^ 4 = w := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ w by linarith)]
    norm_num
  generalize w ^ ((1 : ℝ) / 4) = r at hr1 hr4 ⊢
  subst hr4
  have hr0 : 0 ≤ r := by linarith
  have hlog : Real.log (r ^ 4) = 4 * Real.log r := by
    rw [Real.log_pow]; push_cast; ring
  have hsq : Real.sqrt (r ^ 4) = r ^ 2 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hlog, hsq]
  have hL0 : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hLr : Real.log r ≤ r := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < r by linarith)]
  have hq0 : 0 ≤ Real.sqrt (4 * Real.log r) := Real.sqrt_nonneg _
  have hq2 : Real.sqrt (4 * Real.log r) ^ 2 = 4 * Real.log r :=
    Real.sq_sqrt (by linarith)
  generalize Real.sqrt (4 * Real.log r) = q at hq0 hq2 ⊢
  generalize Real.log r = L at hL0 hLr hq2
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hεne : ε ≠ 0 := hε.ne'
  have k1 : 2 * ε * (r * q) ≤ ε ^ 2 * r ^ 2 + q ^ 2 := by nlinarith [sq_nonneg (ε * r - q)]
  have k2 : 4 * ε ^ 2 * L ≤ 4 * ε ^ 2 * r := by
    nlinarith [mul_le_mul_of_nonneg_left hLr hε2.le]
  have h3 : 4 * ε ^ 2 * r ≤ ε ^ 4 * r ^ 2 + 4 := by nlinarith [sq_nonneg (ε ^ 2 * r - 2)]
  have h2 : ε ^ 2 * q ^ 2 = 4 * ε ^ 2 * L := by rw [hq2]; ring
  have h1 := mul_le_mul_of_nonneg_left k1 hε2.le
  have k3 : 2 * ε ^ 3 * (r * q) ≤ 2 * ε ^ 4 * r ^ 2 + 4 := by nlinarith
  have key : 2 * ε ^ 3 * (r * q) ≤ 2 * ε ^ 3 * (ε * r ^ 2 + 2 / ε ^ 3) := by
    have e : 2 * ε ^ 3 * (ε * r ^ 2 + 2 / ε ^ 3) = 2 * ε ^ 4 * r ^ 2 + 4 := by
      field_simp
      ring
    rw [e]; exact k3
  exact le_of_mul_le_mul_left key (by have := pow_pos hε 3; linarith)

private lemma pieces_rank_T_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log x) ≤
      y ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log y) :=
  mul_le_mul (Real.rpow_le_rpow (by linarith) hxy (by norm_num))
    (Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hxy))
    (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _)

private lemma pieces_rank_log_ge_one {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have he : Real.exp 1 ≤ x := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have := Real.log_le_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at this

private lemma pieces_rank_logb_ge {x : ℝ} (hx : 1 ≤ Real.log x) :
    Real.log x ≤ Real.logb 2 x := by
  have hℓ0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hℓ1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  unfold Real.logb
  rw [le_div_iff₀ hℓ0]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ Real.log x by linarith)
    (show (0 : ℝ) ≤ 1 - Real.log 2 by linarith)]

private lemma pieces_rank_TQ (M lam : ℝ) (hM : 1 ≤ M) (hl : 1 ≤ lam) :
    (M * (lam + 1) ^ 2) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (M * (lam + 1) ^ 2)) ≤
      (M ^ ((1 : ℝ) / 4) * Real.sqrt 2 * Real.sqrt (Real.log M + 2)) *
        (Real.sqrt lam * Real.logb 2 (lam + 2)) := by
  have hℓ0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : 1 ≤ Real.log (lam + 2) := pieces_rank_log_ge_one (by linarith)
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
    have h3 : Real.log (lam + 2) ≤ Real.logb 2 (lam + 2) := pieces_rank_logb_ge (by linarith)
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

set_option maxHeartbeats 1000000 in
theorem pieces_rank : ∃ DP Ch : ℕ, ∀ lam : ℕ, 1 ≤ lam → ∀ h : ℕ, 2 ≤ h →
    (h = 2 ∨ (pcount (h - 1) : ℝ) < 2 ^ lam) →
    h ≤ Ch * (lam + 1) ^ 2 ∧
    ∀ a b : ℕ, a + b = 4 * h →
      Real.logb 2 ((2 * h + 1) * pcount a) + Real.logb 2 ((2 * h + 1) * pcount b) + 2 ≤
        2 * Real.sqrt 2 * lam + DP * phi lam := by
  classical
  obtain ⟨DL, hDL0, hDL⟩ := hr_lower
  have hℓ0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hℓ1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  have hc0 : 0 < Real.pi * Real.sqrt (2 / 3) := by positivity
  have hsq : ∀ n : ℕ, Real.pi * Real.sqrt (2 * (n : ℝ) / 3) =
      Real.pi * Real.sqrt (2 / 3) * Real.sqrt (n : ℝ) := by
    intro n
    rw [show 2 * (n : ℝ) / 3 = (2 / 3) * n by ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 / 3 by norm_num), mul_assoc]
  have hU : ∀ n : ℕ, Real.log (pcount n) ≤ Real.pi * Real.sqrt (2 / 3) * Real.sqrt n := by
    intro n; rw [← hsq n]; exact hr_upper n
  have hLo : ∀ n : ℕ, 1 ≤ n →
      Real.pi * Real.sqrt (2 / 3) * Real.sqrt n - DL * (n : ℝ) ^ ((1 : ℝ) / 4) *
        Real.sqrt (Real.log ((n : ℝ) + 2)) - DL ≤ Real.log (pcount n) := by
    intro n hn; rw [← hsq n]; exact hDL n hn
  set c : ℝ := Real.pi * Real.sqrt (2 / 3) with hc_def
  set ℓ : ℝ := Real.log 2 with hℓ_def
  set c₂ : ℝ := c / ℓ with hc₂_def
  have hc₂0 : 0 < c₂ := div_pos hc0 hℓ0
  have hp1 : ∀ n : ℕ, (1 : ℝ) ≤ pcount n := fun n => by exact_mod_cast one_le_pcount n
  have hpos : ∀ n : ℕ, (0 : ℝ) < pcount n := fun n => by linarith [hp1 n]
  have hlogb_U : ∀ n : ℕ, Real.logb 2 (pcount n) ≤ c₂ * Real.sqrt n := by
    intro n
    show Real.log (pcount n) / ℓ ≤ c₂ * Real.sqrt n
    rw [hc₂_def, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hU n) hℓ0.le
  set D₁ : ℝ := (DL + 1) / ℓ + c₂ with hD₁_def
  have hD1pos : 0 ≤ (DL + 1) / ℓ := div_nonneg (by linarith) hℓ0.le
  have hD10 : 0 ≤ D₁ := by rw [hD₁_def]; linarith
  have hc₂D₁ : c₂ ≤ D₁ := by rw [hD₁_def]; linarith
  have hc₂ℓ : c₂ * ℓ = c := div_mul_cancel₀ _ hℓ0.ne'
  have hDL_le : DL ≤ D₁ * ℓ := by
    have h2 : (DL + 1) / ℓ * ℓ = DL + 1 := div_mul_cancel₀ _ hℓ0.ne'
    rw [hD₁_def, add_mul, h2]
    linarith
  set ε : ℝ := c / (8 * (DL + 1)) with hε_def
  have hε0 : 0 < ε := div_pos hc0 (by linarith)
  obtain ⟨Cε, hCε0, hCε⟩ := pieces_rank_H1 ε hε0
  have hεDL : 2 * ε * DL ≤ c / 4 := by
    have hfr : DL / (DL + 1) ≤ 1 := (div_le_one (show (0 : ℝ) < DL + 1 by linarith)).2 (by linarith)
    have e : 2 * ε * DL = c / 4 * (DL / (DL + 1)) := by
      rw [hε_def]; field_simp; ring
    rw [e]
    exact mul_le_of_le_one_right (by linarith) hfr
  set Y : ℝ := ℓ + DL * Cε + DL with hY_def
  have hY0 : ℓ ≤ Y := by
    rw [hY_def]; linarith [mul_nonneg hDL0 hCε0]
  set K1 : ℝ := 4 * Y / (3 * c) with hK1_def
  obtain ⟨Ch, hChR⟩ : ∃ Ch : ℕ, K1 ^ 2 + 1 ≤ (Ch : ℝ) := ⟨⌈K1 ^ 2 + 1⌉₊, Nat.le_ceil _⟩
  have hCh1 : (1 : ℝ) ≤ Ch := by linarith [sq_nonneg K1]
  have step1 : ∀ lam : ℕ, 1 ≤ lam → ∀ m : ℕ, 1 ≤ m → (pcount m : ℝ) < 2 ^ lam →
      (m : ℝ) + 1 ≤ (Ch : ℝ) * ((lam : ℝ) + 1) ^ 2 := by
    intro lam hlam m hm hlt
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlam' : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
    have hlog_lt : Real.log (pcount m) < lam * ℓ := by
      have := Real.log_lt_log (hpos m) hlt
      rw [Real.log_pow] at this
      exact this
    have hLo' := hLo m hm
    have hr_le : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ ((m : ℝ) + 2) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hsq_le : Real.sqrt ((m : ℝ) + 2) ≤ 2 * Real.sqrt m := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) + 2 by positivity),
        Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) by positivity),
        Real.sqrt_nonneg ((m : ℝ) + 2), Real.sqrt_nonneg (m : ℝ)]
    have hAbd : (m : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((m : ℝ) + 2)) ≤
        2 * ε * Real.sqrt m + Cε := by
      have h1 := mul_le_mul_of_nonneg_right hr_le (Real.sqrt_nonneg (Real.log ((m : ℝ) + 2)))
      have h2 := hCε ((m : ℝ) + 2) (by linarith)
      have h3 := mul_le_mul_of_nonneg_left hsq_le hε0.le
      linarith
    have hsm0 : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
    have hDA := mul_le_mul_of_nonneg_left hAbd hDL0
    have hεsm := mul_le_mul_of_nonneg_right hεDL hsm0
    have hmain : 3 / 4 * c * Real.sqrt m ≤ ((lam : ℝ) + 1) * Y := by
      rw [hY_def]
      linarith [mul_nonneg (show (0 : ℝ) ≤ lam by linarith)
        (add_nonneg (mul_nonneg hDL0 hCε0) hDL0)]
    have hsqrt_le : Real.sqrt m ≤ K1 * ((lam : ℝ) + 1) := by
      rw [hK1_def, div_mul_eq_mul_div, le_div_iff₀ (show (0 : ℝ) < 3 * c by linarith)]
      linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm_le : (m : ℝ) ≤ (K1 * ((lam : ℝ) + 1)) ^ 2 := by
      have := mul_self_le_mul_self hsm0 hsqrt_le
      rw [Real.mul_self_sqrt hm0] at this
      have e : (K1 * ((lam : ℝ) + 1)) ^ 2 = K1 * ((lam : ℝ) + 1) * (K1 * ((lam : ℝ) + 1)) := by ring
      rw [e]; exact this
    have h1 : (1 : ℝ) ≤ ((lam : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    have hCh' : K1 ^ 2 * ((lam : ℝ) + 1) ^ 2 + ((lam : ℝ) + 1) ^ 2 ≤
        (Ch : ℝ) * ((lam : ℝ) + 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hChR (sq_nonneg ((lam : ℝ) + 1))
      linarith
    linarith
  have step2 : ∀ lam : ℕ, 1 ≤ lam → ∀ m : ℕ, 1 ≤ m → (m = 1 ∨ (pcount m : ℝ) < 2 ^ lam) →
      c₂ * Real.sqrt m ≤
        lam + D₁ * (((m : ℝ) + 2) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((m : ℝ) + 2)) + 1) := by
    intro lam hlam m hm hcase
    have hT0 : 0 ≤ ((m : ℝ) + 2) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((m : ℝ) + 2)) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)
    have hlam0 : (0 : ℝ) ≤ lam := by positivity
    rcases hcase with rfl | hlt
    · rw [Nat.cast_one, Real.sqrt_one, mul_one]
      nlinarith [mul_nonneg hD10 hT0]
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hlog_lt : Real.log (pcount m) < lam * ℓ := by
        have := Real.log_lt_log (hpos m) hlt
        rw [Real.log_pow] at this
        exact this
      have hLo' := hLo m hm
      have hr_le : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ ((m : ℝ) + 2) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have hs : 0 ≤ Real.sqrt (Real.log ((m : ℝ) + 2)) := Real.sqrt_nonneg _
      have hT' := mul_le_mul_of_nonneg_right hr_le hs
      have hDT := mul_le_mul_of_nonneg_left hT' hDL0
      have hmain : c * Real.sqrt m ≤
          lam * ℓ + DL * (((m : ℝ) + 2) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((m : ℝ) + 2)) + 1) := by
        nlinarith
      have hc2m : c₂ * Real.sqrt m * ℓ = c * Real.sqrt m := by rw [← hc₂ℓ]; ring
      have hTD := mul_le_mul_of_nonneg_right hDL_le
        (show (0 : ℝ) ≤ ((m : ℝ) + 2) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((m : ℝ) + 2)) + 1 by
          linarith)
      have key : c₂ * Real.sqrt m * ℓ ≤
          (lam + D₁ * (((m : ℝ) + 2) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((m : ℝ) + 2)) + 1)) * ℓ := by
        linarith
      exact le_of_mul_le_mul_right key hℓ0
  obtain ⟨KT, hKT⟩ : ∃ KT : ℝ, KT = ((Ch : ℝ) + 1) ^ ((1 : ℝ) / 4) * Real.sqrt 2 *
      Real.sqrt (Real.log ((Ch : ℝ) + 1) + 2) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.logb 2 (2 * (Ch : ℝ) + 1) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]; exact Real.logb_nonneg (by norm_num) (by linarith)
  refine ⟨⌈2 * A + 4 + 2 * Real.sqrt 2 * D₁ * KT + 2 + 2 * Real.sqrt 2 * D₁ +
    2 * Real.sqrt 2 * c₂⌉₊, Ch, ?_⟩
  intro lam hlam h hh hcase
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hcase' : m = 1 ∨ (pcount m : ℝ) < 2 ^ lam := by
    rcases hcase with h1 | h1
    · left; omega
    · right; simpa using h1
  have hlam' : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hlam0 : (0 : ℝ) ≤ lam := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpart1 : (m : ℝ) + 1 ≤ (Ch : ℝ) * ((lam : ℝ) + 1) ^ 2 := by
    rcases hcase' with h1 | h1
    · subst h1
      have h4 : (4 : ℝ) ≤ ((lam : ℝ) + 1) ^ 2 := by nlinarith
      push_cast
      nlinarith [mul_le_mul hCh1 h4 (by norm_num) (by linarith)]
    · exact step1 lam hlam m hm h1
  have hnat : m + 1 ≤ Ch * (lam + 1) ^ 2 := by
    have : ((m + 1 : ℕ) : ℝ) ≤ ((Ch * (lam + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  refine ⟨hnat, ?_⟩
  intro a b hab
  have hab' : (a : ℝ) + b = 4 * ((m : ℝ) + 1) := by
    have : ((a + b : ℕ) : ℝ) = ((4 * (m + 1) : ℕ) : ℝ) := by rw [hab]
    push_cast at this; linarith only [this]
  have hH0 : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 1 := by positivity
  have hpa := hpos a
  have hpb := hpos b
  push_cast
  rw [Real.logb_mul hH0.ne' hpa.ne', Real.logb_mul hH0.ne' hpb.ne']
  have hLa := hlogb_U a
  have hLb := hlogb_U b
  have hsum : Real.sqrt a + Real.sqrt b ≤ 2 * (Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1)) := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)]
    have h2H := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * ((m : ℝ) + 1) by positivity)
    have hu := Real.sqrt_nonneg (2 * ((m : ℝ) + 1))
    have ha := Real.sq_sqrt (show (0 : ℝ) ≤ (a : ℝ) by positivity)
    have hb := Real.sq_sqrt (show (0 : ℝ) ≤ (b : ℝ) by positivity)
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  have hF4 : c₂ * Real.sqrt a + c₂ * Real.sqrt b ≤
      2 * Real.sqrt 2 * c₂ * Real.sqrt ((m : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left hsum hc₂0.le
    nlinarith
  have hsH : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt m + 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity),
      Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) by positivity),
      Real.sqrt_nonneg ((m : ℝ) + 1), Real.sqrt_nonneg (m : ℝ)]
  have h2c : (0 : ℝ) ≤ 2 * Real.sqrt 2 * c₂ := mul_nonneg (by positivity) hc₂0.le
  have hsH2 := mul_le_mul_of_nonneg_left hsH h2c
  have hs2 := step2 lam hlam m hm hcase'
  have hs2' := mul_le_mul_of_nonneg_left hs2 (show (0 : ℝ) ≤ 2 * Real.sqrt 2 by positivity)
  have hQle : (m : ℝ) + 2 ≤ ((Ch : ℝ) + 1) * ((lam : ℝ) + 1) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((lam : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hTQ : ((m : ℝ) + 2) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log ((m : ℝ) + 2)) ≤
      KT * phi lam := by
    have hmono := pieces_rank_T_mono (show (1 : ℝ) ≤ (m : ℝ) + 2 by linarith) hQle
    have hTQ' := pieces_rank_TQ ((Ch : ℝ) + 1) (lam : ℝ) (by linarith) hlam'
    rw [hKT]
    unfold phi
    linarith
  have hL2 : 1 ≤ Real.logb 2 ((lam : ℝ) + 2) :=
    le_trans (pieces_rank_log_ge_one (x := (lam : ℝ) + 2) (by linarith))
      (pieces_rank_logb_ge (pieces_rank_log_ge_one (x := (lam : ℝ) + 2) (by linarith)))
  have hlog2H : Real.logb 2 (2 * ((m : ℝ) + 1) + 1) ≤
      A + 2 * Real.logb 2 ((lam : ℝ) + 2) := by
    have e1 : ((lam : ℝ) + 1) ^ 2 ≤ ((lam : ℝ) + 2) * ((lam : ℝ) + 2) := by
      have : ((lam : ℝ) + 2) * ((lam : ℝ) + 2) = ((lam : ℝ) + 1) ^ 2 + (2 * (lam : ℝ) + 3) := by
        ring
      rw [this]; linarith only [hlam']
    have e2 : (1 : ℝ) ≤ ((lam : ℝ) + 2) * ((lam : ℝ) + 2) :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hlam']) (by linarith only [hlam'])
    have hle : 2 * ((m : ℝ) + 1) + 1 ≤
        (2 * (Ch : ℝ) + 1) * (((lam : ℝ) + 2) * ((lam : ℝ) + 2)) := by
      have := mul_le_mul_of_nonneg_left e1 (show (0 : ℝ) ≤ Ch by positivity)
      linarith only [this, e2, hpart1]
    have h1 := (Real.logb_le_logb (show (1 : ℝ) < 2 by norm_num) (show (0 : ℝ) < 2 * ((m : ℝ) + 1) + 1 by positivity)
      (show (0 : ℝ) < (2 * (Ch : ℝ) + 1) * (((lam : ℝ) + 2) * ((lam : ℝ) + 2)) by positivity)).2 hle
    rw [Real.logb_mul (show (2 * (Ch : ℝ) + 1) ≠ 0 by positivity)
        (show ((lam : ℝ) + 2) * ((lam : ℝ) + 2) ≠ 0 by positivity),
      Real.logb_mul (show ((lam : ℝ) + 2) ≠ 0 by positivity)
        (show ((lam : ℝ) + 2) ≠ 0 by positivity)] at h1
    rw [hA]; linarith
  have hφ1 : 1 ≤ phi lam := one_le_phi hlam'
  have hφ0 : 0 ≤ phi lam := phi_nonneg hlam0
  have hφL : Real.logb 2 ((lam : ℝ) + 2) ≤ phi lam := by
    unfold phi
    have hs1 : 1 ≤ Real.sqrt lam := by
      have := Real.sqrt_le_sqrt hlam'
      rwa [Real.sqrt_one] at this
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (show (0 : ℝ) ≤ Real.logb 2 ((lam : ℝ) + 2) by linarith)]
  have hD1nn : (0 : ℝ) ≤ 2 * Real.sqrt 2 * D₁ := mul_nonneg (by positivity) hD10
  have hT8 := mul_le_mul_of_nonneg_left hTQ hD1nn
  have hD1φ := mul_le_mul_of_nonneg_left hφ1 hD1nn
  have hC := mul_le_mul_of_nonneg_left hφ1
    (show (0 : ℝ) ≤ 2 + 2 * Real.sqrt 2 * c₂ by positivity)
  have hX := mul_le_mul_of_nonneg_left hφL
    (show (0 : ℝ) ≤ 2 * A + 4 by linarith)
  have hY := mul_le_mul_of_nonneg_left hL2 hA0
  have hDP := mul_le_mul_of_nonneg_right
    (Nat.le_ceil (2 * A + 4 + 2 * Real.sqrt 2 * D₁ * KT + 2 + 2 * Real.sqrt 2 * D₁ +
      2 * Real.sqrt 2 * c₂)) hφ0
  linarith [hLa, hLb, hF4, hsH2, hs2', hlog2H, hT8, hD1φ, hC, hX, hY, hDP]
