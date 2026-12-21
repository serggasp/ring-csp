module

public import RingCSP.Zamir.ZSBounds

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

set_option maxHeartbeats 1600000 in
/-- The set cover rate of the reduction's instances: for universes of size `N ≤ A (m+1) s + A`
(and `N ≥ 2^81`, `N ≥ m + 4`), `κ log₂(1/κ) N ≤ D r(m) + D` with `k = 3`. -/
theorem scRate_three_le (A : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ m N : ℕ, 2 ^ 81 ≤ N → m + 4 ≤ N → N ≤ A * (m + 1) * zSm m + A →
      scRate 3 N ≤ D * zRate m + D := by
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * ((A : ℝ) + 1) := ⟨_, rfl⟩
  have hK4 : 4 ≤ K := by rw [hK]; linarith
  have hK0 : 0 ≤ K := by linarith
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hlog2K : 0 ≤ Real.logb 2 (2 * K) := Real.logb_nonneg (by norm_num) h2K
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.logb 2 (2 * K) + 2 := ⟨_, rfl⟩
  have hC₁2 : 2 ≤ C₁ := by linarith
  have hlogC₁ : 0 ≤ Real.logb 2 C₁ := Real.logb_nonneg (by norm_num) (by linarith)
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = Real.logb 2 C₁ + 1 := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by linarith
  have hKC₂ : 0 ≤ K * C₂ := mul_nonneg hK0 hC₂0
  refine ⟨24 * K * C₂ + 1, by linarith, ?_⟩
  intro m N hN hmN hNA
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.logb 2 ((m : ℝ) + 4) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.logb 2 x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  -- the size of `x = log₂(m+4)`
  have hx2 : 2 ≤ x := by
    rw [hx, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_two]
    linarith
  have hx0 : 0 < x := by linarith
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_logb_iff_rpow_le (by norm_num) hx0, Real.rpow_one]
    linarith
  have hy0 : 0 ≤ y := by rw [hy]; exact Real.rpow_nonneg hx0.le _
  have hy1 : 1 ≤ y := by rw [hy]; exact Real.one_le_rpow (by linarith) (by norm_num)
  have hy4 : y ^ 4 = x := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hyx : y ≤ x := by
    rw [← hy4]
    nlinarith [mul_nonneg (sub_nonneg.2 hy1) (by positivity : (0 : ℝ) ≤ y ^ 3 + y ^ 2 + y)]
  have hxle : x ≤ 2 * ((m : ℝ) + 4) := by
    have hl2 := Real.log_two_gt_d9
    have hlm := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 4)
    rw [hx, Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 4)
      (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)]
  -- `ℓ = log₂ x ≤ 8 x^{1/4}`
  have hℓy : ℓ ≤ 8 * y := by
    have hl2 := Real.log_two_gt_d9
    have hly := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
    have hlogx : Real.log x = 4 * Real.log y := by
      rw [hy, Real.log_rpow hx0]; ring
    rw [hℓ, Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hy0 (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)]
  have hQ : ℓ / y ≤ 8 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  -- the cover size `N ≤ K (m+1) y`
  have hzS := zSm_real m
  have hs1 : ((zSm m : ℝ) - 1) ^ 4 ≤ x := by rw [hx]; exact hzS.1
  have hS2 := zSm_spec m
  have hsR : (2 : ℝ) ≤ (zSm m : ℝ) := by exact_mod_cast hS2.1
  have hsy : (zSm m : ℝ) - 1 ≤ y := by
    by_contra h
    push Not at h
    have : y ^ 4 < ((zSm m : ℝ) - 1) ^ 4 := pow_lt_pow_left₀ h hy0 (by norm_num)
    linarith
  have hs2y : (zSm m : ℝ) ≤ 2 * y := by linarith
  have hNA' : (N : ℝ) ≤ (A : ℝ) * ((m : ℝ) + 1) * (zSm m : ℝ) + (A : ℝ) := by
    exact_mod_cast hNA
  have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hNy : (N : ℝ) ≤ K * ((m : ℝ) + 1) * y := by
    have ha : (A : ℝ) * ((m : ℝ) + 1) * (zSm m : ℝ) ≤ (A : ℝ) * ((m : ℝ) + 1) * (2 * y) :=
      mul_le_mul_of_nonneg_left hs2y (mul_nonneg hA hm1)
    have hb : (1 : ℝ) ≤ ((m : ℝ) + 1) * (2 * y) := by nlinarith
    have hc : (A : ℝ) ≤ (A : ℝ) * (((m : ℝ) + 1) * (2 * y)) := by
      have := mul_le_mul_of_nonneg_left hb hA
      linarith
    have hd : (0 : ℝ) ≤ ((m : ℝ) + 1) * y := mul_nonneg hm1 hy0
    rw [hK]
    nlinarith
  -- the cover size `N ≤ 2K (m+4)^2`
  have hNy' : (N : ℝ) ≤ 2 * K * (((m : ℝ) + 4) * ((m : ℝ) + 4)) := by
    have h1 : ((m : ℝ) + 1) * y ≤ ((m : ℝ) + 4) * (2 * ((m : ℝ) + 4)) :=
      mul_le_mul (by linarith) (by linarith) hy0 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hK0]
  have hNR : (2 : ℝ) ^ 81 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hNR
  have hmN : (m : ℝ) + 4 ≤ N := by exact_mod_cast hmN
  -- the logarithm of the cover size
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.logb 2 (N : ℝ) := ⟨_, rfl⟩
  have hLx : x ≤ L := by
    rw [hL, hx]
    exact (Real.logb_le_logb (by norm_num) (by positivity) hNpos).2 hmN
  have hLpos : 0 < L := by linarith
  have hLC : L ≤ C₁ * x := by
    have h1 : L ≤ Real.logb 2 (2 * K * (((m : ℝ) + 4) * ((m : ℝ) + 4))) := by
      rw [hL]
      exact (Real.logb_le_logb (by norm_num) hNpos (mul_pos (by linarith) (by positivity))).2 hNy'
    have hm4 : (m : ℝ) + 4 ≠ 0 := by positivity
    have h2K0 : 2 * K ≠ 0 := ne_of_gt (by linarith)
    rw [Real.logb_mul h2K0 (mul_ne_zero hm4 hm4), Real.logb_mul hm4 hm4, ← hx] at h1
    rw [hC₁]
    nlinarith [mul_nonneg hlog2K (by linarith : (0 : ℝ) ≤ x - 1)]
  have hLℓ : Real.logb 2 L ≤ C₂ * ℓ := by
    have h1 : Real.logb 2 L ≤ Real.logb 2 (C₁ * x) :=
      (Real.logb_le_logb (by norm_num) hLpos (mul_pos (by linarith) hx0)).2 hLC
    have hC1ne : C₁ ≠ 0 := ne_of_gt (by linarith)
    rw [Real.logb_mul hC1ne hx0.ne', ← hℓ] at h1
    rw [hC₂]
    nlinarith [mul_nonneg hlogC₁ (by linarith : (0 : ℝ) ≤ ℓ - 1)]
  -- square roots
  have hsx : Real.sqrt x = y ^ 2 := by
    have : x = (y ^ 2) ^ 2 := by rw [← hy4]; ring
    rw [this]
    exact Real.sqrt_sq (by positivity)
  have hsxpos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsLx : Real.sqrt x ≤ Real.sqrt L := Real.sqrt_le_sqrt hLx
  have hLsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLpos.le
  have hsL1 : 1 ≤ Real.sqrt L := by nlinarith
  have hsLpos : 0 < Real.sqrt L := by linarith
  -- the main chain
  have hzR : zRate m = m * ℓ / y := by
    rw [zRate, ← hx, ← hℓ, ← hy]
  have hT : ((m : ℝ) + 1) * ℓ / y = zRate m + ℓ / y := by
    rw [hzR]; ring
  have hfin : 3 * K * C₂ * (zRate m + ℓ / y) ≤ (24 * K * C₂ + 1) * zRate m + (24 * K * C₂ + 1) := by
    nlinarith [mul_nonneg hKC₂ (sub_nonneg.2 hQ), mul_nonneg hKC₂ (zRate_nonneg m), zRate_nonneg m]
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hkey1 : 3 / Real.sqrt L * Real.logb 2 (1 / (3 / Real.sqrt L)) * (N : ℝ) ≤
      3 / Real.sqrt L * Real.logb 2 L * (N : ℝ) := by
    have hpos : 0 < 1 / (3 / Real.sqrt L) := by
      apply div_pos one_pos (div_pos (by norm_num) hsLpos)
    have hle : Real.logb 2 (1 / (3 / Real.sqrt L)) ≤ Real.logb 2 L := by
      apply (Real.logb_le_logb (by norm_num) hpos hLpos).2
      rw [one_div_div]
      nlinarith
    have hc : (0 : ℝ) ≤ 3 / Real.sqrt L * (N : ℝ) := by positivity
    calc 3 / Real.sqrt L * Real.logb 2 (1 / (3 / Real.sqrt L)) * (N : ℝ)
        = (3 / Real.sqrt L * (N : ℝ)) * Real.logb 2 (1 / (3 / Real.sqrt L)) := by ring
      _ ≤ (3 / Real.sqrt L * (N : ℝ)) * Real.logb 2 L := mul_le_mul_of_nonneg_left hle hc
      _ = 3 / Real.sqrt L * Real.logb 2 L * (N : ℝ) := by ring
  have hb : 3 / Real.sqrt L * Real.logb 2 L * (N : ℝ) ≤
      3 / Real.sqrt L * (C₂ * ℓ) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLℓ (by positivity)) hN0
  have hc' : 3 / Real.sqrt L ≤ 3 / Real.sqrt x :=
    div_le_div_of_nonneg_left (by norm_num) hsxpos hsLx
  have hCℓ : 0 ≤ C₂ * ℓ := mul_nonneg hC₂0 (by linarith)
  have hcc : 3 / Real.sqrt L * (C₂ * ℓ) * (N : ℝ) ≤ 3 / Real.sqrt x * (C₂ * ℓ) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hCℓ) hN0
  have hd : 3 / Real.sqrt x * (C₂ * ℓ) * (N : ℝ) ≤
      3 / Real.sqrt x * (C₂ * ℓ) * (K * ((m : ℝ) + 1) * y) :=
    mul_le_mul_of_nonneg_left hNy (mul_nonneg (by positivity) hCℓ)
  have he : 3 / Real.sqrt x * (C₂ * ℓ) * (K * ((m : ℝ) + 1) * y) =
      3 * K * C₂ * (((m : ℝ) + 1) * ℓ / y) := by
    rw [hsx]
    field_simp
  simp only [scRate]
  rw [← hL, show ((3 : ℕ) : ℝ) = 3 by norm_num]
  have hT' : 3 * K * C₂ * (((m : ℝ) + 1) * ℓ / y) =
      3 * K * C₂ * (zRate m + ℓ / y) := by rw [hT]
  linarith [hkey1, hb, hcc, hd, he, hT', hfin]

end RingCSP.Zamir
