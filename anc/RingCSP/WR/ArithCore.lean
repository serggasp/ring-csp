module

public import RingCSP.WR.ArithParams
public import RingCSP.Group2.G2Mono

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

private lemma WRA2_comb (A B nPr Pn prof Q Rr : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (h0 : 0 ≤ nPr)
    (hnP : nPr ≤ Pn) (hP1 : 1 ≤ Pn) (hp0 : 0 ≤ prof) (hpq : prof ≤ Q + Rr) (hQ : 1 ≤ Q)
    (hR : 1 ≤ Rr) :
    A * (B * ((nPr * (prof + 1) + 1) + 1) + 1) + 1 ≤ 8 * (A * B * Pn * Q * Rr) := by
  have hP : 0 ≤ Pn := h0.trans hnP
  have h1 : nPr * (prof + 1) ≤ Pn * (Q + Rr + 1) :=
    mul_le_mul hnP (by linarith) (by linarith) hP
  have h2 : Q + Rr + 1 ≤ 3 * (Q * Rr) := by nlinarith
  have h3 : Pn * (Q + Rr + 1) ≤ Pn * (3 * (Q * Rr)) := mul_le_mul_of_nonneg_left h2 hP
  have hZ : 1 ≤ Pn * Q * Rr := by
    have : 1 ≤ Pn * Q := by nlinarith
    nlinarith
  have h4 : (nPr * (prof + 1) + 1) + 1 ≤ 5 * (Pn * Q * Rr) := by nlinarith
  have h5 : B * ((nPr * (prof + 1) + 1) + 1) + 1 ≤ 6 * (B * (Pn * Q * Rr)) := by
    have : B * ((nPr * (prof + 1) + 1) + 1) ≤ B * (5 * (Pn * Q * Rr)) :=
      mul_le_mul_of_nonneg_left h4 (by linarith)
    have : 1 ≤ B * (Pn * Q * Rr) := by nlinarith
    nlinarith
  have h6 : A * (B * ((nPr * (prof + 1) + 1) + 1) + 1) ≤ A * (6 * (B * (Pn * Q * Rr))) :=
    mul_le_mul_of_nonneg_left h5 (by linarith)
  have : 1 ≤ A * (B * (Pn * Q * Rr)) := by
    have : 1 ≤ B * (Pn * Q * Rr) := by nlinarith
    nlinarith
  nlinarith

private lemma WRA2_cube (m : ℕ) (hm : 10 ≤ m) : m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ 2 m]
    have h10 : 10 * (m * m) ≤ m * (m * m) := Nat.mul_le_mul_right _ hm
    have : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by ring_nf; nlinarith
    omega

private lemma WRA2_grow (ℓ : ℕ) (hℓ : 1024 ≤ ℓ) : 256 * (ℓ + 2) ^ 2 ≤ 2 ^ ℓ := by
  have := WRA2_cube ℓ (by omega)
  nlinarith

private lemma WRA2_logb_le (x : ℝ) (hx : 0 < x) : Real.logb 2 x ≤ 3 * Real.sqrt x := by
  have h1 := Real.log_le_rpow_div hx.le (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at h1
  have h2 := Real.log_two_gt_d9
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

private lemma WRA2_amgm (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt x * Real.sqrt y ≤ (x + y) / 2 := by
  nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy]

private lemma WRA2_quarter (n lam : ℝ) (hn : 1 ≤ n) (hl : 0 ≤ lam) (h : (16 * lam) ^ 2 ≤ n) :
    4 * n ^ ((3 : ℝ) / 4) * Real.sqrt lam ≤ n := by
  have hn0 : 0 ≤ n := by linarith
  have hq : 4 * Real.sqrt lam ≤ n ^ ((1 : ℝ) / 4) := by
    have e1 : 4 * Real.sqrt lam = Real.sqrt (16 * lam) := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [e1, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
    norm_num
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by positivity) hn0).mpr h
  calc 4 * n ^ ((3 : ℝ) / 4) * Real.sqrt lam = n ^ ((3 : ℝ) / 4) * (4 * Real.sqrt lam) := by ring
    _ ≤ n ^ ((3 : ℝ) / 4) * n ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = n := by rw [← Real.rpow_add (by linarith)]; norm_num

private lemma WRA2_rate (Lr Br n lam : ℝ) (hB : 0 < Br) (hBn : Br ≤ n ^ ((3 : ℝ) / 4))
    (hnL : n ≤ Lr) (hl : lam ≤ 2 * Real.logb 2 n) (hl0 : 0 < lam) (hn : 1 < n) :
    RingCSP.Group2.rate Lr Br * Real.sqrt lam ≤ 3 * Lr := by
  have hn0 : 0 < n := by linarith
  have hL0 : 0 < Lr := by linarith
  have h14 : n ^ ((1 : ℝ) / 4) ≤ Lr / Br := by
    rw [le_div_iff₀ hB]
    calc n ^ ((1 : ℝ) / 4) * Br ≤ n ^ ((1 : ℝ) / 4) * n ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hBn (by positivity)
      _ = n := by rw [← Real.rpow_add hn0]; norm_num
      _ ≤ Lr := hnL
  set X := Real.logb 2 (2 + Lr / Br)
  have hX : lam ≤ 8 * X := by
    have h1 : Real.logb 2 (n ^ ((1 : ℝ) / 4)) ≤ X :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith [div_pos hL0 hB])
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn0] at h1
    linarith
  have hX0 : 0 < X := by linarith
  have hs : Real.sqrt lam ≤ 3 * Real.sqrt X := by
    calc Real.sqrt lam ≤ Real.sqrt (3 ^ 2 * X) := Real.sqrt_le_sqrt (by linarith)
      _ = 3 * Real.sqrt X := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  unfold RingCSP.Group2.rate
  rw [div_mul_eq_mul_div, div_le_iff₀ hsX]
  nlinarith

set_option maxHeartbeats 800000 in
theorem arith_core (k : ℕ) (hk : 2 ≤ k) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ν : ℕ, n₀ ≤ n → 1 ≤ ν →
      29 * LD (ΔW k n) + 19 ≤ n ∧ coreCost c₀ k n ν ≤ wrBound c n ν := by
  obtain ⟨C, hC, n₁, hA⟩ := arith_params k hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  set K₁ : ℝ := 6 * k * (1 + C) + 26 * k * C + 3 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨11 + 2 * k + 3 * c₀ * K₁, by positivity, max n₁ (2 ^ 1024), ?_⟩
  intro n ν hn hν
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hA n (le_of_max_le_left hn)
  refine ⟨h1, ?_⟩
  have hn2 : 2 ^ 1024 ≤ n := le_of_max_le_right hn
  have hn0 : n ≠ 0 := by
    have : 1 ≤ 2 ^ 1024 := Nat.one_le_two_pow
    omega
  have hℓ : 1024 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn2
  clear hn hn2
  have hnl : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have hnu : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hgrow := WRA2_grow (Nat.log 2 n) hℓ
  set ℓ := Nat.log 2 n with hℓdef
  have hℓ3 : ℓ + 3 ≤ n := by
    have : ℓ + 2 ≤ (ℓ + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hn4 : 4 ≤ n := by omega
  -- real facts
  set N : ℝ := (n : ℝ) with hNdef
  have hN4 : (4 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hn4
  have hN0 : 0 < N := by linarith
  have hνR : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  set L := Real.logb 2 N with hLdef
  set lam := Real.logb 2 (N + 4) with hlamdef
  have hLℓ : (ℓ : ℝ) ≤ L := by
    have := Real.natLog_le_logb n 2; simpa using this
  have hlamu : lam < ℓ + 2 := by
    rw [hlamdef, Real.logb_lt_iff_lt_rpow one_lt_two (by linarith)]
    rw [show ((ℓ : ℝ) + 2) = ((ℓ + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have : n + 4 < 2 ^ (ℓ + 2) := by rw [pow_succ]; omega
    rw [hNdef]; exact_mod_cast this
  have hℓR : (1024 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hLpos : 0 < L := by linarith
  have hLlam : L ≤ lam := Real.logb_le_logb_of_le one_lt_two hN0 (by linarith)
  have hlam2 : lam ≤ 2 * L := by linarith
  have hlam_ge : 2 ≤ lam := by
    rw [hlamdef, Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; norm_num; linarith
  set μ := Real.logb 2 lam with hμdef
  have hμ : 1 ≤ μ := by
    rw [hμdef, Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; norm_num; linarith
  have hLLμ : Real.logb 2 L ≤ μ := Real.logb_le_logb_of_le one_lt_two hLpos hLlam
  have hlamN : lam + 1 ≤ N := by
    have : ((ℓ + 3 : ℕ) : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hℓ3
    push_cast at this; linarith
  have hslam0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr (by linarith)
  have hslam : Real.sqrt lam ≤ lam := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  have hslamL : Real.sqrt lam ≤ 3 / 2 * Real.sqrt L := by
    calc Real.sqrt lam ≤ Real.sqrt ((3 / 2) ^ 2 * L) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 3 / 2 * Real.sqrt L := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hN34 : (0 : ℝ) ≤ N ^ ((3 : ℝ) / 4) := by positivity
  have hN34N : N ^ ((3 : ℝ) / 4) ≤ N := by
    calc N ^ ((3 : ℝ) / 4) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = N := Real.rpow_one N
  -- the pieces
  set a : ℕ := n / 2 ^ sW k n + 1 with ha
  set b : ℕ := k * n / (ℓ + 1) with hb
  set Lr : ℝ := ((UW k n (ΔW k n) ν + gW n ^ 2 : ℕ) : ℝ) with hLr
  set Br : ℝ := ((PW n (ΔW k n) + gW n : ℕ) : ℝ) with hBr
  have hg2 : 2 ≤ gW n := le_max_left _ _
  have hBr0 : 0 < Br := by
    rw [hBr]; exact_mod_cast (show 0 < PW n (ΔW k n) + gW n by omega)
  set R : ℝ := c₀ * RingCSP.Group2.rate Lr Br with hR
  have hR0 : 0 ≤ R := by
    have := RingCSP.Group2.rate_nonneg (L := Lr) (by positivity) hBr0
    positivity
  -- step 1: the product bound
  have hnPr0 : (0 : ℝ) < (nPrW n (ΔW k n) : ℝ) := by
    have : 0 < nPrW n (ΔW k n) := by unfold nPrW; positivity
    exact_mod_cast this
  have hnPr : (nPrW n (ΔW k n) : ℝ) ≤ (2 : ℝ) ^ (N ^ ((3 : ℝ) / 4)) :=
    (Real.logb_le_iff_le_rpow one_lt_two hnPr0).mp h7
  have hprof : profCost c₀ k n (ΔW k n) ν ≤
      (2 : ℝ) ^ (3 * N ^ ((3 : ℝ) / 4)) * (ν + 1) + (2 : ℝ) ^ R := by
    have := h8 ν
    unfold profCost
    rw [← hLr, ← hBr, ← hR]
    push_cast at this ⊢
    linarith
  have hprof0 : 0 ≤ profCost c₀ k n (ΔW k n) ν := by
    unfold profCost; positivity
  have step1 : coreCost c₀ k n ν ≤ 8 * ((2 : ℝ) ^ a * (2 : ℝ) ^ b * (2 : ℝ) ^ (N ^ ((3 : ℝ) / 4)) *
      ((2 : ℝ) ^ (3 * N ^ ((3 : ℝ) / 4)) * (ν + 1)) * (2 : ℝ) ^ R) := by
    unfold coreCost sparseCost
    apply WRA2_comb
    · exact one_le_pow₀ (by norm_num)
    · exact one_le_pow₀ (by norm_num)
    · exact hnPr0.le
    · exact hnPr
    · exact Real.one_le_rpow (by norm_num) hN34
    · exact hprof0
    · exact hprof
    · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
        (by linarith)
    · exact Real.one_le_rpow (by norm_num) hR0
  -- step 2: as one power of 2
  set D : ℝ := 3 + (a : ℝ) + (b : ℝ) + (N ^ ((3 : ℝ) / 4) + 3 * N ^ ((3 : ℝ) / 4)) + R +
    Real.logb 2 (ν + 1) with hD
  have step2 : 8 * ((2 : ℝ) ^ a * (2 : ℝ) ^ b * (2 : ℝ) ^ (N ^ ((3 : ℝ) / 4)) *
      ((2 : ℝ) ^ (3 * N ^ ((3 : ℝ) / 4)) * (ν + 1)) * (2 : ℝ) ^ R) = (2 : ℝ) ^ D := by
    rw [hD]
    simp only [Real.rpow_add two_pos]
    rw [Real.rpow_logb two_pos (by norm_num) (by positivity), Real.rpow_natCast, Real.rpow_natCast]
    norm_num
    ring
  -- step 3: the exponent
  have hCμ1 : (LD (ΔW k n) : ℝ) ≤ C * μ :=
    h3.trans (mul_le_mul_of_nonneg_left hLLμ hC.le)
  have hCμ2 : (Nat.clog 2 (96 * ΔW k n * LD (ΔW k n)) : ℝ) ≤ C * μ :=
    h2.trans (mul_le_mul_of_nonneg_left hLLμ hC.le)
  have hg2R : ((gW n ^ 2 : ℕ) : ℝ) ≤ N := h6.trans hN34N
  set W := (N + ν) * μ with hW
  have hNW : N + ν ≤ W := le_mul_of_one_le_right (by positivity) hμ
  have hμW : μ ≤ W := le_mul_of_one_le_left (by linarith) (by linarith)
  have hLrN : N ≤ Lr := by
    have : n ≤ UW k n (ΔW k n) ν + gW n ^ 2 := by
      unfold UW
      have : n ≤ 6 * k * (n + LD (ΔW k n)) :=
        le_trans (Nat.le_add_right n _) (Nat.le_mul_of_pos_left _ (by omega))
      omega
    rw [hLr, hNdef]; exact_mod_cast this
  have hLrW : Lr ≤ K₁ * W := by
    rw [hLr]; unfold UW; push_cast; rw [← hNdef]
    push_cast at hg2R
    have hc0 : (0 : ℝ) ≤ (Nat.clog 2 (96 * ΔW k n * LD (ΔW k n)) : ℝ) := by positivity
    generalize ((LD (ΔW k n) : ℕ) : ℝ) = x at hCμ1 ⊢
    generalize ((Nat.clog 2 (96 * ΔW k n * LD (ΔW k n)) : ℕ) : ℝ) = y at hCμ2 hc0 ⊢
    generalize ((gW n : ℕ) : ℝ) = z at hg2R ⊢
    have e1 : 6 * k * (N + x) ≤ 6 * k * (1 + C) * W := by
      have hCW : C * μ ≤ C * W := mul_le_mul_of_nonneg_left hμW hC.le
      have : N + x ≤ (1 + C) * W := by linarith
      calc _ ≤ 6 * k * ((1 + C) * W) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have e2 : 2 * k * (13 * N + ν) * y ≤ 26 * k * C * W := by
      have : (13 * N + ν) * y ≤ 13 * C * W := by
        calc _ ≤ (13 * N + 13 * ν) * (C * μ) :=
              mul_le_mul (by linarith) hCμ2 hc0 (by linarith)
          _ = 13 * C * W := by rw [hW]; ring
      calc _ = 2 * k * ((13 * N + ν) * y) := by ring
        _ ≤ 2 * k * (13 * C * W) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have e3 : 3 * z ^ 2 ≤ 3 * W := by linarith
    rw [hK₁]
    linarith
  have hD1 : 3 * Real.sqrt lam ≤ 3 * N := by linarith
  have hD2 : (a : ℝ) * Real.sqrt lam ≤ 4 * N := by
    have ha' : (a : ℝ) ≤ 2 * N / Real.sqrt L + 1 := by
      rw [ha]; push_cast; linarith [h4]
    have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
    calc (a : ℝ) * Real.sqrt lam ≤ (2 * N / Real.sqrt L + 1) * Real.sqrt lam :=
          mul_le_mul_of_nonneg_right ha' hslam0.le
      _ = 2 * N / Real.sqrt L * Real.sqrt lam + Real.sqrt lam := by ring
      _ ≤ 2 * N / Real.sqrt L * (3 / 2 * Real.sqrt L) + N :=
          add_le_add (mul_le_mul_of_nonneg_left hslamL (by positivity)) (by linarith)
      _ = 4 * N := by field_simp; ring
  have hD3 : (b : ℝ) * Real.sqrt lam ≤ 2 * k * N := by
    have hb' : (b : ℝ) ≤ k * N / (ℓ + 1) := by
      rw [hb]
      have := Nat.cast_div_le (α := ℝ) (m := k * n) (n := ℓ + 1)
      push_cast at this; exact this
    have hl1 : (0 : ℝ) < ℓ + 1 := by positivity
    calc (b : ℝ) * Real.sqrt lam ≤ k * N / (ℓ + 1) * (2 * (ℓ + 1)) :=
          mul_le_mul hb' (by linarith) hslam0.le (by positivity)
      _ = 2 * k * N := by field_simp
  have hD4 : 4 * N ^ ((3 : ℝ) / 4) * Real.sqrt lam ≤ N := by
    apply WRA2_quarter N lam (by linarith) (by linarith)
    have hc : ((256 * (ℓ + 2) ^ 2 : ℕ) : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast hgrow
    have hc2 : ((2 ^ ℓ : ℕ) : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hnl
    push_cast at hc hc2
    have hsq : lam ^ 2 ≤ ((ℓ : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by linarith) hlamu.le 2
    calc (16 * lam) ^ 2 = 256 * lam ^ 2 := by ring
      _ ≤ 256 * ((ℓ : ℝ) + 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ ≤ N := hc.trans hc2
  have hD5 : R * Real.sqrt lam ≤ 3 * c₀ * Lr := by
    have hl0 : 0 < lam := by linarith only [hlam_ge]
    have hN1 : 1 < N := by linarith only [hN4]
    have h5' : Br ≤ N ^ ((3 : ℝ) / 4) := by rw [hBr]; exact h5
    have := WRA2_rate Lr Br N lam hBr0 h5' hLrN hlam2 hl0 hN1
    rw [hR, mul_assoc]
    calc c₀ * (RingCSP.Group2.rate Lr Br * Real.sqrt lam) ≤ c₀ * (3 * Lr) :=
          mul_le_mul_of_nonneg_left this hc₀.le
      _ = _ := by ring
  have hD6 : Real.logb 2 (ν + 1) * Real.sqrt lam ≤ 3 * (N + ν) := by
    have hl := WRA2_logb_le (ν + 1) (by positivity)
    have hm := WRA2_amgm (ν + 1) lam (by positivity) (by linarith)
    have hlog0 : 0 ≤ Real.logb 2 (ν + 1) := Real.logb_nonneg one_lt_two (by linarith)
    calc Real.logb 2 (ν + 1) * Real.sqrt lam ≤ 3 * Real.sqrt (ν + 1) * Real.sqrt lam :=
          mul_le_mul_of_nonneg_right hl hslam0.le
      _ = 3 * (Real.sqrt (ν + 1) * Real.sqrt lam) := by ring
      _ ≤ 3 * ((ν + 1 + lam) / 2) := by linarith
      _ ≤ 3 * (N + ν) := by linarith
  have hDle : D ≤ (11 + 2 * k + 3 * c₀ * K₁) * (N + ν) * μ / Real.sqrt lam := by
    rw [le_div_iff₀ hslam0]
    have expand : D * Real.sqrt lam = 3 * Real.sqrt lam + (a : ℝ) * Real.sqrt lam +
        (b : ℝ) * Real.sqrt lam + 4 * N ^ ((3 : ℝ) / 4) * Real.sqrt lam + R * Real.sqrt lam +
        Real.logb 2 (ν + 1) * Real.sqrt lam := by rw [hD]; ring
    rw [expand]
    have hNW' : N ≤ W := by linarith
    have hkW : 2 * k * N ≤ 2 * k * W := mul_le_mul_of_nonneg_left hNW' (by positivity)
    have hcL : 3 * c₀ * Lr ≤ 3 * c₀ * (K₁ * W) := mul_le_mul_of_nonneg_left hLrW (by positivity)
    have : (11 + 2 * k + 3 * c₀ * K₁) * (N + ν) * μ = 11 * W + 2 * k * W + 3 * c₀ * (K₁ * W) := by
      rw [hW]; ring
    rw [this]
    nlinarith
  calc coreCost c₀ k n ν ≤ (2 : ℝ) ^ D := step1.trans step2.le
    _ ≤ wrBound (11 + 2 * k + 3 * c₀ * K₁) n ν := by
      unfold wrBound
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hDle

end RingCSP.WR
