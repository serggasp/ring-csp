module

public import RingCSP.Sparse2.TPDefs
public import RingCSP.Cont.PRate
public import RingCSP.Cont.PMGlue

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack

private theorem TRate_poly (D : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → x ^ D ≤ K * (2 : ℝ) ^ x := by
  obtain ⟨K0, hK0⟩ := (tendsto_pow_const_div_const_pow_of_one_lt D (r := (2 : ℝ))
    (by norm_num)).bddAbove_range
  refine ⟨2 * max K0 1, by positivity, fun x hx => ?_⟩
  set n := ⌈x⌉₊
  have hxn : x ≤ n := Nat.le_ceil x
  have hn1 : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have h1 : (n : ℝ) ^ D / 2 ^ n ≤ K0 := hK0 ⟨n, rfl⟩
  have h2 : (n : ℝ) ^ D ≤ K0 * 2 ^ n := by
    rwa [div_le_iff₀ (by positivity)] at h1
  have h3 : (2 : ℝ) ^ n ≤ 2 * (2 : ℝ) ^ x := by
    rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ (n : ℝ) ≤ 2 ^ (x + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hn1.le
      _ = 2 * 2 ^ x := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  calc x ^ D ≤ (n : ℝ) ^ D := pow_le_pow_left₀ hx hxn D
    _ ≤ K0 * 2 ^ n := h2
    _ ≤ max K0 1 * 2 ^ n := by gcongr; exact le_max_left _ _
    _ ≤ max K0 1 * (2 * 2 ^ x) := by gcongr
    _ = 2 * max K0 1 * 2 ^ x := by ring

private theorem TRate_natlog (n : ℕ) (hn : 1 ≤ n) : Real.logb 2 (n : ℝ) ≤ n := by
  have h : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by exact_mod_cast hn) h
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this

private theorem TRate_Rpow (D : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ,
    Real.logb 2 ((k : ℝ) + 2) ^ D ≤ K * ((k : ℝ) + 2) := by
  obtain ⟨K, hK, h⟩ := TRate_poly D
  refine ⟨K, hK, fun k => ?_⟩
  have h0 : 0 ≤ Real.logb 2 ((k : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith [k.cast_nonneg (α := ℝ)])
  have := h _ h0
  rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at this

private theorem TRate_R1 (k : ℕ) : 1 ≤ Real.logb 2 ((k : ℝ) + 2) := by
  have := Real.logb_le_logb_of_le (b := 2) (x := 2) (by norm_num) (by norm_num)
    (show (2 : ℝ) ≤ k + 2 by linarith [k.cast_nonneg (α := ℝ)])
  rwa [Real.logb_self_eq_one (by norm_num)] at this

private theorem TRate_bPar (d k : ℕ) (hd : 2 ≤ d) :
    (bPar d k : ℝ) ≤ Real.logb 2 ((k : ℝ) + 2) + 2 := by
  set l₁ := Nat.log 2 (k + 2)
  have hL : Nat.log 2 (k + 4) ≤ l₁ + 1 := by
    have : Nat.log 2 (k + 4) ≤ Nat.log 2 ((k + 2) * 2) := Nat.log_mono_right (by omega)
    rwa [Nat.log_mul_base (by norm_num) (by omega)] at this
  have hL0 : Nat.log 2 (k + 4) ≠ 0 := by
    have : 1 ≤ Nat.log 2 (k + 4) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  have hN := Nat.log_lt_self 2 hL0
  have hT : bTarget k ≤ (l₁ + 1) ^ (2 * d) := by
    unfold bTarget
    have h1 : (Nat.log 2 (Nat.log 2 (k + 4)) + 1) ^ 2 ≤ (l₁ + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    calc l₁ * (Nat.log 2 (Nat.log 2 (k + 4)) + 1) ^ 2 ≤ (l₁ + 1) * (l₁ + 1) ^ 2 :=
          Nat.mul_le_mul (by omega) h1
      _ = (l₁ + 1) ^ 3 := by ring
      _ ≤ (l₁ + 1) ^ (2 * d) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb : bPar d k ≤ l₁ + 2 := by
    unfold bPar
    apply max_le (by omega)
    have := Nat.find_min' (p := fun b => bTarget k ≤ b ^ (2 * d) ∨ bTarget k ≤ b)
      ⟨bTarget k, Or.inr le_rfl⟩ (m := l₁ + 1) (Or.inl hT)
    omega
  have hl : (l₁ : ℝ) ≤ Real.logb 2 ((k : ℝ) + 2) := by
    have := Real.natLog_le_logb (k + 2) 2; push_cast at this; exact this
  have : (bPar d k : ℝ) ≤ l₁ + 2 := by exact_mod_cast hb
  linarith

private theorem TRate_clog (d k : ℕ) :
    (Nat.clog 2 (d * k) : ℝ) ≤ d + 1 + Real.logb 2 ((k : ℝ) + 2) := by
  set l₁ := Nat.log 2 (k + 2)
  have h1 : d * k ≤ 2 ^ (d + (l₁ + 1)) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self).le
      (le_trans (by omega) (Nat.lt_pow_succ_log_self (by norm_num) (k + 2)).le)
  have h2 := Nat.clog_le_of_le_pow h1
  have hl : (l₁ : ℝ) ≤ Real.logb 2 ((k : ℝ) + 2) := by
    have := Real.natLog_le_logb (k + 2) 2; push_cast at this; exact this
  have : (Nat.clog 2 (d * k) : ℝ) ≤ d + (l₁ + 1) := by exact_mod_cast h2
  linarith

private theorem TRate_rho (d b j : ℕ) (hd : 2 ≤ d) (hb : 2 ≤ b) (hj : 1 ≤ j) :
    1 ≤ tpRho d b j ∧ j ≤ 2 * b * tpRho d b j ∧
      tpRho d b j ≤ j / b + Nat.clog 2 (d * j) ∧
      (48 * j + tpRho d b j - 1) / tpRho d b j ≤ 97 * b := by
  have hc : 0 < Nat.clog 2 (d * j) := Nat.clog_pos (by norm_num) (by nlinarith)
  have h1 : 1 ≤ tpRho d b j := le_trans hc (le_max_right _ _)
  have h2 : j / b ≤ tpRho d b j := le_max_left _ _
  have h3 := Nat.lt_mul_div_succ j (show 0 < b by omega)
  have h4 : j ≤ 2 * b * tpRho d b j := by
    have : b * (j / b + 1) ≤ b * (tpRho d b j + 1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  refine ⟨h1, h4, max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _), ?_⟩
  apply Nat.div_le_of_le_mul
  have : tpRho d b j ≤ b * tpRho d b j := Nat.le_mul_of_pos_left _ (by omega)
  have : 48 * j + tpRho d b j - 1 ≤ 48 * j + tpRho d b j := Nat.sub_le _ _
  nlinarith

set_option maxHeartbeats 1600000 in
theorem TRate_le (d : ℕ) (hd : 2 ≤ d) (c : ℝ) (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧
    ∀ k j : ℕ, 1 ≤ j → j ≤ k → 2 * tpRho d (bParL d k) j ≤ j →
      (d : ℝ) * tpRho d (bParL d k) j * Real.logb 2 ((j : ℝ) / tpRho d (bParL d k) j) ≤
          C * pkRate d k + C ∧
        ∀ M : ℝ, 9 ≤ M →
          M ≤ max 9 (((d + 1) * (2 * tpRho d (bParL d k) j *
            psDN d j (tpRho d (bParL d k) j)) : ℕ) : ℝ) →
          c * Real.sqrt 2 * 3 * M / Real.sqrt (1 / 2 * Real.logb 2 M) ≤ C * pkRate d k + C := by
  obtain ⟨C0, hC0, hpk⟩ := pk_rate d hd
  obtain ⟨K, hK, hKR⟩ := TRate_Rpow (d + 2)
  have hc' : 0 < c * Real.sqrt 2 * 3 := by positivity
  set c' := c * Real.sqrt 2 * 3 with hc'def
  set Kd : ℝ := (d + 1) * 2 ^ 15 * 97 ^ d with hKd
  have hKd0 : 0 < Kd := by positivity
  set C1 : ℝ := d * (2 * C0 + 12 * (d + 2) * K * C0) + 1 with hC1
  set C2 : ℝ := 18 * c' + 2 * c' * Kd * C0 + 2 * c' * Kd * ((d + 2) * 3 ^ d) * (3 * K * C0) +
    3 * c' * C0 + 1 with hC2
  have hC1p : 0 < C1 := by positivity
  have hC2p : 0 < C2 := by positivity
  refine ⟨C1 + C2, by positivity, fun k j hj hjk hρj => ?_⟩
  have hk1 : 1 ≤ k := le_trans hj hjk
  rw [bParL_eq] at hρj ⊢
  have hb2n : 2 ≤ bPar d k := bPar_two_le d k
  obtain ⟨hρ1, hjρ, hρle, hpsd⟩ := TRate_rho d (bPar d k) j hd hb2n hj
  have hbR : (bPar d k : ℝ) ≤ Real.logb 2 ((k : ℝ) + 2) + 2 := TRate_bPar d k hd
  have hA : (Nat.clog 2 (d * k) : ℝ) ≤ d + 1 + Real.logb 2 ((k : ℝ) + 2) := TRate_clog d k
  obtain ⟨hpk1, hpk2⟩ := hpk k hk1
  have hR1 : 1 ≤ Real.logb 2 ((k : ℝ) + 2) := TRate_R1 k
  have hRD := hKR k
  have hRk : Real.logb 2 ((k : ℝ) + 2) ≤ (k : ℝ) + 2 := by
    have := TRate_natlog (k + 2) (by omega); push_cast at this; exact this
  set b := bPar d k with hbdef
  set ρ := tpRho d b j with hρdef
  set R := Real.logb 2 ((k : ℝ) + 2) with hRdef
  set A : ℝ := (Nat.clog 2 (d * k) : ℝ) with hAdef
  set P := pkRate d k with hPdef
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb2n
  have hρ1r : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
  have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  have hρA : (ρ : ℝ) ≤ k / b + A := by
    have h1 : (ρ : ℝ) ≤ ((j / b : ℕ) : ℝ) + (Nat.clog 2 (d * j) : ℕ) := by exact_mod_cast hρle
    have h2 : ((j / b : ℕ) : ℝ) ≤ (j : ℝ) / b := Nat.cast_div_le
    have h3 : (j : ℝ) / b ≤ k / b :=
      div_le_div_of_nonneg_right (by exact_mod_cast hjk) (by linarith)
    have h4 : (Nat.clog 2 (d * j) : ℝ) ≤ A := by
      rw [hAdef]; exact_mod_cast Nat.clog_mono_right 2 (Nat.mul_le_mul_left d hjk)
    linarith
  have hsR1 : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR1
  have hsRle : Real.sqrt R ≤ R := by
    calc Real.sqrt R ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = R := Real.sqrt_sq (by linarith)
  have hbd1 : (1 : ℝ) ≤ (b : ℝ) ^ (d - 1) := one_le_pow₀ (by linarith)
  have hkP : (k : ℝ) / Real.sqrt R ≤ C0 * P := by
    refine le_trans ?_ hpk2
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by linarith) hbd1) (by positivity)
  have hP0 : 0 ≤ P := by
    have h0 : 0 ≤ C0 * P := le_trans (by positivity) hkP
    by_contra h; have := mul_neg_of_pos_of_neg hC0 (not_le.mp h); linarith
  have hpoly : R ^ (d + 1) ≤ 3 * K * (C0 * P) := by
    have h1 : R ^ (d + 1) ≤ 3 * K * k / R := by
      rw [le_div_iff₀ (by linarith)]
      calc R ^ (d + 1) * R = R ^ (d + 2) := by ring
        _ ≤ K * ((k : ℝ) + 2) := hRD
        _ ≤ 3 * K * k := by nlinarith
    have h2 : 3 * K * k / R ≤ 3 * K * k / Real.sqrt R :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsRle
    have h3 : 3 * K * k / Real.sqrt R = 3 * K * ((k : ℝ) / Real.sqrt R) := by ring
    have h4 : 3 * K * ((k : ℝ) / Real.sqrt R) ≤ 3 * K * (C0 * P) := by gcongr
    linarith
  have hR2 : R ^ 2 ≤ R ^ (d + 1) := pow_le_pow_right₀ hR1 (by omega)
  constructor
  · -- the first bound
    have hjρr : (j : ℝ) / ρ ≤ 2 * b := by
      rw [div_le_iff₀ (by linarith)]; exact_mod_cast hjρ
    have hjρ1 : 1 ≤ (j : ℝ) / ρ := by
      rw [le_div_iff₀ (by linarith), one_mul]; exact_mod_cast (show ρ ≤ j by omega)
    have hlb1 : 1 ≤ Real.logb 2 b := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hb2
      rwa [Real.logb_self_eq_one (by norm_num)] at this
    have hlbR : Real.logb 2 b ≤ 3 * R := le_trans (TRate_natlog b (by omega)) (by linarith)
    have hL : Real.logb 2 ((j : ℝ) / ρ) ≤ 1 + Real.logb 2 b := by
      calc Real.logb 2 ((j : ℝ) / ρ) ≤ Real.logb 2 (2 * b) :=
            Real.logb_le_logb_of_le (by norm_num) (by linarith) hjρr
        _ = 1 + Real.logb 2 b := by
            rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
    have hL0 : 0 ≤ Real.logb 2 ((j : ℝ) / ρ) := Real.logb_nonneg (by norm_num) hjρ1
    set lb := Real.logb 2 b
    set L := Real.logb 2 ((j : ℝ) / ρ)
    have hkb0 : 0 ≤ (k : ℝ) / b := by positivity
    have hX1 : (k : ℝ) / b * (1 + lb) ≤ 2 * (C0 * P) := by
      have : (k : ℝ) / b * (1 + lb) ≤ (k : ℝ) / b * (2 * lb) :=
        mul_le_mul_of_nonneg_left (by linarith) hkb0
      linarith
    have hX2 : A * (1 + lb) ≤ 4 * (d + 2) * R ^ 2 := by
      have h1 : A ≤ (d + 2) * R := by
        have := mul_le_mul_of_nonneg_left hR1 (show (0 : ℝ) ≤ d + 1 by linarith)
        linarith
      have h2 : 1 + lb ≤ 4 * R := by linarith
      calc A * (1 + lb) ≤ ((d + 2) * R) * (4 * R) :=
            mul_le_mul h1 h2 (by linarith) (by positivity)
        _ = 4 * (d + 2) * R ^ 2 := by ring
    have hX : (d : ℝ) * ρ * L ≤ d * ((k / b + A) * (1 + lb)) := by
      rw [mul_assoc]
      gcongr
    have hd0 : (0 : ℝ) ≤ d := by linarith
    calc (d : ℝ) * ρ * L ≤ d * ((k / b + A) * (1 + lb)) := hX
      _ = d * ((k : ℝ) / b * (1 + lb) + A * (1 + lb)) := by ring
      _ ≤ d * (2 * (C0 * P) + 4 * (d + 2) * (3 * K * (C0 * P))) := by
          apply mul_le_mul_of_nonneg_left _ hd0
          have : 4 * (d + 2) * R ^ 2 ≤ 4 * (d + 2) * (3 * K * (C0 * P)) :=
            mul_le_mul_of_nonneg_left (le_trans hR2 hpoly) (by positivity)
          linarith
      _ = d * (2 * C0 + 12 * (d + 2) * K * C0) * P := by ring
      _ ≤ C1 * P := mul_le_mul_of_nonneg_right (by rw [hC1]; linarith) hP0
      _ ≤ (C1 + C2) * P + (C1 + C2) := by
          have := mul_le_mul_of_nonneg_right (show C1 ≤ C1 + C2 by linarith) hP0
          linarith
  · -- the second bound
    intro M hM9 hMle
    have hM0 : 0 < M := by linarith
    have hlM3 : 3 ≤ Real.logb 2 M := by
      have := Real.logb_le_logb_of_le (b := 2) (x := 8) (by norm_num) (by norm_num)
        (show (8 : ℝ) ≤ M by linarith)
      rwa [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one] at this
    set lM := Real.logb 2 M with hlMdef
    have hs1 : 1 ≤ Real.sqrt (1 / 2 * lM) := Real.one_le_sqrt.mpr (by linarith)
    have hspos : 0 < Real.sqrt (1 / 2 * lM) := by linarith
    by_cases hcase : lM ≤ R / 2
    · have hM2 : M ^ 2 ≤ (k : ℝ) + 2 := by
        have : Real.logb 2 (M ^ 2) ≤ Real.logb 2 ((k : ℝ) + 2) := by
          rw [Real.logb_pow]; push_cast; linarith
        exact (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mp this
      have hMk : M * Real.sqrt R ≤ 3 * k := by
        have h0 : 0 ≤ M * Real.sqrt R := by positivity
        have : (M * Real.sqrt R) ^ 2 ≤ (3 * (k : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
          have : M ^ 2 * R ≤ ((k : ℝ) + 2) * ((k : ℝ) + 2) :=
            mul_le_mul hM2 hRk (by linarith) (by positivity)
          nlinarith
        exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp this
      have hM' : M ≤ 3 * ((k : ℝ) / Real.sqrt R) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]; exact hMk
      calc c' * M / Real.sqrt (1 / 2 * lM) ≤ c' * M := div_le_self (by positivity) hs1
        _ ≤ c' * (3 * (C0 * P)) := by gcongr; linarith
        _ = (3 * c' * C0) * P := by ring
        _ ≤ C2 * P := by
            apply mul_le_mul_of_nonneg_right _ hP0
            rw [hC2]
            linarith [show (0 : ℝ) ≤ 18 * c' + 2 * c' * Kd * C0 +
              2 * c' * Kd * ((d + 2) * 3 ^ d) * (3 * K * C0) by positivity]
        _ ≤ (C1 + C2) * P + (C1 + C2) := by
            have := mul_le_mul_of_nonneg_right (show C2 ≤ C1 + C2 by linarith) hP0
            linarith
    · replace hcase := not_le.mp hcase
      have hsq : Real.sqrt R ≤ 2 * Real.sqrt (1 / 2 * lM) := by
        calc Real.sqrt R ≤ Real.sqrt ((2 * Real.sqrt (1 / 2 * lM)) ^ 2) := by
              apply Real.sqrt_le_sqrt
              rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
          _ = 2 * Real.sqrt (1 / 2 * lM) := Real.sqrt_sq (by positivity)
      have hg2 : c' * M / Real.sqrt (1 / 2 * lM) ≤ 2 * c' * (M / Real.sqrt R) := by
        rw [div_le_iff₀ hspos]
        have : 2 * c' * (M / Real.sqrt R) * Real.sqrt (1 / 2 * lM) =
            c' * M * (2 * Real.sqrt (1 / 2 * lM) / Real.sqrt R) := by ring
        rw [this]
        have : 1 ≤ 2 * Real.sqrt (1 / 2 * lM) / Real.sqrt R := by
          rw [le_div_iff₀ (by positivity), one_mul]; exact hsq
        nlinarith [show 0 < c' * M by positivity]
      -- the bound on `M`
      have hMs : (((d + 1) * (2 * ρ * psDN d j ρ) : ℕ) : ℝ) ≤ Kd * (ρ * (b : ℝ) ^ d) := by
        have h1 : (d + 1) * (2 * ρ * psDN d j ρ) ≤ (d + 1) * (2 * ρ * (2 ^ 14 * (97 * b) ^ d)) := by
          unfold psDN
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpsd d)))
        have h2 : (((d + 1) * (2 * ρ * psDN d j ρ) : ℕ) : ℝ) ≤
            (((d + 1) * (2 * ρ * (2 ^ 14 * (97 * b) ^ d)) : ℕ) : ℝ) := by exact_mod_cast h1
        refine le_trans h2 (le_of_eq ?_)
        push_cast; rw [hKd, mul_pow]; ring
      have hρb : (ρ : ℝ) * (b : ℝ) ^ d ≤ k * (b : ℝ) ^ (d - 1) + A * (b : ℝ) ^ d := by
        have hbd : (b : ℝ) ^ d = b * (b : ℝ) ^ (d - 1) := by
          rw [← pow_succ']; congr 1; omega
        calc (ρ : ℝ) * (b : ℝ) ^ d ≤ (k / b + A) * (b : ℝ) ^ d := by gcongr
          _ = (k / b) * b * (b : ℝ) ^ (d - 1) + A * (b : ℝ) ^ d := by rw [hbd]; ring
          _ = k * (b : ℝ) ^ (d - 1) + A * (b : ℝ) ^ d := by
              rw [div_mul_cancel₀ _ (by positivity)]
      have hMM : M ≤ 9 + Kd * (k * (b : ℝ) ^ (d - 1)) + Kd * (A * (b : ℝ) ^ d) := by
        have h1 := le_trans hMle (max_le_add_of_nonneg (by norm_num) (Nat.cast_nonneg _))
        nlinarith
      have hMR : M / Real.sqrt R ≤ (9 + Kd * (A * (b : ℝ) ^ d)) +
          Kd * (k * (b : ℝ) ^ (d - 1) / Real.sqrt R) := by
        have h1 : M / Real.sqrt R ≤ (9 + Kd * (k * (b : ℝ) ^ (d - 1)) + Kd * (A * (b : ℝ) ^ d)) /
            Real.sqrt R := div_le_div_of_nonneg_right hMM (by positivity)
        have h2 : (9 + Kd * (k * (b : ℝ) ^ (d - 1)) + Kd * (A * (b : ℝ) ^ d)) / Real.sqrt R =
            (9 + Kd * (A * (b : ℝ) ^ d)) / Real.sqrt R +
              Kd * (k * (b : ℝ) ^ (d - 1) / Real.sqrt R) := by ring
        have h3 : (9 + Kd * (A * (b : ℝ) ^ d)) / Real.sqrt R ≤ 9 + Kd * (A * (b : ℝ) ^ d) :=
          div_le_self (by positivity) hsR1
        linarith
      have hAb : A * (b : ℝ) ^ d ≤ ((d + 2) * 3 ^ d) * (3 * K * (C0 * P)) := by
        have h1 : A ≤ (d + 2) * R := by
          have := mul_le_mul_of_nonneg_left hR1 (show (0 : ℝ) ≤ d + 1 by linarith)
          linarith
        have h2 : (b : ℝ) ^ d ≤ (3 * R) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
        calc A * (b : ℝ) ^ d ≤ ((d + 2) * R) * (3 * R) ^ d :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = ((d + 2) * 3 ^ d) * R ^ (d + 1) := by rw [mul_pow]; ring
          _ ≤ ((d + 2) * 3 ^ d) * (3 * K * (C0 * P)) := by gcongr
      have hkb : (k : ℝ) * (b : ℝ) ^ (d - 1) / Real.sqrt R ≤ C0 * P := hpk2
      calc c' * M / Real.sqrt (1 / 2 * lM) ≤ 2 * c' * (M / Real.sqrt R) := hg2
        _ ≤ 2 * c' * ((9 + Kd * (((d + 2) * 3 ^ d) * (3 * K * (C0 * P)))) + Kd * (C0 * P)) := by
            gcongr
            calc M / Real.sqrt R ≤ (9 + Kd * (A * (b : ℝ) ^ d)) +
                Kd * (k * (b : ℝ) ^ (d - 1) / Real.sqrt R) := hMR
              _ ≤ _ := by gcongr
        _ = 18 * c' + (2 * c' * Kd * C0 + 2 * c' * Kd * ((d + 2) * 3 ^ d) * (3 * K * C0)) * P := by
            ring
        _ ≤ C2 + C2 * P := by
            have h0 : 0 ≤ 2 * c' * Kd * C0 := by positivity
            have h0' : 0 ≤ 2 * c' * Kd * ((d + 2) * 3 ^ d) * (3 * K * C0) := by positivity
            have h0a : 0 ≤ 3 * c' * C0 := by positivity
            have h0b : 0 ≤ 18 * c' := by positivity
            have h1 : 2 * c' * Kd * C0 + 2 * c' * Kd * ((d + 2) * 3 ^ d) * (3 * K * C0) ≤ C2 := by
              rw [hC2]; linarith
            have h2 : 18 * c' ≤ C2 := by
              rw [hC2]; linarith
            have := mul_le_mul_of_nonneg_right h1 hP0
            linarith
        _ ≤ (C1 + C2) * P + (C1 + C2) := by
            have := mul_le_mul_of_nonneg_right (show C2 ≤ C1 + C2 by linarith) hP0
            linarith

end RingCSP.Sparse2
