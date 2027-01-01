module

public import RingCSP.Costs.LinBitDefs

@[expose] public section

namespace RingCSP.Costs.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecCosts RingCSP.Group2.Mps

private lemma LArith_nat (K n s W m f : ℕ) (_hK : 1 ≤ K) (hn : 1 ≤ n) (hs : 1 ≤ s) (hW : 1 ≤ W)
    (hf : f ≤ 3 * K * n) (hm : m ≤ K * n) :
    f + m * (W + s * Nat.clog 2 (W + 1)) + 2 + 1 ≤ (n * W + 2) ^ ((5 * K + 2) * s) := by
  have hcl : Nat.clog 2 (W + 1) ≤ W := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self)
  set P := n * W + 2 with hP
  have hnW : n ≤ n * W := Nat.le_mul_of_pos_right n hW
  have hWn : W ≤ n * W := Nat.le_mul_of_pos_left W hn
  have h1 : f + m * (W + s * Nat.clog 2 (W + 1)) + 2 + 1 ≤ (5 * K + 1) * s * P := by
    have : m * (W + s * Nat.clog 2 (W + 1)) ≤ K * n * (W + s * W) :=
      Nat.mul_le_mul hm (by gcongr)
    have e1 : K * n * (W + s * W) ≤ 2 * K * s * (n * W) := by
      have : W + s * W ≤ 2 * s * W := by nlinarith
      calc K * n * (W + s * W) ≤ K * n * (2 * s * W) := Nat.mul_le_mul_left _ this
        _ = 2 * K * s * (n * W) := by ring
    have e2 : 3 * K * n ≤ 3 * K * s * (n * W) := by
      calc 3 * K * n = 3 * K * 1 * n := by ring
        _ ≤ 3 * K * s * (n * W) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hnW
    have e3 : 3 ≤ s * P := by nlinarith
    have : (5 * K + 1) * s * P = 5 * K * s * (n * W) + 10 * K * s + s * P := by rw [hP]; ring
    nlinarith
  have hP3 : 2 ≤ P := by omega
  set e := (5 * K + 1) * s
  have h2 : e < P ^ e := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hP3 e)
  have h3 : e * P ≤ P ^ (e + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ h2.le
  have h4 : P ^ (e + 1) ≤ P ^ ((5 * K + 2) * s) :=
    Nat.pow_le_pow_right (by omega) (by simp only [e]; nlinarith)
  omega

private lemma LArith_exp (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 1 ≤ n) (L B cg : ℝ) (hcg : 0 < cg)
    (hL : (n : ℝ) ≤ L) (hL2 : L ≤ 3 * K * n) (hB : 1 ≤ B) (hB3 : B ≤ 3) :
    cg * L / Real.sqrt (Real.logb 2 (2 + L / B)) ≤
      6 * cg * K * (n / Real.sqrt (Real.logb 2 (2 + n))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.logb 2 (2 + n) := Real.logb_pos (by norm_num) (by linarith)
  have hLB : (n : ℝ) / 3 ≤ L / B := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  have hsq : 2 + (n : ℝ) ≤ (2 + L / B) ^ 2 := by nlinarith
  have hl2 : Real.logb 2 (2 + n) ≤ 2 * Real.logb 2 (2 + L / B) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hsq
    rw [Real.logb_pow] at this; push_cast at this; linarith
  have hs : Real.sqrt (Real.logb 2 (2 + n)) / 2 ≤ Real.sqrt (Real.logb 2 (2 + L / B)) := by
    rw [Real.le_sqrt (by positivity) (by linarith), div_pow, Real.sq_sqrt hl.le]; linarith
  have hspos : 0 < Real.sqrt (Real.logb 2 (2 + n)) := Real.sqrt_pos.mpr hl
  have hL0 : 0 ≤ L := by linarith
  calc cg * L / Real.sqrt (Real.logb 2 (2 + L / B))
      ≤ cg * (3 * K * n) / (Real.sqrt (Real.logb 2 (2 + n)) / 2) := by
        gcongr
    _ = 6 * cg * K * (n / Real.sqrt (Real.logb 2 (2 + n))) := by field_simp; ring

private lemma LArith_base (K n W : ℕ) (hn : 1 ≤ n) (hW : 1 ≤ W) (L : ℝ)
    (hL2 : L ≤ 3 * K * n) : L + W + 2 ≤ ((n * W + 2 : ℕ) : ℝ) ^ (3 * K + 1) := by
  have hnat : 3 * K * n + W + 2 ≤ (n * W + 2) ^ (3 * K + 1) := by
    have hnW : n ≤ n * W := Nat.le_mul_of_pos_right n hW
    have hWn : W ≤ n * W := Nat.le_mul_of_pos_left W hn
    have h1 : 3 * K * n + W + 2 ≤ (3 * K + 1) * (n * W + 2) := by nlinarith
    have h2 : 3 * K + 1 ≤ (n * W + 2) ^ (3 * K) :=
      le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) _)
    calc 3 * K * n + W + 2 ≤ (3 * K + 1) * (n * W + 2) := h1
      _ ≤ (n * W + 2) ^ (3 * K) * (n * W + 2) := Nat.mul_le_mul_right _ h2
      _ = _ := by rw [pow_succ]
  have : ((3 * K * n + W + 2 : ℕ) : ℝ) ≤ ((n * W + 2 : ℕ) : ℝ) ^ (3 * K + 1) := by
    exact_mod_cast hnat
  push_cast at this ⊢
  linarith

theorem lin_arith (c₀ : ℕ) (hc₀ : 1 ≤ c₀) (cg : ℝ) (hcg : 0 < cg) :
    ∃ c : ℝ, 2 ≤ c ∧ ∀ (n s W m : ℕ) (L B T : ℝ), 1 ≤ n → 1 ≤ s → 1 ≤ W →
      (n : ℝ) ≤ L → L ≤ 3 * (c₀ + 1) * n → 1 ≤ B → B ≤ 3 → m ≤ (c₀ + 1) * n →
      T ≤ (2 : ℝ) ^ (cg * L / Real.sqrt (Real.logb 2 (2 + L / B))) * (L + W + 2) ^ (cg * s) →
      ((⌊L⌋₊ + m * (W + s * Nat.clog 2 (W + 1)) + 2 + 1 : ℕ) : ℝ) + 4 * T ≤
        (2 : ℝ) ^ (c * n / Real.sqrt (Real.logb 2 (2 + n))) * ((n * W + 2 : ℕ) : ℝ) ^ (c * s) := by
  set K : ℕ := c₀ + 1 with hKdef
  refine ⟨6 * cg * K + (5 * K + 4) + (3 * K + 1) * cg, ?_, ?_⟩
  · have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    nlinarith
  intro n s W m L B T hn hs hW hL hL2 hB hB3 hm hT
  have hKr : ((c₀ : ℝ) + 1) = (K : ℝ) := by simp [hKdef]
  rw [hKr] at hL2
  set c := 6 * cg * K + (5 * K + 4) + (3 * K + 1) * cg with hc
  set P : ℕ := n * W + 2 with hP
  set E := (n : ℝ) / Real.sqrt (Real.logb 2 (2 + n)) with hE
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
  have hP0 : (0 : ℝ) < (P : ℝ) := by linarith
  have hE0 : 0 ≤ E := by positivity
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  -- nat part
  have hf : ⌊L⌋₊ ≤ 3 * K * n := Nat.floor_le_of_le (by push_cast; linarith)
  have hN := LArith_nat K n s W m ⌊L⌋₊ (by omega) hn hs hW hf hm
  have hN' : ((⌊L⌋₊ + m * (W + s * Nat.clog 2 (W + 1)) + 2 + 1 : ℕ) : ℝ) ≤
      (P : ℝ) ^ (((5 * K + 2) * s : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hN
  -- T part
  have hX : (2 : ℝ) ^ (cg * L / Real.sqrt (Real.logb 2 (2 + L / B))) ≤ 2 ^ (c * E) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    refine le_trans (LArith_exp K hK0 n hn L B cg hcg hL hL2 hB hB3) ?_
    rw [hc]; gcongr; nlinarith
  have hL0 : 0 ≤ L + W + 2 := by
    have : (0 : ℝ) ≤ n := by positivity
    have : (0 : ℝ) ≤ W := by positivity
    linarith
  have hR : (L + W + 2) ^ (cg * s) ≤ (P : ℝ) ^ (((3 * K + 1 : ℕ) : ℝ) * (cg * s)) := by
    rw [Real.rpow_mul hP0.le, Real.rpow_natCast]
    exact Real.rpow_le_rpow hL0 (LArith_base K n W hn hW L hL2) (by positivity)
  set a : ℝ := (((5 * K + 2) * s : ℕ) : ℝ)
  set b : ℝ := ((3 * K + 1 : ℕ) : ℝ) * (cg * s)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hPa : 1 ≤ (P : ℝ) ^ a := Real.one_le_rpow hP1 ha
  have hPb : 1 ≤ (P : ℝ) ^ b := Real.one_le_rpow hP1 hb
  have hXc : 1 ≤ (2 : ℝ) ^ (c * E) := Real.one_le_rpow (by norm_num) (by positivity)
  have hT' : T ≤ 2 ^ (c * E) * (P : ℝ) ^ b :=
    hT.trans (mul_le_mul hX hR (by positivity) (by positivity))
  have h5 : (5 : ℝ) ≤ (P : ℝ) ^ (2 * (s : ℝ)) := by
    have hP3 : (3 : ℝ) ≤ P := by
      have := Nat.mul_pos (by omega : 0 < n) (by omega : 0 < W)
      exact_mod_cast (by omega : 3 ≤ P)
    calc (5 : ℝ) ≤ (P : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have hexp : 2 * (s : ℝ) + a + b ≤ c * s := by
    simp only [a, b, hc]; push_cast; nlinarith [mul_pos hcg (by linarith : (0:ℝ) < s)]
  calc ((⌊L⌋₊ + m * (W + s * Nat.clog 2 (W + 1)) + 2 + 1 : ℕ) : ℝ) + 4 * T
      ≤ (P : ℝ) ^ a + 4 * (2 ^ (c * E) * (P : ℝ) ^ b) := by linarith
    _ ≤ 2 ^ (c * E) * (5 * ((P : ℝ) ^ a * (P : ℝ) ^ b)) := by
        have e1 : (P : ℝ) ^ a ≤ 2 ^ (c * E) * ((P : ℝ) ^ a * (P : ℝ) ^ b) := by
          nlinarith [mul_le_mul hXc hPb zero_le_one (by linarith)]
        have e2 : 2 ^ (c * E) * (P : ℝ) ^ b ≤ 2 ^ (c * E) * ((P : ℝ) ^ a * (P : ℝ) ^ b) := by
          have : (P : ℝ) ^ b ≤ (P : ℝ) ^ a * (P : ℝ) ^ b := by nlinarith
          exact mul_le_mul_of_nonneg_left this (by linarith)
        nlinarith
    _ ≤ 2 ^ (c * E) * ((P : ℝ) ^ (2 * (s : ℝ)) * ((P : ℝ) ^ a * (P : ℝ) ^ b)) := by
        gcongr
    _ = 2 ^ (c * E) * (P : ℝ) ^ (2 * (s : ℝ) + a + b) := by
        rw [Real.rpow_add hP0, Real.rpow_add hP0]; ring
    _ ≤ 2 ^ (c * E) * (P : ℝ) ^ (c * s) := by
        gcongr
    _ = _ := by rw [hE, mul_div_assoc]

end RingCSP.Costs.Lin
