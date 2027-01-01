module

public import RingCSP.Costs.LArith

@[expose] public section

namespace RingCSP.Space4

private lemma LinSpArith_nat (K n s W m f : ℕ) (_hK : 1 ≤ K) (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hW : 1 ≤ W) (hf : f ≤ 3 * K * n) (hm : m ≤ K * n) :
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

private lemma LinSpArith_base (K n W : ℕ) (hn : 1 ≤ n) (hW : 1 ≤ W) (L : ℝ)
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

/-- `X + 3 N1 ≤ P^{c₃ s}` with `P = nW + 2`. -/
private lemma LinSpArith_bits (c₀ : ℕ) (cg : ℝ) (hcg : 0 < cg) (n s W m : ℕ) (L X : ℝ)
    (hn : 1 ≤ n) (hs : 1 ≤ s) (hW : 1 ≤ W) (hL : (n : ℝ) ≤ L) (hL2 : L ≤ 3 * (c₀ + 1) * n)
    (hm : m ≤ (c₀ + 1) * n) (hX : X ≤ (L + W + 2) ^ (cg * s)) :
    X + 3 * ((⌊L⌋₊ + m * (W + s * Nat.clog 2 (W + 1)) + 2 + 1 : ℕ) : ℝ) ≤
      ((n * W + 2 : ℕ) : ℝ) ^ (((5 * (c₀ + 1) + 2 : ℕ) + (3 * (c₀ + 1) + 1 : ℕ) * cg + 2) * s) := by
  set K : ℕ := c₀ + 1 with hKdef
  have hKr : ((c₀ : ℝ) + 1) = (K : ℝ) := by simp [hKdef]
  rw [hKr] at hL2
  set P : ℕ := n * W + 2 with hP
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
  have hP0 : (0 : ℝ) < (P : ℝ) := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hf : ⌊L⌋₊ ≤ 3 * K * n := Nat.floor_le_of_le (by push_cast; linarith)
  have hN := LinSpArith_nat K n s W m ⌊L⌋₊ (by omega) hn hs hW hf hm
  have hN' : ((⌊L⌋₊ + m * (W + s * Nat.clog 2 (W + 1)) + 2 + 1 : ℕ) : ℝ) ≤
      (P : ℝ) ^ (((5 * K + 2) * s : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hN
  have hL0 : 0 ≤ L + W + 2 := by
    have : (0 : ℝ) ≤ n := by positivity
    have : (0 : ℝ) ≤ W := by positivity
    linarith
  have hR : (L + W + 2) ^ (cg * s) ≤ (P : ℝ) ^ (((3 * K + 1 : ℕ) : ℝ) * (cg * s)) := by
    rw [Real.rpow_mul hP0.le, Real.rpow_natCast]
    exact Real.rpow_le_rpow hL0 (LinSpArith_base K n W hn hW L hL2) (by positivity)
  set a : ℝ := (((5 * K + 2) * s : ℕ) : ℝ)
  set b : ℝ := ((3 * K + 1 : ℕ) : ℝ) * (cg * s)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hPa : 1 ≤ (P : ℝ) ^ a := Real.one_le_rpow hP1 ha
  have hPb : 1 ≤ (P : ℝ) ^ b := Real.one_le_rpow hP1 hb
  have h4 : (4 : ℝ) ≤ (P : ℝ) ^ (2 * (s : ℝ)) := by
    have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast (by omega : 2 ≤ P)
    calc (4 : ℝ) ≤ (P : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have hexp : 2 * (s : ℝ) + a + b =
      (((5 * K + 2 : ℕ) : ℝ) + ((3 * K + 1 : ℕ) : ℝ) * cg + 2) * s := by
    simp only [a, b]; push_cast; ring
  calc X + 3 * ((⌊L⌋₊ + m * (W + s * Nat.clog 2 (W + 1)) + 2 + 1 : ℕ) : ℝ)
      ≤ (P : ℝ) ^ b + 3 * (P : ℝ) ^ a := by linarith
    _ ≤ 4 * ((P : ℝ) ^ a * (P : ℝ) ^ b) := by nlinarith
    _ ≤ (P : ℝ) ^ (2 * (s : ℝ)) * ((P : ℝ) ^ a * (P : ℝ) ^ b) := by
        gcongr
    _ = (P : ℝ) ^ (2 * (s : ℝ) + a + b) := by
        rw [Real.rpow_add hP0, Real.rpow_add hP0]; ring
    _ = _ := by rw [hexp]

theorem linSp_arith (c₀ : ℕ) (hc₀ : 1 ≤ c₀) (cg : ℝ) (hcg : 0 < cg) :
    ∃ c : ℝ, 2 ≤ c ∧ ∀ (n s W m : ℕ) (L B T X : ℝ), 1 ≤ n → 1 ≤ s → 1 ≤ W →
      (n : ℝ) ≤ L → L ≤ 3 * (c₀ + 1) * n → 1 ≤ B → B ≤ 3 → m ≤ (c₀ + 1) * n →
      T ≤ (2 : ℝ) ^ (cg * L / Real.sqrt (Real.logb 2 (2 + L / B))) * (L + W + 2) ^ (cg * s) →
      X ≤ (L + W + 2) ^ (cg * s) →
      X + 3 * ((⌊L⌋₊ + m * (W + s * Nat.clog 2 (W + 1)) + 2 + 1 : ℕ) : ℝ) + 6 * T ≤
          (2 : ℝ) ^ (c * n / Real.sqrt (Real.logb 2 (2 + n))) * ((n * W + 2 : ℕ) : ℝ) ^ (c * s) ∧
        X + 3 * ((⌊L⌋₊ + m * (W + s * Nat.clog 2 (W + 1)) + 2 + 1 : ℕ) : ℝ) ≤
          ((n : ℝ) + 2) ^ c * ((n * W + 2 : ℕ) : ℝ) ^ (c * s) := by
  obtain ⟨c1, hc1, H1⟩ := RingCSP.Costs.Lin.lin_arith c₀ hc₀ (cg + 1) (by linarith)
  set c3 : ℝ := ((5 * (c₀ + 1) + 2 : ℕ) : ℝ) + ((3 * (c₀ + 1) + 1 : ℕ) : ℝ) * cg + 2 with hc3
  have hc3_0 : 0 ≤ c3 := by positivity
  refine ⟨c1 + c3 + 1, by linarith, ?_⟩
  intro n s W m L B T X hn hs hW hL hL2 hB hB3 hm hT hX
  set N1 := ((⌊L⌋₊ + m * (W + s * Nat.clog 2 (W + 1)) + 2 + 1 : ℕ) : ℝ) with hN1
  set P : ℕ := n * W + 2 with hP
  set E := (n : ℝ) / Real.sqrt (Real.logb 2 (2 + n)) with hE
  have hP2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 2 ≤ P)
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by linarith
  have hP0 : (0 : ℝ) < (P : ℝ) := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hE0 : 0 ≤ E := by positivity
  have hB3' := LinSpArith_bits c₀ cg hcg n s W m L X hn hs hW hL hL2 hm hX
  -- the time part, through `lin_arith` with `cg + 1` and `3 T / 2`
  have hT' : 3 / 2 * T ≤ (2 : ℝ) ^ ((cg + 1) * L / Real.sqrt (Real.logb 2 (2 + L / B))) *
      (L + W + 2) ^ ((cg + 1) * s) := by
    have hL0 : 0 ≤ L := by linarith
    have hY : 4 ≤ L + W + 2 := by
      have : (1 : ℝ) ≤ W := by exact_mod_cast hW
      linarith
    have h2 : (2 : ℝ) ^ (cg * L / Real.sqrt (Real.logb 2 (2 + L / B))) ≤
        (2 : ℝ) ^ ((cg + 1) * L / Real.sqrt (Real.logb 2 (2 + L / B))) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      nlinarith
    have h3 : (4 : ℝ) ≤ (L + W + 2) ^ (s : ℝ) := by
      calc (4 : ℝ) ≤ (L + W + 2) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hY
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hs1
    have h4 : (L + W + 2) ^ ((cg + 1) * s) = (L + W + 2) ^ (cg * s) * (L + W + 2) ^ (s : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; ring_nf
    rw [h4]
    have hA0 : 0 ≤ (2 : ℝ) ^ (cg * L / Real.sqrt (Real.logb 2 (2 + L / B))) := by positivity
    have hC0 : 0 ≤ (L + W + 2) ^ (cg * s) := by positivity
    have hm1 := mul_le_mul h2 (le_refl ((L + W + 2) ^ (cg * s))) hC0 (by positivity)
    have hm2 : 0 ≤ (2 : ℝ) ^ ((cg + 1) * L / Real.sqrt (Real.logb 2 (2 + L / B))) *
        (L + W + 2) ^ (cg * s) := by positivity
    nlinarith
  have H := H1 n s W m L B (3 / 2 * T) hn hs hW hL hL2 hB hB3 hm hT'
  have hA : N1 + 6 * T ≤ 2 ^ (c1 * E) * (P : ℝ) ^ (c1 * s) := by
    rw [hE, ← mul_div_assoc]; linarith
  -- monotonicity in the constant
  have hEc : (2 : ℝ) ^ (c1 * E) ≤ 2 ^ ((c1 + c3 + 1) * E) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hEc1 : (1 : ℝ) ≤ 2 ^ ((c1 + c3 + 1) * E) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hp1 : (P : ℝ) ^ (c1 * s) ≤ (P : ℝ) ^ ((c1 + c3) * s) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by nlinarith)
  have hp3 : (P : ℝ) ^ (c3 * s) ≤ (P : ℝ) ^ ((c1 + c3) * s) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by nlinarith)
  have hp3' : (P : ℝ) ^ ((c1 + c3) * s) ≤ (P : ℝ) ^ ((c1 + c3 + 1) * s) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by nlinarith)
  have hsplit : (P : ℝ) ^ ((c1 + c3 + 1) * s) = (P : ℝ) ^ ((c1 + c3) * s) * (P : ℝ) ^ (s : ℝ) := by
    rw [← Real.rpow_add hP0]; ring_nf
  have hPs : (2 : ℝ) ≤ (P : ℝ) ^ (s : ℝ) := by
    calc (2 : ℝ) ≤ (P : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hP2
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hP1 hs1
  have hQ0 : 0 ≤ (P : ℝ) ^ ((c1 + c3) * s) := by positivity
  have hBits : X + 3 * N1 ≤ (P : ℝ) ^ (c3 * s) := hB3'
  have hN10 : 0 ≤ N1 := by positivity
  constructor
  · have e1 : N1 + 6 * T ≤ 2 ^ ((c1 + c3 + 1) * E) * (P : ℝ) ^ ((c1 + c3) * s) :=
      hA.trans (mul_le_mul hEc hp1 (by positivity) (by positivity))
    have e2 : X + 2 * N1 ≤ 2 ^ ((c1 + c3 + 1) * E) * (P : ℝ) ^ ((c1 + c3) * s) := by
      have : X + 2 * N1 ≤ (P : ℝ) ^ ((c1 + c3) * s) := by linarith
      exact this.trans (le_mul_of_one_le_left hQ0 hEc1)
    have e3 : 2 ^ ((c1 + c3 + 1) * E) * (P : ℝ) ^ ((c1 + c3) * s) * 2 ≤
        2 ^ ((c1 + c3 + 1) * E) * (P : ℝ) ^ ((c1 + c3 + 1) * s) := by
      rw [hsplit, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPs hQ0) (by positivity)
    have e4 : N1 + 6 * T + (X + 2 * N1) ≤
        2 ^ ((c1 + c3 + 1) * E) * (P : ℝ) ^ ((c1 + c3 + 1) * s) := by linarith
    rw [hE, ← mul_div_assoc] at e4
    linarith
  · have hn2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ (c1 + c3 + 1) :=
      Real.one_le_rpow (by linarith) (by linarith)
    have : X + 3 * N1 ≤ (P : ℝ) ^ ((c1 + c3 + 1) * s) := by linarith
    have hpos : 0 ≤ (P : ℝ) ^ ((c1 + c3 + 1) * s) := by positivity
    exact this.trans (le_mul_of_one_le_left hpos hn2)

end RingCSP.Space4
