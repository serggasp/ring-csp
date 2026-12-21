module

public import RingCSP.WR.WRDefs

@[expose] public section

namespace RingCSP.WR

open RingCSPSpecWRate RingCSPSpecProg

private lemma WRL4_L_ge (x : ℝ) (hx : 0 ≤ x) : (2 : ℝ) ≤ Real.logb 2 (x + 4) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_two]
  nlinarith

/-- The exponent of `wrBound c₁ (n + n) (n + 1)` is at most `6 c₁ (n+1) log₂log₂(n+4)/√log₂(n+4)`. -/
private lemma WRL4_exp (c₁ : ℝ) (hc₁ : 0 < c₁) (n : ℕ) :
    c₁ * (((n + n : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        Real.logb 2 (Real.logb 2 (((n + n : ℕ) : ℝ) + 4)) /
        Real.sqrt (Real.logb 2 (((n + n : ℕ) : ℝ) + 4)) ≤
      6 * c₁ * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  set L := Real.logb 2 ((n : ℝ) + 4) with hLdef
  set L2 := Real.logb 2 ((n : ℝ) + n + 4) with hL2def
  have hL : 2 ≤ L := WRL4_L_ge _ hn0
  have hL2L : L ≤ L2 := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hL2 : L2 ≤ 2 * L := by
    have : L2 ≤ 1 + L := by
      calc L2 ≤ Real.logb 2 (2 * ((n : ℝ) + 4)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
        _ = 1 + L := by
            rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
    linarith
  set g := Real.logb 2 L with hgdef
  set g2 := Real.logb 2 L2 with hg2def
  have hg1 : 1 ≤ g := by
    rw [hgdef, Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact hL
  have hg2 : g2 ≤ 2 * g := by
    calc g2 ≤ Real.logb 2 (2 * L) := Real.logb_le_logb_of_le (by norm_num) (by linarith) hL2
      _ = 1 + g := by
          rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
      _ ≤ 2 * g := by linarith
  have hg20 : 0 ≤ g2 := Real.logb_nonneg (by norm_num) (by linarith)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have hsL2 : Real.sqrt L ≤ Real.sqrt L2 := Real.sqrt_le_sqrt hL2L
  have hf : g2 / Real.sqrt L2 ≤ 2 * (g / Real.sqrt L) := by
    calc g2 / Real.sqrt L2 ≤ g2 / Real.sqrt L := div_le_div_of_nonneg_left hg20 hsL hsL2
      _ ≤ 2 * g / Real.sqrt L := by gcongr
      _ = 2 * (g / Real.sqrt L) := by ring
  have hf0 : 0 ≤ g2 / Real.sqrt L2 := by positivity
  calc c₁ * ((n : ℝ) + n + ((n : ℝ) + 1)) * g2 / Real.sqrt L2
      = c₁ * (((n : ℝ) + n + ((n : ℝ) + 1)) * (g2 / Real.sqrt L2)) := by ring
    _ ≤ c₁ * ((3 * ((n : ℝ) + 1)) * (2 * (g / Real.sqrt L))) := by
        gcongr; linarith
    _ = 6 * c₁ * ((n : ℝ) + 1) * g / Real.sqrt L := by ring

theorem lin_arith (c₁ : ℝ) (hc₁ : 0 < c₁) : ∃ c : ℝ, 0 < c ∧ ∀ n s W : ℕ, 1 ≤ s → 1 ≤ W →
    (1 + (wrBound c₁ (n + n) (n + 1) + 2 * n) *
        (((n * W + 1) ^ s * (2 * (n * W + 1) ^ s + 1) : ℕ) : ℝ)) * ((n : ℝ) + 2) ^ 2 ≤
      linBound c n s W := by
  refine ⟨6 * c₁ + 8, by positivity, ?_⟩
  intro n s W hs hW
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hWr : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hs0 : s ≠ 0 := by omega
  set A := ((n : ℝ) * W + 2) ^ s with hAdef
  set P := ((n : ℝ) * W + 1) ^ s with hPdef
  have hnW : (n : ℝ) ≤ n * W := by nlinarith
  have hP1 : 1 ≤ P := one_le_pow₀ (by nlinarith)
  have hPA : P ≤ A := pow_le_pow_left₀ (by positivity) (by linarith) s
  have hAn : (n : ℝ) + 2 ≤ A := le_trans (by linarith) (le_self_pow₀ (by nlinarith) hs0)
  have hA2 : 2 ≤ A := by linarith
  have hcast : (((n * W + 1) ^ s * (2 * (n * W + 1) ^ s + 1) : ℕ) : ℝ) = P * (2 * P + 1) := by
    rw [hPdef]; push_cast; ring
  rw [hcast]
  have hQ : P * (2 * P + 1) ≤ 3 * A ^ 2 := by nlinarith
  set B := wrBound c₁ (n + n) (n + 1) with hBdef
  set E := 6 * c₁ * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) with hEdef
  have hBE : B ≤ (2 : ℝ) ^ E := by
    rw [hBdef]; unfold wrBound
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (WRL4_exp c₁ hc₁ n)
  have hB1 : 1 ≤ B := by
    rw [hBdef]; unfold wrBound
    apply Real.one_le_rpow (by norm_num)
    have hL := WRL4_L_ge (((n + n : ℕ) : ℝ)) (Nat.cast_nonneg _)
    have : 0 ≤ Real.logb 2 (Real.logb 2 (((n + n : ℕ) : ℝ) + 4)) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    positivity
  have hL := WRL4_L_ge (n : ℝ) hn0
  have hg0 : 0 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hT : (2 : ℝ) ^ E ≤ (2 : ℝ) ^ ((6 * c₁ + 8) * ((n : ℝ) + 1) *
      Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [hEdef]; gcongr; linarith
  have hAc : A ^ 8 ≤ ((n : ℝ) * W + 2) ^ ((6 * c₁ + 8) * (s : ℝ)) := by
    rw [show (6 * c₁ + 8) * (s : ℝ) = (s : ℝ) * (6 * c₁ + 8) by ring, Real.rpow_mul (by positivity), Real.rpow_natCast, ← hAdef]
    rw [show A ^ 8 = A ^ ((8 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  unfold linBound
  have hn2 : (0 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by positivity
  have hQ0 : 0 ≤ P * (2 * P + 1) := by positivity
  have hA3 : (8 : ℝ) ≤ A ^ 3 := by nlinarith
  have hAn3 : ((n : ℝ) + 2) ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ (by positivity) hAn 3
  calc (1 + (B + 2 * n) * (P * (2 * P + 1))) * ((n : ℝ) + 2) ^ 2
      ≤ (1 + (B + 2 * n) * (3 * A ^ 2)) * ((n : ℝ) + 2) ^ 2 := by gcongr
    _ ≤ (4 * (B * (2 * n + 1)) * A ^ 2) * ((n : ℝ) + 2) ^ 2 := by
        gcongr
        have h1 : 1 ≤ (B + 2 * n) * A ^ 2 := by nlinarith
        have h2 : B + 2 * n ≤ B * (2 * n + 1) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg A)]
    _ ≤ B * (8 * (((n : ℝ) + 2) ^ 3 * A ^ 2)) := by
        have : (2 * (n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 ≤ 2 * ((n : ℝ) + 2) ^ 3 := by nlinarith
        have hBA : 0 ≤ B * A ^ 2 := by positivity
        nlinarith
    _ ≤ B * (A ^ 3 * (A ^ 3 * A ^ 2)) := by gcongr
    _ = B * A ^ 8 := by ring
    _ ≤ (2 : ℝ) ^ ((6 * c₁ + 8) * ((n : ℝ) + 1) *
        Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) *
        ((n : ℝ) * W + 2) ^ ((6 * c₁ + 8) * (s : ℝ)) := by
        gcongr
        exact hBE.trans hT

end RingCSP.WR
