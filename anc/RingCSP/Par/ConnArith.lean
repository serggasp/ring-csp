module

public import RingCSP.Par.RateS

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

/-- Absorb a factor `N ≤ K 2^{K s}` (with `s ≤ r`) into the constant `K c + K + c + 1`. -/
private lemma absorb_aux (c K : ℝ) (hc : 0 < c) (hK : 0 < K) (s r : ℝ) (hs : 0 ≤ s)
    (hsr : s ≤ r) (N : ℝ) (hN : N ≤ K * (2 : ℝ) ^ (K * s)) (W : ℕ) :
    N * tBound c r W ≤ tBound (K * c + K + c + 1) r W := by
  have hr : 0 ≤ r := hs.trans hsr
  have hcC : c ≤ K * c + K + c + 1 := by nlinarith
  have hexp : K * s + c * r ≤ (K * c + K + c + 1) * r := by
    have h1 := mul_le_mul_of_nonneg_left hsr hK.le
    have h2 : 0 ≤ K * c * r := by positivity
    nlinarith
  have hW : (1 : ℝ) ≤ (W : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) W
    linarith
  have hWc : ((W : ℝ) + 1) ^ c ≤ ((W : ℝ) + 1) ^ (K * c + K + c + 1) :=
    Real.rpow_le_rpow_of_exponent_le hW hcC
  have hpow : (2 : ℝ) ^ (K * s) * (2 : ℝ) ^ (c * r)
      ≤ (2 : ℝ) ^ ((K * c + K + c + 1) * r) := by
    rw [← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hB : 0 ≤ ((W : ℝ) + 1) ^ c := by positivity
  have hA : 0 ≤ c * (2 : ℝ) ^ (c * r) * ((W : ℝ) + 1) ^ c :=
    mul_nonneg (mul_nonneg hc.le (by positivity)) hB
  unfold tBound
  calc N * (c * (2 : ℝ) ^ (c * r) * ((W : ℝ) + 1) ^ c)
      ≤ (K * (2 : ℝ) ^ (K * s)) * (c * (2 : ℝ) ^ (c * r) * ((W : ℝ) + 1) ^ c) :=
        mul_le_mul_of_nonneg_right hN hA
    _ = (K * c) * ((2 : ℝ) ^ (K * s) * (2 : ℝ) ^ (c * r)) * ((W : ℝ) + 1) ^ c := by ring
    _ ≤ (K * c) * (2 : ℝ) ^ ((K * c + K + c + 1) * r) * ((W : ℝ) + 1) ^ (K * c + K + c + 1) := by
        refine mul_le_mul ?_ hWc hB ?_
        · exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hK.le hc.le)
        · exact mul_nonneg (mul_nonneg hK.le hc.le) (by positivity)
    _ ≤ (K * c + K + c + 1) * (2 : ℝ) ^ ((K * c + K + c + 1) * r)
          * ((W : ℝ) + 1) ^ (K * c + K + c + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith [mul_pos hK hc]) (by positivity)

theorem absorb_rateLL (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n W : ℕ, ((n : ℝ) + 1) * tBound c (rateLL n) W ≤ tBound C (rateLL n) W := by
  obtain ⟨K, hK0, hK⟩ := poly_le_rateS 1
  refine ⟨K * c + K + c + 1, by nlinarith [mul_pos hK0 hc], fun n W => ?_⟩
  have h := hK n
  rw [pow_one] at h
  exact absorb_aux c K hc hK0 (rateS n) (rateLL n) (rateS_nonneg n) (rateS_le_rateLL n)
    _ h W

theorem absorb_rateS (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n W : ℕ, ((n : ℝ) + 1) * tBound c (rateS n) W ≤ tBound C (rateS n) W := by
  obtain ⟨K, hK0, hK⟩ := poly_le_rateS 1
  refine ⟨K * c + K + c + 1, by nlinarith [mul_pos hK0 hc], fun n W => ?_⟩
  have h := hK n
  rw [pow_one] at h
  exact absorb_aux c K hc hK0 (rateS n) (rateS n) (rateS_nonneg n) le_rfl
    _ h W

theorem le_tBound (C r : ℝ) (hC : 1 ≤ C) (hr : 0 ≤ r) (W : ℕ) : C ≤ tBound C r W := by
  unfold tBound
  have hC0 : 0 ≤ C := by linarith
  have h1 : 1 ≤ (2 : ℝ) ^ (C * r) := Real.one_le_rpow (by norm_num) (mul_nonneg hC0 hr)
  have hW : (1 : ℝ) ≤ (W : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) W
    linarith
  have h2 : 1 ≤ ((W : ℝ) + 1) ^ C := Real.one_le_rpow hW hC0
  calc C = C * 1 * 1 := by ring
    _ ≤ C * (2 : ℝ) ^ (C * r) * ((W : ℝ) + 1) ^ C := by gcongr

theorem tBound_mono (c c' r : ℝ) (hc : 0 < c) (hcc : c ≤ c') (hr : 0 ≤ r) (W : ℕ) :
    tBound c r W ≤ tBound c' r W := by
  unfold tBound
  have hc' : 0 ≤ c' := by linarith
  have hW : (1 : ℝ) ≤ (W : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) W
    linarith
  have h2 : (2 : ℝ) ^ (c * r) ≤ (2 : ℝ) ^ (c' * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hcc hr)
  have h3 : ((W : ℝ) + 1) ^ c ≤ ((W : ℝ) + 1) ^ c' := Real.rpow_le_rpow_of_exponent_le hW hcc
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (c * r) := by positivity
  have hq : (0 : ℝ) ≤ ((W : ℝ) + 1) ^ c := by positivity
  exact mul_le_mul (mul_le_mul hcc h2 hp hc') h3 hq
    (mul_nonneg hc' (by positivity))

end RingCSP.Par
