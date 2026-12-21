module

public import RingCSP.Sparse3.HDefs
public import RingCSP.Sparse.HGParams

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

/-- `D ≥ 1`. -/
theorem HParams_D_pos (k s : ℕ) (hk : 2 ≤ k) (hs : 1 ≤ s) : 1 ≤ hsD k s := by
  unfold hsD hsLs
  have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h1 : 1 ≤ 40 * k ^ 2 := by omega
  have h2 : 1 ≤ 40 * k ^ 2 * s := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

/-- The bounds `n + 3 ≤ log₂(4es) ≤ n + 5` for `n = ⌊log₂ s⌋`. -/
private theorem HParams_L (s : ℕ) (hs : 1 ≤ s) :
    ((Nat.log 2 s : ℝ) + 3 ≤ Real.logb 2 (4 * Real.exp 1 / (1 / (s : ℝ)))) ∧
    Real.logb 2 (4 * Real.exp 1 / (1 / (s : ℝ))) ≤ (Nat.log 2 s : ℝ) + 5 := by
  set n := Nat.log 2 s
  have hs0 : s ≠ 0 := by omega
  have hlo : 2 ^ n ≤ s := Nat.pow_log_le_self 2 hs0
  have hhi : s < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
  have hloR : (2 : ℝ) ^ n ≤ s := by exact_mod_cast hlo
  have hhiR : (s : ℝ) < 2 ^ (n + 1) := by exact_mod_cast hhi
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have hx : 4 * Real.exp 1 / (1 / (s : ℝ)) = 4 * Real.exp 1 * s := by
    rw [div_div_eq_mul_div, div_one]
  rw [hx]
  have hpos : (0 : ℝ) < 2 ^ (n + 3) := by positivity
  have hA : (2 : ℝ) ^ (n + 3) ≤ 4 * Real.exp 1 * s := by
    rw [pow_add]
    have : (0 : ℝ) ≤ 2 ^ n := by positivity
    nlinarith
  have hB : 4 * Real.exp 1 * s ≤ (2 : ℝ) ^ (n + 5) := by
    have : (2 : ℝ) ^ (n + 5) = 16 * 2 ^ (n + 1) := by ring
    rw [this]
    have : (0 : ℝ) ≤ s := by positivity
    nlinarith
  constructor
  · have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hA
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
    push_cast at h; linarith
  · have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hB
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
    push_cast at h; linarith

/-- **The parameters of phase 2e** for `ε = 1/s`. -/
theorem HParams_all (k s : ℕ) (hk : 2 ≤ k) (hs : 1 ≤ s) :
    0 < hsPr k s ∧ hsPr k s ≤ 1 / (8 * (k : ℚ) ^ 2) ∧ hsPr k s ≤ 1 / 2 ∧
    0 < hsTheta (1 / (s : ℝ)) ∧ hsTheta (1 / (s : ℝ)) ≤ 1 / 2 ∧
    binEnt (hsTheta (1 / (s : ℝ))) ≤ 1 / (s : ℝ) / 2 ∧
    8 * (k : ℝ) ^ 2 * ((hsPr k s : ℚ) : ℝ) ≤ hsTheta (1 / (s : ℝ)) ∧
    4 * (1 / ((hsPr k s : ℚ) : ℝ)) ^ (k - 1) ≤ hsGamma k (1 / (s : ℝ)) ∧
    1 ≤ hsDl k s ∧
    8 * (k : ℝ) * (1 / ((hsPr k s : ℚ) : ℝ)) ^ (k - 1) ≤ 1 / (s : ℝ) * ((hsDl k s : ℝ) + 1) ∧
    hsDl k s ≤ hsDelta k (1 / (s : ℝ)) := by
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hε0 : (0 : ℝ) < 1 / (s : ℝ) := by positivity
  have hε1 : 1 / (s : ℝ) ≤ 1 := by rw [div_le_one hs0]; exact hsR
  obtain ⟨hθ0, hθ2, hbin, -⟩ := HGParams_all k (1 / (s : ℝ)) hk hε0 hε1
  obtain ⟨hL1, hL2⟩ := HParams_L s hs
  set L := Real.logb 2 (4 * Real.exp 1 / (1 / (s : ℝ))) with hLdef
  set n := Nat.log 2 s
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hLpos : 0 < L := by linarith
  -- D in ℝ
  have hDR : ((hsD k s : ℕ) : ℝ) = 40 * (k : ℝ) ^ 2 * s * ((n : ℝ) + 4) := by
    simp [hsD, hsLs, n]
  have hD1 := HParams_D_pos k s hk hs
  have hDpos : (0 : ℝ) < (hsD k s : ℝ) := by exact_mod_cast hD1
  have hpR : ((hsPr k s : ℚ) : ℝ) = 1 / (hsD k s : ℝ) := by simp [hsPr]
  have hinvp : 1 / ((hsPr k s : ℚ) : ℝ) = (hsD k s : ℝ) := by rw [hpR, one_div_one_div]
  have hDle : (hsD k s : ℝ) ≤ 64 * (k : ℝ) ^ 2 / (1 / (s : ℝ)) * L := by
    rw [hDR, div_div_eq_mul_div, div_one]
    have : (0 : ℝ) ≤ (k : ℝ) ^ 2 * s := by positivity
    nlinarith
  have hγ : hsGamma k (1 / (s : ℝ)) = 4 * (64 * (k : ℝ) ^ 2 / (1 / (s : ℝ)) * L) ^ (k - 1) := by
    unfold hsGamma; rfl
  have hγD : 4 * (hsD k s : ℝ) ^ (k - 1) ≤ hsGamma k (1 / (s : ℝ)) := by
    rw [hγ]; gcongr
  have hDlR : ((hsDl k s : ℕ) : ℝ) = 8 * k * s * (hsD k s : ℝ) ^ (k - 1) := by
    simp [hsDl]
  have hDQ : (8 * (k : ℚ) ^ 2) ≤ (hsD k s : ℚ) := by
    have : (8 * (k : ℝ) ^ 2) ≤ (hsD k s : ℝ) := by
      rw [hDR]
      have : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
      have h1 : (8 : ℝ) ≤ 40 * s * ((n : ℝ) + 4) := by nlinarith
      nlinarith
    exact_mod_cast this
  have hDQpos : (0 : ℚ) < (hsD k s : ℚ) := by exact_mod_cast hD1
  refine ⟨?_, ?_, ?_, hθ0, hθ2, hbin, ?_, ?_, ?_, ?_, ?_⟩
  · unfold hsPr; positivity
  · unfold hsPr
    exact one_div_le_one_div_of_le (by positivity) hDQ
  · unfold hsPr
    have hk2 : (4 : ℚ) ≤ (k : ℚ) ^ 2 := by
      have : (2 : ℚ) ≤ k := by exact_mod_cast hk
      nlinarith
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · rw [hpR, hDR]
    unfold hsTheta
    rw [← hLdef]
    rw [show 1 / (s : ℝ) / (4 * L) = 1 / (4 * s * L) by field_simp]
    rw [show 8 * (k : ℝ) ^ 2 * (1 / (40 * (k : ℝ) ^ 2 * s * ((n : ℝ) + 4)))
      = 1 / (5 * s * ((n : ℝ) + 4)) by field_simp; ring]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  · rw [hinvp]; exact hγD
  · unfold hsDl
    have : 1 ≤ hsD k s ^ (k - 1) := Nat.one_le_pow _ _ hD1
    have h8 : 1 ≤ 8 * k * s := by
      have : 1 ≤ 8 * k := by omega
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  · rw [hinvp, hDlR, mul_add, mul_one]
    have : 1 / (s : ℝ) * (8 * k * s * (hsD k s : ℝ) ^ (k - 1))
        = 8 * k * (hsD k s : ℝ) ^ (k - 1) := by field_simp
    rw [this]; linarith
  · unfold hsDelta
    apply (Nat.cast_le (α := ℝ)).mp
    refine le_trans ?_ (Nat.le_ceil _)
    rw [hDlR, div_div_eq_mul_div, div_one]
    have := mul_le_mul_of_nonneg_left hγD (by positivity : (0 : ℝ) ≤ 2 * k * s)
    nlinarith

end RingCSP.Sparse3
