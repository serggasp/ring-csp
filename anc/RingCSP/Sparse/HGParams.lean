module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem HGParams_all (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < hsTheta ε ∧ hsTheta ε ≤ 1 / 2 ∧ binEnt (hsTheta ε) ≤ ε / 2 ∧
    0 < hsP k ε ∧ ((hsP k ε : ℚ) : ℝ) ≤ hsTheta ε / (8 * (k : ℝ) ^ 2) ∧
    hsP k ε ≤ 1 / (8 * (k : ℚ) ^ 2) ∧ hsP k ε ≤ 1 / 2 ∧
    4 * (1 / ((hsP k ε : ℚ) : ℝ)) ^ (k - 1) ≤ hsGamma k ε ∧
    1 ≤ hsDelta k ε ∧ 2 * (k : ℝ) * hsGamma k ε / ε ≤ hsDelta k ε := by
  have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hx8 : (8 : ℝ) ≤ 4 * Real.exp 1 / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have hLge : (3 : ℝ) ≤ Real.logb 2 (4 * Real.exp 1 / ε) := by
    rw [Real.logb, le_div_iff₀ hlog2pos]
    have h := Real.log_le_log (by norm_num) hx8
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h
    push_cast at h
    linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Real.logb 2 (4 * Real.exp 1 / ε) = L := ⟨_, rfl⟩
  rw [hL] at hLge
  have hLM : Real.log (4 * Real.exp 1 / ε) = L * Real.log 2 := by
    rw [← hL, Real.logb, div_mul_cancel₀ _ hlog2pos.ne']
  have hLpos : 0 < L := by linarith
  have hLne : L ≠ 0 := hLpos.ne'
  have h4L : 4 * L ≠ 0 := (by linarith : (0 : ℝ) < 4 * L).ne'
  have hθ : hsTheta ε = ε / (4 * L) := by
    unfold hsTheta; rw [hL]
  have hθpos : 0 < hsTheta ε := by
    rw [hθ]; exact div_pos hε0 (by linarith)
  have hθ12 : hsTheta ε ≤ 1 / 12 := by
    rw [hθ, div_le_iff₀ (by linarith)]; linarith
  have hθ2 : hsTheta ε ≤ 1 / 2 := by linarith
  have hεθ : ε = 4 * L * hsTheta ε := by
    rw [hθ]; field_simp
  have hθ1 : 0 < 1 - hsTheta ε := by linarith
  have hA : -((1 - hsTheta ε) * Real.log (1 - hsTheta ε)) ≤ hsTheta ε := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hθ1)
    rw [Real.log_inv] at h
    have h2 := mul_le_mul_of_nonneg_left h hθ1.le
    have h3 : (1 - hsTheta ε) * ((1 - hsTheta ε)⁻¹ - 1) = hsTheta ε := by
      rw [mul_sub, mul_inv_cancel₀ hθ1.ne', mul_one]; ring
    nlinarith
  have hlogθ : Real.log (hsTheta ε) = 1 - L * Real.log 2 - Real.log L := by
    have hx : Real.log (4 * Real.exp 1 / ε) = Real.log 4 + 1 - Real.log ε := by
      rw [Real.log_div (by positivity) hε0.ne',
        Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    have hy : Real.log (hsTheta ε) = Real.log ε - (Real.log 4 + Real.log L) := by
      rw [hθ, Real.log_div hε0.ne' h4L, Real.log_mul (by norm_num) hLne]
    linarith
  have hlogL : Real.log L ≤ L * Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < L / 2 by linarith)
    have hd := Real.log_div hLne two_ne_zero
    nlinarith [mul_nonneg (sub_nonneg.mpr hLge) (sub_nonneg.mpr hlog2.le)]
  have hbin : binEnt (hsTheta ε) ≤ ε / 2 := by
    have hb : binEnt (hsTheta ε) = (-(hsTheta ε) * Real.log (hsTheta ε)
        - (1 - hsTheta ε) * Real.log (1 - hsTheta ε)) / Real.log 2 := by
      unfold binEnt Real.logb; ring
    have hε' : ε / 2 * Real.log 2 = 2 * L * hsTheta ε * Real.log 2 := by
      linear_combination (Real.log 2 / 2) * hεθ
    rw [hb, div_le_iff₀ hlog2pos, hlogθ]
    nlinarith [mul_le_mul_of_nonneg_left hlogL hθpos.le]
  -- the exponent t of p
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : (0 : ℝ) < 8 * (k : ℝ) ^ 2 := by positivity
  have hden32 : (32 : ℝ) ≤ 8 * (k : ℝ) ^ 2 := by nlinarith
  have hx_pos : 0 < hsTheta ε / (8 * (k : ℝ) ^ 2) := div_pos hθpos hden
  have hx_lt : hsTheta ε / (8 * (k : ℝ) ^ 2) < 1 := by
    rw [div_lt_iff₀ hden]; linarith
  have hex : ∃ t : ℕ, ((1 : ℝ) / 2) ^ t ≤ hsTheta ε / (8 * (k : ℝ) ^ 2) := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx_pos (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, hn.le⟩
  have hT : hsT k ε = Nat.find hex := by
    unfold hsT; rw [dif_pos hex]
  obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t := ⟨_, rfl⟩
  have hspec : ((1 : ℝ) / 2) ^ t ≤ hsTheta ε / (8 * (k : ℝ) ^ 2) := by
    rw [← ht]; exact Nat.find_spec hex
  have hmin : ∀ s < t, ¬ ((1 : ℝ) / 2) ^ s ≤ hsTheta ε / (8 * (k : ℝ) ^ 2) := by
    intro s hs
    rw [← ht] at hs
    exact Nat.find_min hex hs
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      rw [pow_zero] at hspec
      linarith
    · exact h0
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hlow : hsTheta ε / (8 * (k : ℝ) ^ 2) < 2 * ((1 : ℝ) / 2) ^ (s + 1) := by
    have h := hmin s (by omega)
    rw [not_le] at h
    rw [pow_succ ((1 : ℝ) / 2) s]; linarith
  have hP : hsP k ε = (1 / 2 : ℚ) ^ (s + 1) := by
    unfold hsP; rw [hT, ht]
  have hPR : ((hsP k ε : ℚ) : ℝ) = ((1 : ℝ) / 2) ^ (s + 1) := by
    rw [hP]; norm_num
  have hPpos : 0 < hsP k ε := by rw [hP]; positivity
  have hPRpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ (s + 1) := by positivity
  have hsP_le_half : hsP k ε ≤ 1 / 2 := by
    rw [hP, pow_succ (1 / 2 : ℚ) s]
    have : (1 / 2 : ℚ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  -- the numbers of gamma and Delta
  have hγ : hsGamma k ε = 4 * (64 * (k : ℝ) ^ 2 / ε * L) ^ (k - 1) := by
    unfold hsGamma; rw [hL]
  have hB : 0 < 64 * (k : ℝ) ^ 2 / ε * L := mul_pos (div_pos (by positivity) hε0) hLpos
  have hBx : 64 * (k : ℝ) ^ 2 / ε * L * (hsTheta ε / (8 * (k : ℝ) ^ 2)) = 2 := by
    rw [hθ]; field_simp; ring
  have hinv : 1 ≤ 64 * (k : ℝ) ^ 2 / ε * L * ((1 : ℝ) / 2) ^ (s + 1) := by
    have h := mul_lt_mul_of_pos_left hlow hB
    nlinarith
  have hPinv : 1 / ((1 : ℝ) / 2) ^ (s + 1) ≤ 64 * (k : ℝ) ^ 2 / ε * L := by
    rw [div_le_iff₀ hPRpos]; linarith
  have hγpos : 0 < hsGamma k ε := by
    rw [hγ]; exact mul_pos (by norm_num) (pow_pos hB _)
  have hk0 : (0 : ℝ) < k := by linarith
  have hD : 0 < 2 * (k : ℝ) * hsGamma k ε / ε :=
    div_pos (mul_pos (mul_pos two_pos hk0) hγpos) hε0
  refine ⟨hθpos, hθ2, hbin, hPpos, ?_, ?_, hsP_le_half, ?_, ?_, ?_⟩
  · rw [hPR]; exact hspec
  · have h1 : hsTheta ε / (8 * (k : ℝ) ^ 2) ≤ 1 / (8 * (k : ℝ) ^ 2) := by
      gcongr
      linarith
    have h2 : ((hsP k ε : ℚ) : ℝ) ≤ ((1 / (8 * (k : ℚ) ^ 2) : ℚ) : ℝ) := by
      rw [hPR]; push_cast; linarith
    exact Rat.cast_le.mp h2
  · rw [hPR, hγ]
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / ((1 : ℝ) / 2) ^ (s + 1))
      hPinv (k - 1)
    linarith
  · unfold hsDelta
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr hD)
  · unfold hsDelta
    exact Nat.le_ceil _

end RingCSP.Sparse
