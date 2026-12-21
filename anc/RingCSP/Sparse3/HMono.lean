module

public import RingCSP.Sparse3.HDefs

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

theorem HMono_L (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (3 : ℝ) ≤ Real.logb 2 (4 * Real.exp 1 / ε) := by
  have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hx8 : (8 : ℝ) ≤ 4 * Real.exp 1 / ε := by
    rw [le_div_iff₀ hε0]; linarith
  rw [Real.logb, le_div_iff₀ hlog2pos]
  have h := Real.log_le_log (by norm_num) hx8
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h
  push_cast at h
  linarith

theorem HMono_base (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ 64 * (k : ℝ) ^ 2 / ε * Real.logb 2 (4 * Real.exp 1 / ε) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ 64 * (k : ℝ) ^ 2 / ε := by
    rw [le_div_iff₀ hε0]; nlinarith
  exact one_le_mul_of_one_le_of_one_le h1 (by linarith [HMono_L ε hε0 hε1])

theorem HMono_base_le (k k' : ℕ) (ε : ℝ) (hk : k' ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    64 * (k' : ℝ) ^ 2 / ε * Real.logb 2 (4 * Real.exp 1 / ε) ≤
      64 * (k : ℝ) ^ 2 / ε * Real.logb 2 (4 * Real.exp 1 / ε) := by
  have hsq : (k' : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) 2
  have hdiv : 64 * (k' : ℝ) ^ 2 / ε ≤ 64 * (k : ℝ) ^ 2 / ε :=
    div_le_div_of_nonneg_right (by linarith) hε0.le
  exact mul_le_mul_of_nonneg_right hdiv (by linarith [HMono_L ε hε0 hε1])

theorem HMono_gamma (k k' : ℕ) (ε : ℝ) (hk' : 2 ≤ k') (hk : k' ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    hsGamma k' ε ≤ hsGamma k ε := by
  have hB' := HMono_base k' ε hk' hε0 hε1
  unfold hsGamma
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc (64 * (k' : ℝ) ^ 2 / ε * Real.logb 2 (4 * Real.exp 1 / ε)) ^ (k' - 1)
      ≤ (64 * (k' : ℝ) ^ 2 / ε * Real.logb 2 (4 * Real.exp 1 / ε)) ^ (k - 1) :=
        pow_le_pow_right₀ hB' (by omega)
    _ ≤ (64 * (k : ℝ) ^ 2 / ε * Real.logb 2 (4 * Real.exp 1 / ε)) ^ (k - 1) :=
        pow_le_pow_left₀ (by linarith) (HMono_base_le k k' ε hk hε0 hε1) _

theorem HMono_delta (k k' : ℕ) (ε : ℝ) (hk' : 2 ≤ k') (hk : k' ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    hsDelta k' ε ≤ hsDelta k ε := by
  have hg := HMono_gamma k k' ε hk' hk hε0 hε1
  have hB' := HMono_base k' ε hk' hε0 hε1
  have hg0 : 0 ≤ hsGamma k' ε := by
    unfold hsGamma
    exact mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)
  have hkR : (k' : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 2 * (k' : ℝ) * hsGamma k' ε ≤ 2 * (k : ℝ) * hsGamma k ε :=
    mul_le_mul (mul_le_mul_of_nonneg_left hkR (by norm_num)) hg hg0 (by positivity)
  unfold hsDelta
  exact Nat.ceil_mono (div_le_div_of_nonneg_right h1 hε0.le)

theorem HMono_hsK (N k : ℕ) (hk : 2 ≤ k) :
    2 ≤ hsK N k ∧ hsK N k ≤ k ∧ hsK N k ≤ N + 2 ∧ ∀ m, m ≤ k → m ≤ N → m ≤ hsK N k := by
  unfold hsK
  refine ⟨by omega, by omega, by omega, fun m h1 h2 => by omega⟩

end RingCSP.Sparse3
