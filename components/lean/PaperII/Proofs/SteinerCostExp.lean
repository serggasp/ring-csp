/-
Proof of `cor:steiner-cost-values`, exponent arithmetic (`PaperII.Batch3.CorSteinerCostValuesExpM`).

`t ℓ(S) ≤ 1200 τ̂(S)`: it suffices that `t ℓ^{3/2} ≤ 1200 S` (as `λ(S) ≥ 1`). If `ℓ³ ≤ n²`, then
`t ℓ^{3/2} ≤ t n ≤ S`; otherwise `t ≤ n² + 1 ≤ ℓ³`, so `t ℓ^{3/2} ≤ ℓ⁵ ≤ 200 · 2^ℓ ≤ 400 (S + 2)`.
-/
import PaperII.Spec.Batch3

namespace PaperII.Batch3.SteinerCostExpProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3

lemma pow5_le (l : ℕ) : l ^ 5 ≤ 200 * 2 ^ l := by
  induction l with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 8
    · interval_cases k <;> norm_num
    · have h8 : 8 ≤ k := by omega
      have : (k + 1) ^ 5 ≤ 2 * k ^ 5 := by
        have h1 : 8 * k ^ 4 ≤ k ^ 5 := by
          calc 8 * k ^ 4 ≤ k * k ^ 4 := Nat.mul_le_mul_right _ h8
            _ = k ^ 5 := by ring
        have h2 : 8 * k ^ 3 ≤ k ^ 4 := by
          calc 8 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right _ h8
            _ = k ^ 4 := by ring
        have h3 : 8 * k ^ 2 ≤ k ^ 3 := by
          calc 8 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ h8
            _ = k ^ 3 := by ring
        have h4 : 8 * k ≤ k ^ 2 := by
          calc 8 * k ≤ k * k := Nat.mul_le_mul_right _ h8
            _ = k ^ 2 := by ring
        nlinarith
      calc (k + 1) ^ 5 ≤ 2 * k ^ 5 := this
        _ ≤ 2 * (200 * 2 ^ k) := Nat.mul_le_mul_left _ ih
        _ = 200 * 2 ^ (k + 1) := by ring

theorem corSteinerCostValuesExpM : CorSteinerCostValuesExpM := by
  refine ⟨1200, by norm_num, fun t n S hn ht htn hS => ?_⟩
  have hS1 : 1 ≤ S := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hS
  have hl2 : 2 ≤ ell S := by
    unfold ell
    by_contra h
    push_neg at h
    have := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num)).mp (Nat.le_of_lt_succ h)
    norm_num at this; omega
  have hlam : 1 ≤ lam S := Nat.clog_pos (by norm_num) (by omega)
  have h2l : 2 ^ ell S ≤ 2 * (S + 2) := by
    have := Nat.pow_pred_clog_lt_self 2 (x := S + 2) (by omega)
    have e : 2 ^ ell S = 2 * 2 ^ (Nat.clog 2 (S + 2)).pred := by
      unfold ell
      rw [← pow_succ']; congr 1
    rw [e]; omega
  -- the key bound `t ℓ √ℓ ≤ 1200 S`
  set l := ell S with hl
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hsq0 : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl0
  have hsql : Real.sqrt l ≤ l := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
    nlinarith
  have key : (t : ℝ) * l * Real.sqrt l ≤ 1200 * S := by
    by_cases hc : l ^ 3 ≤ n ^ 2
    · have h1 : (l : ℝ) * Real.sqrt l ≤ n := by
        have e : (l : ℝ) * Real.sqrt l = Real.sqrt ((l : ℝ) ^ 3) := by
          rw [show (l : ℝ) ^ 3 = l ^ 2 * l by ring, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by positivity)]
        rw [e, Real.sqrt_le_left (by positivity)]
        exact_mod_cast hc
      calc (t : ℝ) * l * Real.sqrt l = t * (l * Real.sqrt l) := by ring
        _ ≤ t * n := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ S := by exact_mod_cast hS
        _ ≤ 1200 * S := by have : (0 : ℝ) ≤ S := by positivity
                           linarith
    · push_neg at hc
      have ht3 : t ≤ l ^ 3 := by omega
      have h5 : t * l * l ≤ 200 * 2 ^ l := by
        calc t * l * l ≤ l ^ 3 * l * l := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht3)
          _ = l ^ 5 := by ring
          _ ≤ 200 * 2 ^ l := pow5_le l
      have h6 : t * l * l ≤ 1200 * S := by omega
      calc (t : ℝ) * l * Real.sqrt l ≤ t * l * l :=
            mul_le_mul_of_nonneg_left hsql (by positivity)
        _ ≤ 1200 * S := by exact_mod_cast h6
  unfold tauHat
  rw [← hl]
  have hlam1 : (1 : ℝ) ≤ (lam S : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ lam S := by exact_mod_cast hlam
    nlinarith
  rw [mul_div_assoc', le_div_iff₀ hsq0]
  calc (t : ℝ) * l * Real.sqrt l ≤ 1200 * S := key
    _ ≤ 1200 * (S * (lam S : ℝ) ^ 2) := by
        have : (0 : ℝ) ≤ S := by positivity
        nlinarith

end PaperII.Batch3.SteinerCostExpProof

#print axioms PaperII.Batch3.SteinerCostExpProof.corSteinerCostValuesExpM
