module

public import RingCSP.SpecLastA
public import RingCSP.Rcsp.SqrtPhi

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp RingCSPSpecLastA

/-- `log₂(2 λ_{0,j}) = 2x₀ + j + 1`. -/
private lemma A1_logb_lam0 (x0 j : ℕ) :
    Real.logb 2 (2 * (lam0P x0 j : ℝ)) = ((2 * x0 + j : ℕ) : ℝ) + 1 := by
  have h : (2 : ℝ) * (lam0P x0 j : ℝ) = (2 : ℝ) ^ ((2 * x0 + j : ℕ) + 1) := by
    simp [lam0P, pow_succ]; ring
  rw [h]
  simp [Real.logb_pow]

/-- `0 ≤ log₂(2 λ_{0,j})`. -/
private lemma A1_logb_nonneg (x0 j : ℕ) :
    (0 : ℝ) ≤ Real.logb 2 (2 * (lam0P x0 j : ℝ)) := by
  rw [A1_logb_lam0]; positivity

/-- `0 < λ_{0,j}`. -/
private lemma A1_lam0_pos (x0 j : ℕ) : (0 : ℝ) < (lam0P x0 j : ℝ) := by
  have : 0 < lam0P x0 j := by simp [lam0P]
  exact_mod_cast this

/-- `4 q_j λ = c₀ log₂(2λ_{0,j}) · λ / λ_{0,j}`. -/
private lemma A1_four_qP (c₀ x0 j : ℕ) (lam : ℝ) :
    4 * qP c₀ x0 j * lam =
      (c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ)) * (lam / (lam0P x0 j : ℝ)) := by
  have h := (A1_lam0_pos x0 j).ne'
  simp only [qP]
  field_simp

/-- The key arithmetic step: `s · c₀ log₂(2λ₀) ≤ 4 q_j λ + c₀ log₂(2λ₀)`. -/
private lemma A1_key (c₀ x0 j : ℕ) (lam : ℝ) (_hlam : 0 ≤ lam) (s : ℝ)
    (hs : s ≤ lam / (lam0P x0 j : ℝ) + 1) :
    s * ((c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ))) ≤
      4 * qP c₀ x0 j * lam + (c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ)) := by
  have hL : (0 : ℝ) ≤ (c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ)) := by
    have := A1_logb_nonneg x0 j; positivity
  calc s * ((c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ)))
      ≤ (lam / (lam0P x0 j : ℝ) + 1) * ((c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ))) :=
        mul_le_mul_of_nonneg_right hs hL
    _ = 4 * qP c₀ x0 j * lam + (c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ)) := by
        rw [A1_four_qP]; ring

theorem seg_sum_le (c₀ x0 j lam s : ℕ) (hlam : 1 ≤ lam) (mu : Fin s → ℕ)
    (hsum : ∑ t, mu t = lam) (hs : (s : ℝ) ≤ (lam : ℝ) / (lam0P x0 j : ℝ) + 1)
    (c : Fin s → ℝ)
    (hc : ∀ t, c t ≤ 2 * Real.sqrt 2 * (mu t : ℝ) +
      (c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ))) :
    ∑ t, c t ≤ 2 * Real.sqrt 2 * (lam : ℝ) + 4 * qP c₀ x0 j * (lam : ℝ) +
      (c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ)) := by
  have hlam0 : (0 : ℝ) ≤ (lam : ℝ) := le_trans zero_le_one (by exact_mod_cast hlam)
  have hmu : ∑ t : Fin s, (mu t : ℝ) = (lam : ℝ) := by
    rw [← Nat.cast_sum, hsum]
  have hstep : ∑ t, c t ≤
      2 * Real.sqrt 2 * (lam : ℝ) + (s : ℝ) * ((c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ))) := by
    refine (Finset.sum_le_sum (fun t _ => hc t)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, hmu]
    simp [nsmul_eq_mul]
  refine hstep.trans ?_
  have := A1_key c₀ x0 j (lam : ℝ) hlam0 (s : ℝ) hs
  linarith

theorem seg_count_le (c₀ x0 j lam s : ℕ) (hlam : 1 ≤ lam)
    (hs : (s : ℝ) ≤ (lam : ℝ) / (lam0P x0 j : ℝ) + 1) :
    ((2 * lam0P x0 j : ℕ) : ℝ) ^ (c₀ * s) ≤
      (2 : ℝ) ^ (4 * qP c₀ x0 j * (lam : ℝ)) * ((2 * lam0P x0 j : ℕ) : ℝ) ^ c₀ := by
  have hb : ((2 * lam0P x0 j : ℕ) : ℝ) = (2 : ℝ) ^ (2 * x0 + j + 1) := by
    push_cast [lam0P]
    ring
  have hlam0 : (0 : ℝ) ≤ (lam : ℝ) := le_trans zero_le_one (by exact_mod_cast hlam)
  have hkey := A1_key c₀ x0 j (lam : ℝ) hlam0 (s : ℝ) hs
  rw [A1_logb_lam0] at hkey
  rw [hb, ← pow_mul, ← pow_mul, ← Real.rpow_natCast (2 : ℝ) ((2 * x0 + j + 1) * (c₀ * s)),
    ← Real.rpow_natCast (2 : ℝ) ((2 * x0 + j + 1) * c₀), ← Real.rpow_add (by norm_num)]
  refine (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 ?_
  push_cast
  push_cast at hkey
  nlinarith [hkey]

end RingCSP.LastA
