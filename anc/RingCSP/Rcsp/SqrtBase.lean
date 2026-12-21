module

public import RingCSP.Rcsp.SqrtDefs
public import RingCSP.Rcsp.OneBit
public import RingCSP.Rcsp.NFBrute

@[expose] public section

namespace RingCSP.Rcsp

/-- `φ(λ) ≥ 1` for `λ ≥ 1`. -/
private theorem sqrtBase_one_le_phi (lam : ℕ) (hlam : 1 ≤ lam) : 1 ≤ phi (lam : ℝ) := by
  have hl : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hs : (1 : ℝ) ≤ Real.sqrt (lam : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hl
  have hg : (1 : ℝ) ≤ Real.logb 2 ((lam : ℝ) + 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    linarith
  unfold phi
  exact one_le_mul_of_one_le_of_one_le hs hg

theorem achievableS_half (K : ℕ) (hK : 2 ≤ K) : AchievableS K (1 / 2) 3 := by
  intro lam hlam d hd
  have h := achievable_half K hK lam hlam d hd
  have hp := sqrtBase_one_le_phi lam hlam
  refine h.mono (Nat.floor_le_floor ?_)
  have hA : (0 : ℝ) ≤ (1 / 2) * (K : ℝ) ^ 2 * (lam : ℝ) := by positivity
  have h1 : (2 : ℝ) ^ ((1 / 2) * (K : ℝ) ^ 2 * (lam : ℝ) + 3 * phi (lam : ℝ))
      ≥ (2 : ℝ) ^ ((1 / 2) * (K : ℝ) ^ 2 * (lam : ℝ) + 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ ((1 / 2) * (K : ℝ) ^ 2 * (lam : ℝ) + 3)
      = 8 * (2 : ℝ) ^ ((1 / 2) * (K : ℝ) ^ 2 * (lam : ℝ)) := by
    rw [Real.rpow_add (by norm_num)]
    norm_num
    ring
  rw [h2] at h1
  exact h1

end RingCSP.Rcsp
