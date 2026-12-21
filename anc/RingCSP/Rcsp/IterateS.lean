module

public import RingCSP.Rcsp.AmplifyS
public import RingCSP.Rcsp.SqrtBase
public import RingCSP.Rcsp.SqrtParams2

@[expose] public section

namespace RingCSP.Rcsp

theorem achievableS_seq (c₀ DP : ℕ) (hPS : PiecesSpec c₀ DP) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ x0 : ℕ, 24 ≤ x0 → c₀ ≤ x0 → ∀ j, AchievableS (Khat x0 j) (ehat x0 j) (Dhat x0 C j) := by
  obtain ⟨C, hC1, hstep⟩ := amplifyS c₀ DP hPS
  refine ⟨C, hC1, ?_⟩
  intro x0 hx hc j
  induction j with
  | zero =>
    have hK : 2 ≤ Khat x0 0 := two_le_Khat x0 0 (by omega)
    show AchievableS (Khat x0 0) (1 / 2) 3
    exact achievableS_half (Khat x0 0) hK
  | succ j ih =>
    have hC0 : 0 ≤ C := by linarith
    have key := hstep (Khat x0 j) (ghat x0 j) (ehat x0 j) (Dhat x0 C j) (zeta j)
      (two_le_Khat x0 j (by omega)) (Khat_le_ghat x0 j) (ehat_pos x0 j).le (ehat_le_one x0 j hx)
      (Dhat_nonneg x0 C hC0 j) (zeta_pos j) (zeta_le j) (G1_ghat x0 j hx) (G3_ghat x0 j c₀ hc)
      (G2_ghat x0 j hx) ih
    rw [Khat_succ]
    show AchievableS (ghat x0 j * ghat x0 j)
      ((1 / Real.sqrt 2 + 8 * zeta j) * ehat x0 j + 4 / (Khat x0 j : ℝ))
      (C * (ghat x0 j : ℝ) ^ 4 * (Dhat x0 C j + 1))
    exact key

end RingCSP.Rcsp
