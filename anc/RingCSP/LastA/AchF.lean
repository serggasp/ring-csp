module

public import RingCSP.SpecLastA

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp RingCSPSpecLastA

theorem achievableF_const : AchievableFConst := by
  unfold AchievableFConst AchievableF Achievable
  intro K e κ
  have h2 : ∀ lam : ℕ, ⌊κ * (2 : ℝ) ^ (e * (K : ℝ) ^ 2 * lam)⌋₊ =
      ⌊(2 : ℝ) ^ (e * (K : ℝ) ^ 2 * lam) * κ⌋₊ := fun lam => by rw [mul_comm]
  constructor
  · intro h lam hlam d hd
    rw [h2 lam]
    exact h lam hlam d hd
  · intro h lam hlam d hd
    show OCost (ZNF K d) ⌊(2 : ℝ) ^ (e * (K : ℝ) ^ 2 * lam) * κ⌋₊
    rw [← h2 lam]
    exact h lam hlam d hd

theorem achievableF_upTo (K : ℕ) (e : ℝ) (M : ℕ → ℝ) (Lam : ℕ) (h : AchievableF K e M) :
    AchievableFUpTo K e M Lam := by
  intro lam hlam _ d hd
  exact h lam hlam d hd

end RingCSP.LastA
