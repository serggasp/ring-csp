module

public import RingCSP.Unif.UZStep
public import RingCSP.Unif.UZBase

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

/-- **Z05.** -/
theorem zach_seq (c1 : ℕ) (hc1 : C1OK c1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ x₁ : ℕ, ∀ x0, x₁ ≤ x0 → ∀ j, ZAch c1 x0 j (ehat x0 j) (Dhat x0 C j) := by
  obtain ⟨C, hC1, x₁, hstep⟩ := zach_step c1 hc1
  refine ⟨C, hC1, max x₁ 24, ?_⟩
  intro x0 hx j
  have hx1 : x₁ ≤ x0 := le_trans (le_max_left _ _) hx
  have hx24 : 24 ≤ x0 := le_trans (le_max_right _ _) hx
  have hC0 : 0 ≤ C := by linarith
  induction j with
  | zero => exact zach_zero c1 x0
  | succ j ih =>
    exact hstep x0 hx1 j _ _ (ehat_pos x0 j).le (ehat_le_one x0 j hx24)
      (Dhat_nonneg x0 C hC0 j) ih

end RingCSP.Unif
