module

public import RingCSP.SpecUniform

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2

/-- Helper: `OutputsWithinTime` is monotone in the time bound. -/
private theorem UKMono_outputs_mono {Γ : Type} [Inhabited Γ] [Fintype Γ] [DecidableEq Γ]
    (M : Cslib.Turing.SingleTapeTM Γ) (l l' : List Γ) {m n : ℕ}
    (h : M.OutputsWithinTime l l' m) (hmn : m ≤ n) : M.OutputsWithinTime l l' n := by
  unfold Cslib.Turing.SingleTapeTM.OutputsWithinTime Relation.RelatesWithinSteps at h ⊢
  obtain ⟨k, hk, hr⟩ := h
  exact ⟨k, le_trans hk hmn, hr⟩

/-- **K01.** -/
theorem uniform_mono {ι ι' : Type} {e : ℕ} {K : ι → Shape → Prop} {T : ι → Shape → ℝ}
    {K' : ι' → Shape → Prop} {T' : ι' → Shape → ℝ} (h : UniformWithinE e K T)
    (hT : ∀ i' S, S.Reduced → K' i' S → ∃ i, K i S ∧ T i S ≤ T' i' S) :
    UniformWithinE e K' T' := by
  obtain ⟨Γ, hI, hF, hD, hN, M, enc, A, hinj, hall⟩ := h
  refine ⟨Γ, hI, hF, hD, hN, M, enc, A, hinj, ?_⟩
  intro i' S hS hK'
  obtain ⟨i, hKi, hTi⟩ := hT i' S hS hK'
  obtain ⟨hc, hw⟩ := hall i S hS hKi
  refine ⟨⟨le_trans hc.1 hTi, hc.2⟩, ?_⟩
  unfold Writes at hw ⊢
  refine UKMono_outputs_mono M _ _ hw ?_
  apply Nat.pow_le_pow_left
  exact Nat.mul_le_mul_right _ (Nat.ceil_mono hTi)

end RingCSP.Unif
