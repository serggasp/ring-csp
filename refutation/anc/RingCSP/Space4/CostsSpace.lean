module

public import RingCSP.SpecSpace4
public import RingCSP.Costs.CorCosts
public import RingCSP.Costs.CorLinSparsify
public import RingCSP.Space2.BridgeSp
public import RingCSP.Space2.SchArith

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSPSpecCosts RingCSPSpecUniform Groundwork

/-- **`cor:costs`** in polynomial space. -/
theorem corCostsSpace : CorCostsSpace := by
  intro k hk c₀ _ s _ δ hδ
  obtain ⟨k', s₀, c₁, e₁, K, hrun⟩ := RingCSP.Costs.costM_runs k (by omega) c₀ s δ hδ
  obtain ⟨hP⟩ := RingCSP.Costs.costM_isPolyT s k' s₀
  obtain ⟨Γ, i1, i2, i3, i4, M, enc, C, q, hinj, hM⟩ :=
    RingCSP.Space2.stepped_singleTape_space (RingCSP.Costs.costM s k' s₀)
  obtain ⟨c', e', har⟩ := RingCSP.Group3.final_arith C q c₁ e₁ K δ
  obtain ⟨cs, es, hsp⟩ := RingCSP.Space2.final_space_arith C q c₁ e₁
  refine ⟨Γ, i1, i2, i3, i4, M, enc, max c' cs, max e' es, hinj,
    fun I hI hk' hlong => ?_⟩
  obtain ⟨T, hT, hTle⟩ := hrun I hI hk' hlong
  refine RingCSP.Space2.OutputsWithinTimeSpace.mono (hM _ _ _ _ hT) ?_ ?_
  · refine (har (I.n + I.totalWidth) _ T hTle).trans ?_
    exact Nat.mul_le_mul (Nat.mul_le_mul (le_max_left _ _) le_rfl)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  · refine (hsp _).trans ?_
    exact Nat.mul_le_mul (le_max_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))

/-- **The sparsification form of `cor:linear-constraints`** in polynomial space. -/
theorem corLinearSparsifySpace : CorLinearSparsifySpace := by
  intro k hk c₀ _ s _ δ hδ
  obtain ⟨k', s₀, c₁, e₁, K, hrun⟩ := RingCSP.Costs.linM_runs k (by omega) c₀ s δ hδ
  obtain ⟨hP⟩ := RingCSP.Costs.linM_isPolyT s k' s₀
  obtain ⟨Γ, i1, i2, i3, i4, M, enc, C, q, hinj, hM⟩ :=
    RingCSP.Space2.stepped_singleTape_space (RingCSP.Costs.linM s k' s₀)
  obtain ⟨c', e', har⟩ := RingCSP.Group3.final_arith C q c₁ e₁ K δ
  obtain ⟨cs, es, hsp⟩ := RingCSP.Space2.final_space_arith C q c₁ e₁
  refine ⟨Γ, i1, i2, i3, i4, M, enc, max c' cs, max e' es, hinj, fun I hI hlong => ?_⟩
  obtain ⟨T, hT, hTle⟩ := hrun I hI hlong
  refine RingCSP.Space2.OutputsWithinTimeSpace.mono (hM _ _ _ _ hT) ?_ ?_
  · refine (har I.n _ T hTle).trans ?_
    exact Nat.mul_le_mul (Nat.mul_le_mul (le_max_left _ _) le_rfl)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  · refine (hsp _).trans ?_
    exact Nat.mul_le_mul (le_max_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))

end RingCSP.Space4
