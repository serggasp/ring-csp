module

public import RingCSP.Space2.SchArith
public import RingCSP.Space2.BridgeSp
public import RingCSP.Group3W.CorWeighted
public import RingCSP.Group3W.CorWide

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecSpace2 RingCSPSpecGroup3 RingCSPSpecUniform RingCSP.Group3W Groundwork

/-- A5 helper: one step machine with state size `c₁ (L+1)^e₁` and time bound `⌈2^{δ n}⌉`
gives one single-tape machine with the bounds of `CorWeightedSpace`. -/
private theorem A5_assemble (M : Stepped (List Bool) (List Bool)) [IsPolyT M]
    (c₁ e₁ : ℕ) (K δ : ℝ) (P : WInst → Prop)
    (hrun : ∀ I : WInst, I.WellFormed → P I → ∃ T : ℕ,
      M.Runs (encNats I.nats) T (c₁ * ((encNats I.nats).length + 1) ^ e₁) (intWord I.Z) ∧
        (T : ℝ) + 1 ≤ 2 ^ (δ / 2 * ((I.n + I.totalWidth : ℕ) : ℝ) + K)) :
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (TM : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ), Function.Injective enc ∧
      WComputesWithinTS TM enc P (wBound δ c e fun I => I.n + I.totalWidth)
        (fun I => c * ((encNats I.nats).length + 1) ^ e) := by
  obtain ⟨Γ, i1, i2, i3, i4, TM, enc, C, q, hinj, hM⟩ := stepped_singleTape_space M
  obtain ⟨c', e', har⟩ := RingCSP.Group3.final_arith C q c₁ e₁ K δ
  obtain ⟨cs, es, hsp⟩ := final_space_arith C q c₁ e₁
  refine ⟨Γ, i1, i2, i3, i4, TM, enc, max c' cs, max e' es, hinj, fun I hI hPI => ?_⟩
  obtain ⟨T, hT, hTle⟩ := hrun I hI hPI
  refine OutputsWithinTimeSpace.mono (hM _ _ _ _ hT) ?_ ?_
  · unfold wBound
    exact (har (I.n + I.totalWidth) ((encNats I.nats).length) T hTle).trans
      (bound_mono _ _ (le_max_left _ _) (le_max_left _ _))
  · exact (hsp _).trans (Nat.mul_le_mul (le_max_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))

/-- **`cor:weighted`** with polynomial space. -/
theorem corWeightedSpace : CorWeightedSpace := by
  intro k hk δ hδ
  obtain ⟨s₀, c₁, e₁, K, hrun⟩ := wM_runs k (by omega) δ hδ
  obtain ⟨hP⟩ := wM_isPolyT k s₀
  refine A5_assemble (wM k s₀) c₁ e₁ K δ _ ?_
  intro I hI hPI
  exact hrun I hI hPI.1 hPI.2

/-- **`cor:weighted`, "in particular": the weighted model count**, with polynomial space. -/
theorem corWeightedModelCountSpace : CorWeightedModelCountSpace := by
  intro k hk δ hδ
  obtain ⟨Γ, i1, i2, i3, i4, M, enc, c, e, hinj, hW⟩ :=
    corWeightedSpace k hk (δ / 2) (by positivity)
  refine ⟨Γ, i1, i2, i3, i4, M, enc, c, e, hinj, fun I hI hPI => ?_⟩
  obtain ⟨hF, h1, hnd⟩ := hPI
  have hL : I.totalWidth ≤ I.n := totalWidth_le_n I hI h1 hnd
  have htime : wBound (δ / 2) c e (fun I => I.n + I.totalWidth) I ≤
      wBound δ c e (fun I => I.n) I := by
    unfold wBound
    have hexp : δ / 2 * (((I.n + I.totalWidth : ℕ) : ℝ)) ≤ δ * (I.n : ℝ) := by
      have : ((I.n + I.totalWidth : ℕ) : ℝ) ≤ 2 * (I.n : ℝ) := by
        push_cast
        have : (I.totalWidth : ℝ) ≤ I.n := by exact_mod_cast hL
        linarith
      nlinarith
    have hceil : ⌈(2 : ℝ) ^ (δ / 2 * (((I.n + I.totalWidth : ℕ) : ℝ)))⌉₊ ≤
        ⌈(2 : ℝ) ^ (δ * (I.n : ℝ))⌉₊ :=
      Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hceil)
  exact OutputsWithinTimeSpace.mono
    (hW I hI ⟨hF, fun cc hcc => by rw [h1 cc hcc]; omega⟩) htime le_rfl

/-- **`cor:wide`** with polynomial space. -/
theorem corWideSpace : CorWideSpace := by
  intro k hk c₀ _ δ hδ
  obtain ⟨k', s₀, c₁, e₁, K, hrun⟩ := wdM_runs k (by omega) c₀ δ hδ
  obtain ⟨hP⟩ := wdM_isPolyT k' s₀
  refine A5_assemble (wdM k' s₀) c₁ e₁ K δ _ ?_
  intro I hI hPI
  exact hrun I hI hPI.1 hPI.2

end RingCSP.Space2
