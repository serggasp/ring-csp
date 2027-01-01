module

public import RingCSP.SpecSpace4

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpecSpace2 RingCSPSpecSpace4

/-- Forget the space conjunct of `OutputsWithinTimeSpace`. -/
theorem ImpliesTM_fst {Γ : Type} [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
    {M : Cslib.Turing.SingleTapeTM Γ} {l l' : List Γ} {t s : ℕ}
    (h : OutputsWithinTimeSpace M l l' t s) : M.OutputsWithinTime l l' t :=
  h.1

theorem impliesCosts : CorCostsSpace → RingCSPSpecCosts.CorCosts := by
  intro h k hk c₀ hc₀ s hs δ hδ
  obtain ⟨Γ, hI, hF, hD, hN, M, enc, c, e, hinj, hw⟩ := h k hk c₀ hc₀ s hs δ hδ
  refine ⟨Γ, hI, hF, hD, hN, M, enc, c, e, hinj, fun I hI' hcc hP => ?_⟩
  exact ImpliesTM_fst (hw I hI' hcc hP)

theorem impliesSparsify : CorLinearSparsifySpace → RingCSPSpecCosts.CorLinearSparsify := by
  intro h k hk c₀ hc₀ s hs δ hδ
  obtain ⟨Γ, hI, hF, hD, hN, M, enc, c, e, hinj, hw⟩ := h k hk c₀ hc₀ s hs δ hδ
  refine ⟨Γ, hI, hF, hD, hN, M, enc, c, e, hinj, fun I hI' hP => ?_⟩
  exact ImpliesTM_fst (hw I hI' hP)

theorem impliesCircExact : CircExactSpace → RingCSPSpecCircuits.CircExact := by
  intro h φ hm hd
  obtain ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj, hw⟩ := h φ hm hd
  refine ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj, fun C k b hC hcl hk hA hm1 hb hH => ?_⟩
  obtain ⟨N, D, hD1, hN1, hamp, hout⟩ := hw C k b hC hcl hk hA hm1 hb hH
  exact ⟨N, D, hD1, hN1, hamp, ImpliesTM_fst hout⟩

theorem impliesCircApprox : CircApproxSpace → RingCSPSpecCircuits.CircApprox := by
  intro h
  obtain ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj, hw⟩ := h
  refine ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj,
    fun T A k s p hT hk hA hm hg hsp hap => ?_⟩
  obtain ⟨N₁, N₂, D, hD1, hamp, hout⟩ := hw T A k s p hT hk hA hm hg hsp hap
  exact ⟨N₁, N₂, D, hD1, hamp, ImpliesTM_fst hout⟩

end RingCSP.Space4
