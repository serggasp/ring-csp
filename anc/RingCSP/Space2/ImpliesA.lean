module

public import RingCSP.SpecSpace2

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecSpace2

/-- Forget the space conjunct of `OutputsWithinTimeSpace`. -/
theorem A6_fst {Γ : Type} [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
    {M : Cslib.Turing.SingleTapeTM Γ} {l l' : List Γ} {t s : ℕ}
    (h : OutputsWithinTimeSpace M l l' t s) : M.OutputsWithinTime l l' t :=
  h.1

theorem impliesTierA : ImpliesTierA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h k hk δ hδ
    obtain ⟨Γ, hI, hF, hD, hN, M, out, c, d, hinj, hc⟩ := h k hk δ hδ
    exact ⟨Γ, hI, hF, hD, hN, M, out, c, d, hinj, fun F hF' => A6_fst (hc F hF')⟩
  · intro h k hk
    obtain ⟨Γ, hI, hF, hD, hN, M, out, d, hinj, hc⟩ := h k hk
    refine ⟨Γ, hI, hF, hD, hN, M, out, d, hinj, fun δ hδ => ?_⟩
    obtain ⟨c, hc'⟩ := hc δ hδ
    exact ⟨c, fun F hF' => A6_fst (hc' F hF')⟩
  · intro h δ hδ
    obtain ⟨Γ, hI, hF, hD, hN, M, yes, c, d, hyes⟩ := h δ hδ
    refine ⟨Γ, hI, hF, hD, hN, M, yes, c, d, fun F hF' => ?_⟩
    obtain ⟨o, ho, hiff⟩ := hyes F hF'
    exact ⟨o, A6_fst ho, hiff⟩
  · intro h k hk δ hδ
    obtain ⟨Γ, hI, hF, hD, hN, M, enc, c, e, hinj, hw⟩ := h k hk δ hδ
    refine ⟨Γ, hI, hF, hD, hN, M, enc, c, e, hinj, fun I hI' hP => A6_fst (hw I hI' hP)⟩
  · intro h k hk δ hδ
    obtain ⟨Γ, hI, hF, hD, hN, M, enc, c, e, hinj, hw⟩ := h k hk δ hδ
    refine ⟨Γ, hI, hF, hD, hN, M, enc, c, e, hinj, fun I hI' hP => A6_fst (hw I hI' hP)⟩
  · intro h k hk c₀ hc₀ δ hδ
    obtain ⟨Γ, hI, hF, hD, hN, M, enc, c, e, hinj, hw⟩ := h k hk c₀ hc₀ δ hδ
    refine ⟨Γ, hI, hF, hD, hN, M, enc, c, e, hinj, fun I hI' hP => A6_fst (hw I hI' hP)⟩
  · intro h r hr d hd δ hδ
    obtain ⟨Γ, hI, hF, hD, hN, M, enc, c, e, hinj, hw⟩ := h r hr d hd δ hδ
    refine ⟨Γ, hI, hF, hD, hN, M, enc, c, e, hinj, fun I hI' hd' hr' => A6_fst (hw I hI' hd' hr')⟩

end RingCSP.Space2
