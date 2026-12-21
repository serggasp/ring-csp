module

public import RingCSP.Space2.SchArith
public import RingCSP.Space2.BridgeSp
public import RingCSP.Group3.CorBoolean

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecSpace2

theorem corBooleanSpace : CorBooleanSpace := by
  intro r hr d hd δ hδ
  obtain ⟨s₀, c₁, e₁, K, hrun⟩ := RingCSP.Group3.g3M_runs r d hr hd δ hδ
  obtain ⟨hP⟩ := RingCSP.Group3.g3M_isPolyT (Nat.clog 2 d) r s₀
  obtain ⟨Γ, i1, i2, i3, i4, M, enc, C, q, hinj, hM⟩ :=
    stepped_singleTape_space (RingCSP.Group3.g3M (Nat.clog 2 d) r s₀)
  obtain ⟨ct, et, har⟩ := RingCSP.Group3.final_arith C q c₁ e₁ K δ
  obtain ⟨cs, es, hsp⟩ := final_space_arith C q c₁ e₁
  refine ⟨Γ, i1, i2, i3, i4, M, enc, max ct cs, max et es, hinj, fun I hI hdom hsc => ?_⟩
  obtain ⟨T, hT, hTle⟩ := hrun I hI hdom hsc
  have hmain := hM _ _ _ _ hT
  refine OutputsWithinTimeSpace.mono hmain ?_ ?_
  · unfold RingCSPSpecGroup3.cBound
    exact le_trans (har I.n _ T hTle) (bound_mono _ _ (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (hsp _) (Nat.mul_le_mul (le_max_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))

end RingCSP.Space2
