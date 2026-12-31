/-
`RedG.EncReductionExplicit` (Paper II, Appendix A, Part G), given `enc:bijection`.
-/
import PaperII.Proofs.Enc8RedGBnd

/-! # `RedG.EncReductionExplicit` from `G.EncBijectionGM`

Assembly of the bounds half (`Enc8RedGBnd.redG_bounds`), decoding (`Enc8RedGDec.redG_decode`, used
in both halves) and the identity `enc:eq-reduction` (`Enc8RedGId.redG_identity_of`, which needs
`enc:bijection`). Everything but the identity is proved unconditionally. -/

namespace PaperII.Batch8.G.Enc8RedG

open PaperII PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch8.G.RedG

noncomputable section

/-- **`enc:reduction` for the explicit reduction of Part G**, given `enc:bijection`
(`G.EncBijectionGM`): `RedG.EncReductionExplicit`. -/
theorem encReductionExplicit_of (hbij : EncBijectionGM) : RedG.EncReductionExplicit := by
  intro B C hB hC
  refine ⟨1, fun Nstar hNs => ?_⟩
  obtain ⟨c, cp, hc, hscope, hbnd⟩ := redG_bounds B C hB hC Nstar hNs
  refine ⟨c, cp, hc, hscope, fun x h => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hbnd x h
  obtain ⟨i1, i2⟩ := redG_identity_of hbij B C Nstar hC hNs x h
  exact ⟨i1, fun A hA => ⟨(i2 A hA).1, (i2 A hA).2⟩, b1, b2, b3, b4⟩

end

end PaperII.Batch8.G.Enc8RedG

#print axioms PaperII.Batch8.G.Enc8RedG.encReductionExplicit_of
