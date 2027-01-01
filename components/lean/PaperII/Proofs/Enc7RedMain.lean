import PaperII.Proofs.Enc7RedBounds
import PaperII.Proofs.Enc7RedId

/-! # `RedF.EncReductionFixedExplicit`

Assembly of the bounds half (`Enc7RedBounds`), decoding (`Enc7RedIdCode.redF_decode`) and the
identity `enc:eq-fixed` (`Enc7RedId.redF_identity`). -/

namespace PaperII.Batch7.Proofs.RedMain

open PaperII.Batch7 PaperII.Batch7.Proofs

/-- **`enc:reduction-fixed` for the explicit reduction of Part F** (`RedF.EncReductionFixedExplicit`). -/
theorem encReductionFixedExplicit : RedF.EncReductionFixedExplicit :=
  RedBounds.encReductionFixedExplicit_of
    (fun B C _ _ d hd => RedIdCode.redF_decode B C d hd)
    (fun B C _ _ => ⟨0, fun Nstar _ x hx A hA =>
      ((RedId.redF_identity B C Nstar x hx).2 A hA).1⟩)

end PaperII.Batch7.Proofs.RedMain

#print axioms PaperII.Batch7.Proofs.RedMain.encReductionFixedExplicit
