/-
Paper II, Appendix A, Part G: proof of `enc:scan-exact` (`PaperII.Batch8.G.ScanExactM`).
-/
import PaperII.Proofs.Enc8ScanII

namespace PaperII.Batch8

namespace G

namespace Enc8ScanExact

/-- **`enc:scan-exact`.** -/
theorem scanExactM : ScanExactM := by
  intro K P hK hP b hb
  refine ⟨fun a ha hG hVh => Enc8ScanI.scan_i hK hb ha hG hVh,
    fun r hr hz a ha hs => Enc8ScanII.scan_ii hK hb r hr hz a ha hs,
    Enc8ScanRec.scan_iii K P hK hP b hb⟩

end Enc8ScanExact

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8ScanExact.scanExactM
