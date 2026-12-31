/-
Paper II, Appendix A, Part G: proof of `enc:final-sum` (`PaperII.Batch8.G.FinalSumM`).
-/
import PaperII.Proofs.Enc8FinalSumOrd

namespace PaperII.Batch8.G

open Finset Enc8Final

/-- **enc:final-sum** (`FinalSumM`). -/
theorem finalSumM : FinalSumM := by
  refine ⟨?_, Enc8Final.orders_iv⟩
  intro x B C hH _ hN ctr hTr b hb F A hA
  have hν : ∀ r ∈ recs (P := params x) b, IsNamingG x C b r (nuFam x C b r) :=
    fun r hr => nuFam_naming hb hr
  obtain ⟨h1, h3⟩ := finalSum_core hH hN hTr hb (nuFam x C b) hν F A hA
  have hP := params_pos hN
  refine ⟨h1, fun τ hc _ => ?_, h3⟩
  have hτ := (cond_iffF hTr _ F τ).1 hc
  obtain ⟨a1, a2, a3, a4, a5⟩ := part_ii hH hP hb hTr F hτ
  exact ⟨case_memF hTr F hτ, a1, a2, a3, a4, a5⟩

end PaperII.Batch8.G

#print axioms PaperII.Batch8.G.finalSumM
