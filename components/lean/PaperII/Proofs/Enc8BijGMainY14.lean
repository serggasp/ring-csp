import PaperII.Proofs.Enc8BijGMainY13

/-! `enc:bijection` (Part G), vertex part: **the totals of the encoding of a vertex datum**:
`vTot 0, 1, 2, 3` are the total grade, total exponent, number of negative codes, and
`F(𝔣, T) - F_ext(𝔛)`; also `𝔛(𝔣,T) ∈ candSetG` with `(E)`. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

variable {hb : b ∈ extBranches (keyData x C) (params x)}

/-- **Soundness of the totals and of the candidate** for a vertex datum meeting `VCond`. -/
theorem encV_tot (d : VertD x C b) (hV : VCond d) :
    (encV hb d).1 ∈ candSetG x C b ∧ (encV hb d).1.E (params x).Be (DG x C) ∧
    vTot (encV hb d).2 0 = tgrade d ∧ vTot (encV hb d).2 1 = texp d ∧
    vTot (encV hb d).2 2 = tneg d ∧
    vTot (encV hb d).2 3 = (CopyData.Fcount d.f d.T : ℤ) - (encV hb d).1.Fext (DG x C) := by
  obtain ⟨hr, -, -, hT, hpc, hc⟩ := hV
  rw [encV_eq hb d hr]
  refine ⟨XN_mem_candSetG hb hr d.f hT, XN_E hb hr d.f hT hpc, ?_, ?_, ?_, vTot_three hc hT hpc⟩
  · rw [vTot_lt3 hc hT 0 (by decide)]
    unfold tgrade; push_cast
    refine sum_congr rfl fun e he => ?_
    split_ifs <;> simp_all
  · rw [vTot_lt3 hc hT 1 (by decide)]
    unfold texp
    rw [← sum_attach (univ.filter fun e => e ∉ d.T)]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> simp_all
  · rw [vTot_lt3 hc hT 2 (by decide)]
    unfold tneg; push_cast
    rw [← sum_attach (univ.filter fun e => e ∉ d.T)]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> simp_all

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.encV_tot
