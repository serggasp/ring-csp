import PaperII.Proofs.Enc8BijGMainK2

/-! `enc:bijection` (Part G): **`VertHypK` for the canonical encoding `encV` up to soundness and
onto.** For `encV hb` (the candidate `XN 𝔣 T` and the vertex part `vpD`), the candidate and totals
(`encV_tot`), the output `a_U(𝔣)` (`aUG_vpD`), injectivity for a fixed record (`encV_inj`), the
assembly weight (`asmWt_vpD`) and, for total grade at most `R_tr`, the assembly length
(`asmLen_vpD_K`) are proved. What remains is `VertSO`: the vertex checks `VOk` of the encoded terms
(soundness) and the onto part. `G.EncBijectionGM` follows from `VertSO` (`encBijectionGM_of_SO`). -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)}

variable (x C b) in
/-- **The residual vertex hypothesis**: soundness of the vertex checks for the canonical encoding
`encV hb` of the valid vertex data, and the onto part (every vertex part passing the vertex checks
with a candidate of bounded format passing (E) is the encoding of a valid vertex datum). Both parts
assume the hypotheses `x.Hyp B C` of the reduction (soundness needs them: the constraint values lie in
`{0,1}`, `cons01`). -/
def VertSO (B : ℕ) (hb : b ∈ extBranches (keyData x C) (params x)) : Prop :=
  x.Hyp B C →
  (∀ d : VertD x C b, VCond d → VValid d →
    ∀ τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b), τ'.r = d.r →
      VOk (encV hb d).1 (asmM (S := rowsOf (P := params x) b) (encV hb d).1 (encT b hb τ') (encV hb d).2)) ∧
  (∀ r ∈ recs (P := params x) b, ∀ X ∈ candSetG x C b, X.E (params x).Be (DG x C) →
    ∀ vp : VP b, ∀ τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b), τ'.r = r →
      VOk X (asmM (S := rowsOf (P := params x) b) X (encT b hb τ') vp) →
      ∃ d, d.r = r ∧ VCond d ∧ VValid d ∧ encV hb d = (X, vp))

/-- **`VertHypK` from `VertSO`**, with the canonical encoding `encV hb`. -/
theorem vertHypK_of_SO {hb : b ∈ extBranches (keyData x C) (params x)} (hH : x.Hyp B C)
    (h : VertSO x C b B hb) : VertHypK x C b hb := by
  obtain ⟨hVOk, hO⟩ := h hH
  refine ⟨encV hb, fun d hV hv => ?_, fun d d' hV _ hV' _ hrr he => encV_inj d d' hV hV' hrr he, hO,
    fun d hV _ hg => ?_⟩
  · obtain ⟨hX, hE, h0, h1, h2, h3⟩ := encV_tot (hb := hb) d hV
    refine ⟨hX, hE, hVOk d hV hv, h0, h1, h2, h3, fun u => ?_⟩
    obtain ⟨hr, -, -, hT, -, hc⟩ := hV
    rw [encV_eq hb d hr]
    exact aUG_vpD hc hT u
  · obtain ⟨hr, -, -, hT, -, hc⟩ := hV
    rw [encV_eq hb d hr]
    exact ⟨asmWt_vpD hc hT, asmLen_vpD_K hc hT hg⟩

/-- **`G.EncBijectionGM` from the residual vertex hypothesis `VertSO`** (soundness of the vertex
checks and the onto part for the canonical encoding). -/
theorem encBijectionGM_of_SO
    (hSO : ∀ (B C : ℕ) (x : RedInput), x.Hyp B C → NF.Defined x →
      ∀ (b : ExtBranch (keyData x C)) (hb : b ∈ extBranches (keyData x C) (params x)), VertSO x C b B hb) :
    EncBijectionGM :=
  encBijectionGM_of_vertK fun B C x hH hND b hb => vertHypK_of_SO hH (hSO B C x hH hND b hb)

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.vertHypK_of_SO
#print axioms PaperII.Batch8.G.BijG.encBijectionGM_of_SO
