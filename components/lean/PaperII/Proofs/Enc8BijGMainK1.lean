import PaperII.Proofs.Enc8BijGMainLenAsmB

/-! `enc:bijection` (Part G): **the assembly bounds only for kept vertex data.** `LenHypC` is about
locally valid *kept* terms; by the onto part such a term is `asmM X (encT τ') (encV d).2` for a valid
vertex datum `d`, and keptness gives `tgrade d ≤ R_tr` (`keptG_asm_iff`, through `vTot 0 = tgrade`).
So the assembly bounds of `VertHypA` are needed only for valid vertex data with `tgrade d ≤ R_tr`
(`VertHypK`, `lenHypC_of_asm_K`), and `G.EncBijectionGM` follows from `VertHypK`
(`encBijectionGM_of_vertK`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)}

/-- **`LenHypC` from the assembly bounds of the kept encoded vertex data.** As `lenHypC_of_asm`,
with the bounds asked only under `tgrade d ≤ R_tr`; uses the totals part `hE` of the encoding. -/
theorem lenHypC_of_asm_K (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    {encV : VertD x C b → Expo.Cand (nPV x C b) × VP b}
    (hE : ∀ d, VCond d → VValid d →
      vTot (encV d).2 0 = tgrade d ∧ vTot (encV d).2 1 = texp d ∧ vTot (encV d).2 2 = tneg d ∧
      vTot (encV d).2 3 = (CopyData.Fcount d.f d.T : ℤ) - (encV d).1.Fext (DG x C))
    (hO : ∀ r ∈ recs (P := params x) b, ∀ X ∈ candSetG x C b, X.E (params x).Be (DG x C) →
      ∀ vp : VP b, ∀ τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b), τ'.r = r →
        VOk X (asmM (S := rowsOf (P := params x) b) X (encT b hb τ') vp) →
        ∃ d, d.r = r ∧ VCond d ∧ VValid d ∧ encV d = (X, vp))
    (hA : ∀ d, VCond d → VValid d → tgrade d ≤ (numsG x C b x.μ').Rtr →
      asmWt b (encV d).2 ≤ 4 * ddG x * mTot (keyData x C) (params x) ∧
      asmLen b (encV d).2 ≤ lTm x C b (numsG x C b x.μ') 4) :
    LenHypC x C b := by
  intro F σE X hX t hvalid _ hK
  have hS := rowHyp_rowsOf hH hb
  obtain ⟨hv0, hVOk⟩ := (validM_iff_tr t).1 hvalid
  have hen : encT b hb (decT (toTr t)) = toTr t := encT_decT hH hb hS hv0
  have hcd : CondD b (decT (toTr t)) := condD_decT hH hS hv0
  have hrec : (decT (toTr t)).r ∈ recs (P := params x) b := recs_decT hv0
  have ht : t = asmM X (encT b hb (decT (toTr t))) (vpOf t) := by rw [hen, asmM_eta]
  have hXE : X.E (params x).Be (DG x C) := hK.1
  rw [ht] at hVOk hK
  obtain ⟨d, -, hvc, hvv, hd⟩ := hO _ hrec X hX hXE (vpOf t) _ rfl hVOk
  have hvp : (encV d).2 = vpOf t := congrArg Prod.snd hd
  have hX1 : (encV d).1 = X := congrArg Prod.fst hd
  obtain ⟨h0, h1, h2, h3⟩ := hE d hvc hvv
  rw [hvp] at h0 h1 h2
  rw [hvp, hX1] at h3
  obtain ⟨-, hg, -⟩ := (keptG_asm_iff hH hb hcd d h0 h1 h2 h3 F σE).1 hK
  obtain ⟨hw, hl⟩ := hA d hvc hvv hg
  rw [hvp] at hw hl
  exact ⟨(asm_len_le t).trans hl, (asm_wt_le t).trans hw⟩

variable (x C b) in
/-- **The vertex part of `enc:bijection` with the assembly bounds for kept data**: `VertHyp`, and
the vertex parts of the encodings of valid vertex data with total grade `≤ R_tr` have assembly
weight `≤ 4𝔡 m_tot` and assembly length `≤ lTm 4`. -/
def VertHypK (hb : b ∈ extBranches (keyData x C) (params x)) : Prop :=
  ∃ encV : VertD x C b → Expo.Cand (nPV x C b) × VP b,
    (∀ d, VCond d → VValid d →
      (encV d).1 ∈ candSetG x C b ∧ (encV d).1.E (params x).Be (DG x C) ∧
      (∀ τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b), τ'.r = d.r →
        VOk (encV d).1 (asmM (S := rowsOf (P := params x) b) (encV d).1 (encT b hb τ') (encV d).2)) ∧
      vTot (encV d).2 0 = tgrade d ∧ vTot (encV d).2 1 = texp d ∧ vTot (encV d).2 2 = tneg d ∧
      vTot (encV d).2 3 = (CopyData.Fcount d.f d.T : ℤ) - (encV d).1.Fext (DG x C) ∧
      ∀ u, aUG x C b d.r d.f u = decide ((encV d).2.2.2 u = .lt)) ∧
    (∀ d d', VCond d → VValid d → VCond d' → VValid d' → d.r = d'.r → encV d = encV d' → d = d') ∧
    (∀ r ∈ recs (P := params x) b, ∀ X ∈ candSetG x C b, X.E (params x).Be (DG x C) →
      ∀ vp : VP b, ∀ τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b), τ'.r = r →
        VOk X (asmM (S := rowsOf (P := params x) b) X (encT b hb τ') vp) →
        ∃ d, d.r = r ∧ VCond d ∧ VValid d ∧ encV d = (X, vp)) ∧
    (∀ d, VCond d → VValid d → tgrade d ≤ (numsG x C b x.μ').Rtr →
      asmWt b (encV d).2 ≤ 4 * ddG x * mTot (keyData x C) (params x) ∧
      asmLen b (encV d).2 ≤ lTm x C b (numsG x C b x.μ') 4)

lemma vertHyp_of_K {hb : b ∈ extBranches (keyData x C) (params x)} (h : VertHypK x C b hb) :
    VertHyp x C b hb := by
  obtain ⟨encV, hE, hI, hO, -⟩ := h
  exact ⟨encV, hE, hI, hO⟩

lemma lenHypC_of_K (hH : x.Hyp B C) {hb : b ∈ extBranches (keyData x C) (params x)}
    (h : VertHypK x C b hb) : LenHypC x C b := by
  obtain ⟨encV, hE, -, hO, hA⟩ := h
  refine lenHypC_of_asm_K hH hb (fun d hc hv => ?_) hO hA
  obtain ⟨-, -, -, h0, h1, h2, h3, -⟩ := hE d hc hv
  exact ⟨h0, h1, h2, h3⟩

/-- **The first half of `enc:bijection`** from `VertHypK`. -/
theorem main_half_vertK (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    (hV : VertHypK x C b hb) (F : ℕ) (σE : ℤ × ℤ) (A : (Fin x.U.card → Bool) → ℕ) :
    (NfinNu b (nuPot x C b) (numsG x C b x.μ') F A σE : ℤ) =
      ∑ o ∈ (outerSetG x C b).filter (KeptG x C b F σE), (Qo o).ZA A :=
  main_half_vertC hH hb (vertHyp_of_K hV) (lenHypC_of_K hH hV) F σE A

/-- **`G.EncBijectionGM`** from the vertex part with the assembly bounds of its encoding for kept
vertex data (`VertHypK`). -/
theorem encBijectionGM_of_vertK
    (hVert : ∀ (B C : ℕ) (x : RedInput), x.Hyp B C → NF.Defined x →
      ∀ (b : ExtBranch (keyData x C)) (hb : b ∈ extBranches (keyData x C) (params x)), VertHypK x C b hb) :
    EncBijectionGM := by
  intro B C x hH hND b hb
  have hA := hVert B C x hH hND b hb
  refine ⟨fun F σE A => ⟨?_, fun o _ => za_nonneg o A⟩, fun S hS σE => ?_⟩
  · exact main_half_vertK hH hb hA F σE A
  · exact trial_half_of_len hH hb hS (trLen hH hb hS) σE

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.lenHypC_of_asm_K
#print axioms PaperII.Batch8.G.BijG.encBijectionGM_of_vertK
