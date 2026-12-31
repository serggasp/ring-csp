import PaperII.Proofs.Enc8BijGMainLenAsmA

/-! `enc:bijection` (Part G): **the main bijection with the assembly bounds on encoded terms.**
`main_bijOn` uses the length of the assembly kind and the assembly weight (`LenHyp`) only for the
encoded terms, whose candidates are of bounded format; `LenHypC` asks for them only for candidates of
bounded format (`main_bijOnC`). By the onto part of the vertex encoding, every locally valid kept
term with record in `𝓡_𝔟` and a candidate of bounded format is the trial encoding together with
the vertex part `(encV d).2` of a valid vertex datum `d`, and the assembly kind of a term reads only
its vertex part (`asm_len_le`, `asm_wt_le`). So `LenHypC` follows from the bounds `asmLen ≤ lTm 4`
and `asmWt ≤ 4𝔡 m_tot` on the vertex parts `(encV d).2` of the valid vertex data
(`lenHypC_of_asm`). `VertHypA` is `VertHyp` with these bounds for its encoding, and
`G.EncBijectionGM` follows from it (`encBijectionGM_of_vertA`), without `LenHyp`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)}

variable (x C b) in
/-- **The length of the assembly kind and the assembly weight** of the locally valid kept terms of
`ℒ_{𝔟,F,𝔛}` whose record lies in `𝓡_𝔟`, for candidates `𝔛` of bounded format. -/
def LenHypC : Prop :=
  ∀ (F : ℕ) (σE : ℤ × ℤ) (X : Expo.Cand (nPV x C b)), X ∈ candSetG x C b →
    ∀ t : (Lsys b (rowsOf (P := params x) b) X).Term,
    (Lsys b (rowsOf (P := params x) b) X).Valid t → recOf (coresM t) ∈ recs (P := params x) b →
    KeptG x C b F σE ⟨X, (Lsys b (rowsOf (P := params x) b) X).outer t⟩ →
    ∑ γ ∈ univ.filter (fun γ : (Lsys b (rowsOf (P := params x) b) X).Chan => kindT γ.1.2.2 = 4),
        ((Lsys b (rowsOf (P := params x) b) X).outer t).len γ ≤ lTm x C b (numsG x C b x.μ') 4 ∧
    ∑ γ : (Lsys b (rowsOf (P := params x) b) X).Chan,
        awG x γ.1.2.2 * ((Lsys b (rowsOf (P := params x) b) X).outer t).cnt γ ≤
      4 * ddG x * mTot (keyData x C) (params x)

/-- **The main bijection** (as `main_bijOn`, with the length hypothesis `LenHypC` only for
candidates of bounded format): the encoding maps the valid final terms of the class `F` and the case
`(σ, E)` bijectively onto the pairs `TRG` of the right side, carrying `a_U(𝔣)` to the output. -/
theorem main_bijOnC (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    {encV : VertD x C b → Expo.Cand (nPV x C b) × VP b}
    (hE : ∀ d, VCond d → VValid d →
      (encV d).1 ∈ candSetG x C b ∧ (encV d).1.E (params x).Be (DG x C) ∧
      (∀ τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b), τ'.r = d.r →
        VOk (encV d).1 (asmM (S := rowsOf (P := params x) b) (encV d).1 (encT b hb τ') (encV d).2)) ∧
      vTot (encV d).2 0 = tgrade d ∧ vTot (encV d).2 1 = texp d ∧ vTot (encV d).2 2 = tneg d ∧
      vTot (encV d).2 3 = (CopyData.Fcount d.f d.T : ℤ) - (encV d).1.Fext (DG x C) ∧
      ∀ u, aUG x C b d.r d.f u = decide ((encV d).2.2.2 u = .lt))
    (hI : ∀ d d', VCond d → VValid d → VCond d' → VValid d' → d.r = d'.r → encV d = encV d' → d = d')
    (hO : ∀ r ∈ recs (P := params x) b, ∀ X ∈ candSetG x C b, X.E (params x).Be (DG x C) →
      ∀ vp : VP b, ∀ τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b), τ'.r = r →
        VOk X (asmM (S := rowsOf (P := params x) b) X (encT b hb τ') vp) →
        ∃ d, d.r = r ∧ VCond d ∧ VValid d ∧ encV d = (X, vp))
    (hLen : LenHypC x C b) (F : ℕ) (σE : ℤ × ℤ) :
    Set.BijOn (encF hb encV) (SL b (nuPot x C b) (numsG x C b x.μ') F σE) ↑(TRG b F σE) ∧
      ∀ τ ∈ SL b (nuPot x C b) (numsG x C b x.μ') F σE,
        aUG x C b τ.r τ.f = (Lsys b (rowsOf (P := params x) b) (encF hb encV τ).1).out (encF hb encV τ).2 := by
  have hS := rowHyp_rowsOf hH hb
  -- the data of an encoded valid final term
  have key : ∀ τ ∈ SL b (nuPot x C b) (numsG x C b x.μ') F σE,
      CondD b (trOfF τ) ∧ (trOfF τ).Valid b ∧ VCond (vertOf τ) ∧ VValid (vertOf τ) := by
    rintro τ ⟨hc, hv, -⟩
    exact ⟨condD_trOfF hc, valid_trOfF hc hv, vCond_vertOf hc, vValid_vertOf hv rfl⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · -- maps to
    intro τ hτ
    obtain ⟨hcd, hvt, hvc, hvv⟩ := key τ hτ
    obtain ⟨hc, -, hcase⟩ := hτ
    obtain ⟨hX, hXE, hVOk, h0, h1, h2, h3, -⟩ := hE _ hvc hvv
    have hvalid : (Lsys b (rowsOf (P := params x) b) (encF hb encV τ).1).Valid (encF hb encV τ).2 := by
      rw [validM_iff_tr]
      refine ⟨?_, hVOk _ rfl⟩
      rw [show toTr (encF hb encV τ).2 = encT b hb (trOfF τ) from toTr_asmM _ _]
      exact validT_encT' hH hb hc.1 hcd hvt
    have hK : KeptG x C b F σE ⟨(encF hb encV τ).1,
        (Lsys b (rowsOf (P := params x) b) (encF hb encV τ).1).outer (encF hb encV τ).2⟩ := by
      refine (keptG_asm_iff hH hb hcd (vertOf τ) h0 h1 h2 h3 F σE).2
        ⟨hXE, hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2,
          hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.1, ?_⟩
      have e : mkF (vertOf τ) (trOfF τ) = τ := final_ext rfl (trOfF_mkF _ rfl)
      rw [e]; exact hcase
    have hr : recOf (coresM (encF hb encV τ).2) ∈ recs (P := params x) b := hc.1
    obtain ⟨hL, hW⟩ := hLen F σE _ hX _ hvalid hr hK
    simp only [TRG, coe_sigma, Set.mem_sigma_iff, mem_coe, coe_filter, mem_univ, true_and,
      Set.mem_setOf_eq]
    exact ⟨hX, hvalid, admM_of_kept3 hH hb hvalid hr hK hL hW, hK⟩
  · -- injective
    intro τ hτ τ' hτ' e
    obtain ⟨hcd, -, hvc, hvv⟩ := key τ hτ
    obtain ⟨hcd', -, hvc', hvv'⟩ := key τ' hτ'
    have hX := congrArg Sigma.fst e
    have e1 := congrArg (fun p : (Σ X : Expo.Cand (nPV x C b),
      (Lsys b (rowsOf (P := params x) b) X).Term) => toTr p.2) e
    have e2 := congrArg (fun p : (Σ X : Expo.Cand (nPV x C b),
      (Lsys b (rowsOf (P := params x) b) X).Term) => vpOf p.2) e
    simp only [encF, toTr_asmM, vpOf_asmM] at hX e1 e2
    have htr : trOfF τ = trOfF τ' := encT_inj hH hb hS hcd hcd' e1
    have hr : (vertOf τ).r = (vertOf τ').r := congrArg TrialTerm.r htr
    have hv : vertOf τ = vertOf τ' := hI _ _ hvc hvv hvc' hvv' hr (Prod.ext hX e2)
    exact final_ext hv htr
  · -- onto
    rintro ⟨X, t⟩ hp
    simp only [TRG, coe_sigma, Set.mem_sigma_iff, mem_coe, coe_filter, mem_univ, true_and,
      Set.mem_setOf_eq] at hp
    obtain ⟨hX, hvalid, -, hK⟩ := hp
    obtain ⟨hv0, hVOk⟩ := (validM_iff_tr t).1 hvalid
    set τ' := decT (toTr t)
    have hen : encT b hb τ' = toTr t := encT_decT hH hb hS hv0
    have hcd : CondD b τ' := condD_decT hH hS hv0
    have hvt : τ'.Valid b := valid_decT hH hS hv0
    have hrec : τ'.r ∈ recs (P := params x) b := recs_decT hv0
    have ht : t = asmM X (encT b hb τ') (vpOf t) := by rw [hen, asmM_eta]
    have hXE : X.E (params x).Be (DG x C) := hK.1
    rw [ht] at hVOk hK
    obtain ⟨d, hdr, hvc, hvv, hd⟩ := hO _ hrec X hX hXE (vpOf t) τ' rfl hVOk
    obtain ⟨-, -, -, h0, h1, h2, h3, -⟩ := hE d hvc hvv
    rw [hd] at h0 h1 h2 h3
    simp only at h0 h1 h2 h3
    obtain ⟨-, k1, k2, k3, k4, k5, k6⟩ := (keptG_asm_iff hH hb hcd d h0 h1 h2 h3 F σE).1 hK
    have hrr : d.r = τ'.r := hdr
    refine ⟨mkF d τ', ⟨?_, ?_, k6⟩, ?_⟩
    · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hvc
      obtain ⟨-, -, d3, d4, d5, -⟩ := hcd
      refine ⟨c1, c2, c3, c4, c5, k5, k4, d3, d4, c6, ?_, k1, k2, k3⟩
      intro p h
      obtain ⟨obs, bits, hr, hl, hlen, hval⟩ := d5 p h
      refine ⟨obs, bits, hr, ?_, hlen, hval⟩
      change LocCons b d.r p obs
      rw [hrr]; exact hl
    · exact ⟨hvv.1, hvv.2, validNu_tests hvt d hrr⟩
    · show encF hb encV (mkF d τ') = ⟨X, t⟩
      unfold encF
      rw [vertOf_mkF, trOfF_mkF d hrr, hd]
      simp only
      rw [← ht]
  · -- output
    intro τ hτ
    obtain ⟨-, -, hvc, hvv⟩ := key τ hτ
    obtain ⟨-, -, -, -, -, -, -, hU⟩ := hE _ hvc hvv
    funext u
    refine (hU u).trans ?_
    first | rfl | exact decide_eq_decide.2 Iff.rfl

/-- **The assembly bounds of encoded terms give `LenHypC`.** If the vertex parts `(encV d).2` of
the valid vertex data have assembly length at most `lTm 4` and assembly weight at most `4𝔡 m_tot`,
then so do all locally valid kept terms with record in `𝓡_𝔟` and a candidate of bounded format, as
they are encoded terms (the onto part `hO`). -/
theorem lenHypC_of_asm (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    {encV : VertD x C b → Expo.Cand (nPV x C b) × VP b}
    (hO : ∀ r ∈ recs (P := params x) b, ∀ X ∈ candSetG x C b, X.E (params x).Be (DG x C) →
      ∀ vp : VP b, ∀ τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b), τ'.r = r →
        VOk X (asmM (S := rowsOf (P := params x) b) X (encT b hb τ') vp) →
        ∃ d, d.r = r ∧ VCond d ∧ VValid d ∧ encV d = (X, vp))
    (hA : ∀ d, VCond d → VValid d →
      asmWt b (encV d).2 ≤ 4 * ddG x * mTot (keyData x C) (params x) ∧
      asmLen b (encV d).2 ≤ lTm x C b (numsG x C b x.μ') 4) :
    LenHypC x C b := by
  intro F σE X hX t hvalid _ hK
  have hS := rowHyp_rowsOf hH hb
  obtain ⟨hv0, hVOk⟩ := (validM_iff_tr t).1 hvalid
  have hen : encT b hb (decT (toTr t)) = toTr t := encT_decT hH hb hS hv0
  have hrec : (decT (toTr t)).r ∈ recs (P := params x) b := recs_decT hv0
  have ht : t = asmM X (encT b hb (decT (toTr t))) (vpOf t) := by rw [hen, asmM_eta]
  have hXE : X.E (params x).Be (DG x C) := hK.1
  rw [ht] at hVOk
  obtain ⟨d, -, hvc, hvv, hd⟩ := hO _ hrec X hX hXE (vpOf t) _ rfl hVOk
  have hvp : (encV d).2 = vpOf t := congrArg Prod.snd hd
  obtain ⟨hw, hl⟩ := hA d hvc hvv
  rw [hvp] at hw hl
  exact ⟨(asm_len_le t).trans hl, (asm_wt_le t).trans hw⟩

/-- **The first half of `enc:bijection`** from the vertex part and `LenHypC`. -/
theorem main_half_vertC (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    (hV : VertHyp x C b hb) (hLen : LenHypC x C b) (F : ℕ) (σE : ℤ × ℤ) (A : (Fin x.U.card → Bool) → ℕ) :
    (NfinNu b (nuPot x C b) (numsG x C b x.μ') F A σE : ℤ) =
      ∑ o ∈ (outerSetG x C b).filter (KeptG x C b F σE), (Qo o).ZA A := by
  obtain ⟨encV, hE, hI, hO⟩ := hV
  obtain ⟨hbij, hout⟩ := main_bijOnC hH hb hE hI hO hLen F σE
  exact lhs_main b F σE A (encF hb encV) hbij fun τ hτ => by rw [hout τ hτ]

variable (x C b) in
/-- **The vertex part of `enc:bijection` with the assembly bounds**: `VertHyp`, and the vertex parts
of the encodings of valid vertex data have assembly weight `Σ_z 2^{k_z} ≤ 4𝔡 m_tot` and assembly
length (total length of the node words sent) at most `lTm 4`. -/
def VertHypA (hb : b ∈ extBranches (keyData x C) (params x)) : Prop :=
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
    (∀ d, VCond d → VValid d →
      asmWt b (encV d).2 ≤ 4 * ddG x * mTot (keyData x C) (params x) ∧
      asmLen b (encV d).2 ≤ lTm x C b (numsG x C b x.μ') 4)

lemma vertHyp_of_A {hb : b ∈ extBranches (keyData x C) (params x)} (h : VertHypA x C b hb) :
    VertHyp x C b hb := by
  obtain ⟨encV, hE, hI, hO, -⟩ := h
  exact ⟨encV, hE, hI, hO⟩

lemma lenHypC_of_A (hH : x.Hyp B C) {hb : b ∈ extBranches (keyData x C) (params x)}
    (h : VertHypA x C b hb) : LenHypC x C b := by
  obtain ⟨encV, -, -, hO, hA⟩ := h
  exact lenHypC_of_asm hH hb hO hA

/-- **`G.EncBijectionGM`** from the vertex part with the assembly bounds of its encoding
(`VertHypA`); no hypothesis on arbitrary locally valid terms is needed. -/
theorem encBijectionGM_of_vertA
    (hVert : ∀ (B C : ℕ) (x : RedInput), x.Hyp B C → NF.Defined x →
      ∀ (b : ExtBranch (keyData x C)) (hb : b ∈ extBranches (keyData x C) (params x)), VertHypA x C b hb) :
    EncBijectionGM := by
  intro B C x hH hND b hb
  have hA := hVert B C x hH hND b hb
  refine ⟨fun F σE A => ⟨?_, fun o _ => za_nonneg o A⟩, fun S hS σE => ?_⟩
  · exact main_half_vertC hH hb (vertHyp_of_A hA) (lenHypC_of_A hH hA) F σE A
  · exact trial_half_of_len hH hb hS (trLen hH hb hS) σE

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.main_bijOnC
#print axioms PaperII.Batch8.G.BijG.lenHypC_of_asm
#print axioms PaperII.Batch8.G.BijG.main_half_vertC
#print axioms PaperII.Batch8.G.BijG.encBijectionGM_of_vertA
