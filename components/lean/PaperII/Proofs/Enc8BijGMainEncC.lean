import PaperII.Proofs.Enc8BijGMainEncB
import PaperII.Proofs.Enc8BijGMainLenAdm
import PaperII.Proofs.Enc8BijGTrLenE

/-! `enc:bijection` (Part G): **the main bijection from the vertex part.** The encoding of a valid
final term `τ` of the class `F` and the case `(σ, E)` is the pair of the candidate `𝔛(𝔣,T)` and the
term of `ℒ_{𝔟,F,𝔛}` whose trial term is the trial encoding of the trial term of `τ` and whose
vertex part encodes the vertex datum `(𝔯, 𝔣, T, tree codes)` of `τ`. The vertex part is the
content of `enc:tree-part` (i), (ii) over `V^pot(𝔟)` with (G0), (C1)-(C7) and the count `F_loc`; it
enters as the hypothesis `VertHyp` (an encoding of the valid vertex data into candidates of
bounded format passing (E) and vertex parts passing the vertex checks, with the totals of the
tree codes and of the local free counts and the output `a_U(𝔣)`, injective for a fixed record and
onto the vertex parts passing the vertex checks). The length of the assembly kind and the
assembly weight enter as `LenHyp`. Everything else (the trial part: records, array fields,
instruction lists, rows, marks, transcripts and codes; the kept indices; admissibility) is proved
here, and the first half of `enc:bijection` follows (`main_half_vert`), and with the trial half
`G.EncBijectionGM` (`encBijectionGM_of_vert`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)}

/-! ### Kept outer indices of encoded terms -/

lemma trTot_low {S : List (Row (keyData x C))} (t0 : (Ltr b S).Term) (i : Fin 11) (hi : (i : ℕ) < 4) :
    ∑ g, ((Ltr b S).outer t0).sub g i = 0 := by
  rw [subtotT]
  have h1 : ∀ Y : Row (keyData x C), rowAdd Y i = 0 := by
    intro Y; unfold rowAdd; split <;> first | rfl | omega
  have h2 : ∀ pv : PosV x C, posAdd pv i = 0 := by
    intro pv; simp only [posAdd]; split <;> first | rfl | omega
  exact (congrArg₂ (· + ·) (Finset.sum_eq_zero fun ς _ => h1 _)
    (Finset.sum_eq_zero fun q _ => h2 _)).trans (add_zero 0)

/-- **The kept outer indices of an encoded term.** -/
theorem keptG_asm_iff (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    {τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b)} (hc : CondD b τ')
    (d : VertD x C b) {X : Expo.Cand (nPV x C b)} {vp : VP b}
    (h0 : vTot vp 0 = tgrade d) (h1 : vTot vp 1 = texp d) (h2 : vTot vp 2 = tneg d)
    (h3 : vTot vp 3 = (CopyData.Fcount d.f d.T : ℤ) - X.Fext (DG x C)) (F : ℕ) (σE : ℤ × ℤ) :
    KeptG x C b F σE ⟨X, (Lsys b (rowsOf (P := params x) b) X).outer (asmM X (encT b hb τ') vp)⟩ ↔
      X.E (params x).Be (DG x C) ∧ tgrade d ≤ (numsG x C b x.μ').Rtr ∧
      ∑ k, (τ'.Y k).card ≤ (numsG x C b x.μ').Ymax ∧
      ∑ p ∈ τ'.Req.attach, ((τ'.req p.1 p.2).codes.map Codes.Code.ρ).sum ≤ (numsG x C b x.μ').Rpf ∧
      τ'.M.card < (params x).kstar ∧ CopyData.Fcount d.f d.T = F ∧ (mkF d τ').case = σE := by
  have hS := rowHyp_rowsOf hH hb
  obtain ⟨t4, t5, t8, hcase⟩ := totals_encT hH hb hS hc
  simp only at t4 t5 t8 hcase
  set t0 := encT b hb τ'
  set o : OuterIdxG x C b := ⟨X, (Lsys b (rowsOf (P := params x) b) X).outer (asmM X t0 vp)⟩
  have hT : ∀ i, subTotG o i = vTot vp i + ∑ g, ((Ltr b (rowsOf (P := params x) b)).outer t0).sub g i := by
    intro i
    show ∑ g, ((Lsys b (rowsOf (P := params x) b) X).outer (asmM X t0 vp)).sub g i = _
    rw [subtot_split, toTr_asmM]
    rfl
  have hlow : ∀ i : Fin 11, (i : ℕ) < 4 → subTotG o i = vTot vp i := by
    intro i hi; rw [hT, trTot_low t0 i hi, add_zero]
  have hhigh : ∀ i : Fin 11, 4 ≤ (i : ℕ) →
      subTotG o i = ∑ g, ((Ltr b (rowsOf (P := params x) b)).outer t0).sub g i := by
    intro i hi; rw [hT, vTot_high vp i hi, zero_add]
  have e0 := hlow 0 (by decide)
  have e1 := hlow 1 (by decide)
  have e2 := hlow 2 (by decide)
  have e3 := hlow 3 (by decide)
  have e4 : subTotG o 4 = _ := (hhigh 4 (by decide)).trans t4
  have e5 : subTotG o 5 = _ := (hhigh 5 (by decide)).trans t5
  have e6 := hhigh 6 (by decide)
  have e7 := hhigh 7 (by decide)
  have e8 : subTotG o 8 = _ := (hhigh 8 (by decide)).trans t8
  have e9 := hhigh 9 (by decide)
  rw [h0] at e0; rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
  rw [t8] at hcase
  rw [case_mkF, hcase]
  unfold KeptG
  change _ ∧ subTotG o 0 ≤ _ ∧ subTotG o 8 ≤ _ ∧ subTotG o 5 ≤ _ ∧ subTotG o 4 < _ ∧
    σE.2 = subTotG o 1 + subTotG o 6 - subTotG o 9 ∧
    σE.1 = sgnPar (subTotG o 4 + subTotG o 8 + subTotG o 2 + subTotG o 7) ∧
    subTotG o 3 = (F : ℤ) - X.Fext (DG x C) ↔ _
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  have hsg : ∀ T7 : ℤ, (-1 : ℤ) ^ τ'.M.card * (-1) ^ tneg d * sgnPar (∑ k, ((τ'.Y k).card : ℤ) + T7) =
      sgnPar ((τ'.M.card : ℤ) + ∑ k, ((τ'.Y k).card : ℤ) + (tneg d : ℤ) + T7) := by
    intro T7
    rw [neg_one_pow_sgnPar, neg_one_pow_sgnPar, ← sgnPar_add, ← sgnPar_add]
    congr 1; ring
  rw [hsg]
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    refine ⟨a1, by exact_mod_cast a2, by exact_mod_cast a3, by exact_mod_cast a4, by exact_mod_cast a5,
      ?_, ?_⟩
    · have : (CopyData.Fcount d.f d.T : ℤ) = F := by linarith
      exact_mod_cast this
    · refine Prod.ext ?_ ?_
      · exact a7.symm
      · simp only; rw [a6]; exact (add_sub_assoc _ _ _).symm
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7⟩
    subst a7 a6
    refine ⟨a1, by exact_mod_cast a2, by exact_mod_cast a3, by exact_mod_cast a4, by exact_mod_cast a5,
      ?_, rfl, rfl⟩
    simp only
    exact (add_sub_assoc _ _ _).symm

/-! ### The hypotheses -/

variable (x C b) in
/-- **The vertex part of `enc:bijection`** (`enc:tree-part` (i), (ii) over `V^pot(𝔟)`, with (G0),
(C1)-(C7), `enc:fcount` and (C4)): an encoding `encV` of vertex data into a candidate and a vertex
part such that (soundness) for a vertex datum meeting the conditions and valid, the candidate is
of bounded format and passes (E), the vertex checks hold with the trial encoding of every trial
term of the same record, the totals of the vertex part are the total grade, exponent and number
of negative signs of the tree codes and `F(𝔣,T) - F_ext(𝔛)`, and the relations of the test cells
give `a_U(𝔣)`; (injectivity) it is injective on such data of one record; (onto) every vertex part
passing the vertex checks for a record of `𝓡_𝔟` and a candidate of bounded format passing (E) is
the encoding of such a datum of that record. -/
def VertHyp (hb : b ∈ extBranches (keyData x C) (params x)) : Prop :=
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
        ∃ d, d.r = r ∧ VCond d ∧ VValid d ∧ encV d = (X, vp))

variable (x C b) in
/-- **The length of the assembly kind and the assembly weight** of the locally valid
kept terms of `ℒ_{𝔟,F,𝔛}` whose record lies in `𝓡_𝔟`. -/
def LenHyp : Prop :=
  ∀ (F : ℕ) (σE : ℤ × ℤ) (X : Expo.Cand (nPV x C b)) (t : (Lsys b (rowsOf (P := params x) b) X).Term),
    (Lsys b (rowsOf (P := params x) b) X).Valid t → recOf (coresM t) ∈ recs (P := params x) b →
    KeptG x C b F σE ⟨X, (Lsys b (rowsOf (P := params x) b) X).outer t⟩ →
    ∑ γ ∈ univ.filter (fun γ : (Lsys b (rowsOf (P := params x) b) X).Chan => kindT γ.1.2.2 = 4),
        ((Lsys b (rowsOf (P := params x) b) X).outer t).len γ ≤ lTm x C b (numsG x C b x.μ') 4 ∧
    ∑ γ : (Lsys b (rowsOf (P := params x) b) X).Chan,
        awG x γ.1.2.2 * ((Lsys b (rowsOf (P := params x) b) X).outer t).cnt γ ≤
      4 * ddG x * mTot (keyData x C) (params x)

/-! ### The encoding -/

/-- **The encoding of a final term** (for an encoding `encV` of vertex data). -/
def encF (hb : b ∈ extBranches (keyData x C) (params x))
    (encV : VertD x C b → Expo.Cand (nPV x C b) × VP b) (τ : FinalTerm x C b) :
    Σ X : Expo.Cand (nPV x C b), (Lsys b (rowsOf (P := params x) b) X).Term :=
  ⟨(encV (vertOf τ)).1, asmM (encV (vertOf τ)).1 (encT b hb (trOfF τ)) (encV (vertOf τ)).2⟩

lemma vCond_vertOf {nm : Nums} {F : ℕ} {τ : FinalTerm x C b} (hc : τ.Cond nm F) : VCond (vertOf τ) :=
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1⟩

lemma vValid_vertOf {ν : NamingG x C b} {τ : FinalTerm x C b} (hv : τ.ValidNu ν) (hν : ν = nuPot x C b) :
    VValid (vertOf τ) := by
  subst hν; exact ⟨hv.1, hv.2.1⟩

/-- **The main bijection**: the encoding maps the valid final terms of the class `F` and the case
`(σ, E)` bijectively onto the pairs `TRG` of the right side, carrying `a_U(𝔣)` to the output. -/
theorem main_bijOn (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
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
    (hLen : LenHyp x C b) (F : ℕ) (σE : ℤ × ℤ) :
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
    obtain ⟨hL, hW⟩ := hLen F σE _ _ hvalid hr hK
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

/-- **The first half of `enc:bijection`** from the vertex part and the length of the assembly kind
with the assembly weight. -/
theorem main_half_vert (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    (hV : VertHyp x C b hb) (hLen : LenHyp x C b) (F : ℕ) (σE : ℤ × ℤ) (A : (Fin x.U.card → Bool) → ℕ) :
    (NfinNu b (nuPot x C b) (numsG x C b x.μ') F A σE : ℤ) =
      ∑ o ∈ (outerSetG x C b).filter (KeptG x C b F σE), (Qo o).ZA A := by
  obtain ⟨encV, hE, hI, hO⟩ := hV
  obtain ⟨hbij, hout⟩ := main_bijOn hH hb hE hI hO hLen F σE
  exact lhs_main b F σE A (encF hb encV) hbij fun τ hτ => by rw [hout τ hτ]

/-- **`G.EncBijectionGM`** from the vertex part (`VertHyp`), the length of the assembly kind with
the assembly weight (`LenHyp`); the trial half is `trial_half_of_len` with `trLen`. -/
theorem encBijectionGM_of_vert
    (hVert : ∀ (B C : ℕ) (x : RedInput), x.Hyp B C → NF.Defined x →
      ∀ (b : ExtBranch (keyData x C)) (hb : b ∈ extBranches (keyData x C) (params x)), VertHyp x C b hb)
    (hLen : ∀ (B C : ℕ) (x : RedInput), x.Hyp B C → NF.Defined x →
      ∀ b ∈ extBranches (keyData x C) (params x), LenHyp x C b) :
    EncBijectionGM := by
  intro B C x hH hND b hb
  refine ⟨fun F σE A => ⟨?_, fun o _ => za_nonneg o A⟩, fun S hS σE => ?_⟩
  · exact main_half_vert hH hb (hVert B C x hH hND b hb) (hLen B C x hH hND b hb) F σE A
  · exact trial_half_of_len hH hb hS (trLen hH hb hS) σE

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.keptG_asm_iff
#print axioms PaperII.Batch8.G.BijG.main_bijOn
#print axioms PaperII.Batch8.G.BijG.main_half_vert
#print axioms PaperII.Batch8.G.BijG.encBijectionGM_of_vert
