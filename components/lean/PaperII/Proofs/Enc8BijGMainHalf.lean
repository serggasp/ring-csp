import PaperII.Proofs.Enc8BijGMainAdm
import PaperII.Proofs.Enc8BijGLHS

/-! `enc:bijection` (Part G): **the main half from an encoding, and `G.EncBijectionGM` from the
two halves.** An encoding of the valid final terms of a class and case into pairs `(𝔛, t)` of a
candidate of bounded format and a locally valid term of `ℒ_{𝔟,F,𝔛}` whose record lies in `𝓡_𝔟`,
that meets `AdmRest`, has kept outer data and output `a_U(𝔣)`, and is injective and onto the
pairs `TRG`, gives the first half of `enc:bijection` (admissibility by `admM_of`). With the trial
half (`trial_half_of_len`) this gives `G.EncBijectionGM`. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

variable (x C) in
/-- **An encoding of the valid final terms of the class `F` and the case `σE`** with the
properties of the proof of `enc:bijection` (Part G). -/
def MainEnc (b : ExtBranch (keyData x C)) (F : ℕ) (σE : ℤ × ℤ)
    (enc : FinalTerm x C b → Σ X : Expo.Cand (nPV x C b), (Lsys b (rowsOf (P := params x) b) X).Term) :
    Prop :=
  (∀ τ ∈ SL b (nuPot x C b) (numsG x C b x.μ') F σE,
    (enc τ).1 ∈ candSetG x C b ∧
    (Lsys b (rowsOf (P := params x) b) (enc τ).1).Valid (enc τ).2 ∧
    recOf (coresM (enc τ).2) ∈ recs (P := params x) b ∧
    AdmRest x C b (rowsOf (P := params x) b) (enc τ).1 (numsG x C b x.μ') (enc τ).2 ∧
    KeptG x C b F σE ⟨(enc τ).1, (Lsys b (rowsOf (P := params x) b) (enc τ).1).outer (enc τ).2⟩ ∧
    aUG x C b τ.r τ.f = (Lsys b (rowsOf (P := params x) b) (enc τ).1).out (enc τ).2) ∧
  Set.InjOn enc (SL b (nuPot x C b) (numsG x C b x.μ') F σE) ∧
  ∀ p ∈ TRG b F σE, ∃ τ ∈ SL b (nuPot x C b) (numsG x C b x.μ') F σE, enc τ = p

/-- **The first half of `enc:bijection` from an encoding.** -/
theorem main_half_of {b : ExtBranch (keyData x C)} {F : ℕ} {σE : ℤ × ℤ}
    {enc : FinalTerm x C b → Σ X : Expo.Cand (nPV x C b), (Lsys b (rowsOf (P := params x) b) X).Term}
    (h : MainEnc x C b F σE enc) (A : (Fin x.U.card → Bool) → ℕ) :
    (NfinNu b (nuPot x C b) (numsG x C b x.μ') F A σE : ℤ) =
      ∑ o ∈ (outerSetG x C b).filter (KeptG x C b F σE), (Qo o).ZA A := by
  obtain ⟨hE, hI, hS⟩ := h
  refine lhs_main b F σE A enc ⟨fun τ hτ => ?_, hI, fun p hp => ?_⟩ fun τ hτ => ?_
  · obtain ⟨hX, hv, hr, hR, hk, -⟩ := hE τ hτ
    simp only [TRG, coe_sigma, Set.mem_sigma_iff, mem_coe, coe_filter, mem_univ, true_and,
      Set.mem_setOf_eq]
    exact ⟨hX, hv, admM_of hv hr hR, hk⟩
  · obtain ⟨τ, hτ, e⟩ := hS p hp
    exact ⟨τ, hτ, e⟩
  · rw [(hE τ hτ).2.2.2.2.2]

/-- **`G.EncBijectionGM` from the two halves**: an encoding with `MainEnc` for every class and
case, and the length bounds `TrLen` of the trial encodings. -/
theorem encBijectionGM_of
    (hMain : ∀ (B C : ℕ) (x : RedInput), x.Hyp B C → NF.Defined x →
      ∀ b ∈ extBranches (keyData x C) (params x), ∀ (F : ℕ) (σE : ℤ × ℤ),
        ∃ enc, MainEnc x C b F σE enc)
    (hTr : ∀ (B C : ℕ) (x : RedInput), x.Hyp B C → NF.Defined x →
      ∀ (b : ExtBranch (keyData x C)) (hb : b ∈ extBranches (keyData x C) (params x)),
        ∀ S : List (Row (keyData x C)), RowHyp (P := params x) b S → TrLen x C b S hb) :
    EncBijectionGM := by
  intro B C x hH hND b hb
  refine ⟨fun F σE A => ⟨?_, fun o _ => za_nonneg o A⟩, fun S hS σE => ?_⟩
  · obtain ⟨enc, h⟩ := hMain B C x hH hND b hb F σE
    exact main_half_of h A
  · exact trial_half_of_len hH hb hS (hTr B C x hH hND b hb S hS) σE

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.main_half_of
#print axioms PaperII.Batch8.G.BijG.encBijectionGM_of
