import PaperII.Proofs.Enc8BijGTrDec
import PaperII.Proofs.Enc8BijGLHS

/-! `enc:bijection` (Part G): **the trial bijection.** The encoding maps the valid trial terms of a
case bijectively onto the locally valid trial system terms with kept outer data, provided the
encodings have admissible outer data (`TrAdm`); with it, the second half of `enc:bijection`
follows from `lhs_tr_main`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}

/-- The kept trial outer indices of an encoding are those of its caps, marks and case. -/
lemma keptTr_encT_iff (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    (hS : RowHyp (P := params x) b S) {τ : TrialTerm (keyData x C) (params x) S} (hc : CondD b τ)
    (σE : ℤ × ℤ) :
    KeptTr x C b S σE ((Ltr b S).outer (encT b hb τ)) ↔
      (∑ k, (τ.Y k).card ≤ Hb (P := params x) b + S.length ∧
        ∑ p ∈ τ.Req.attach, ((τ.req p.1 p.2).codes.map Codes.Code.ρ).sum ≤ (numsG x C b 0).Rpf ∧
        τ.M.card = (params x).kstar) ∧ τ.case = σE := by
  obtain ⟨h4, h5, h8, hcase⟩ := totals_encT hH hb hS hc
  unfold KeptTr
  simp only at h4 h5 h8 hcase ⊢
  rw [hcase]
  constructor
  · rintro ⟨a1, a2, a3, a4, a5⟩
    rw [h8] at a1; rw [h5, ← Nat.cast_sum] at a2; rw [h4] at a3
    exact ⟨⟨by exact_mod_cast a1, by exact_mod_cast a2, by exact_mod_cast a3⟩,
      Prod.ext a5.symm a4.symm⟩
  · rintro ⟨⟨a1, a2, a3⟩, a4⟩
    rw [← a4]
    exact ⟨by rw [h8]; exact_mod_cast a1, by rw [h5, ← Nat.cast_sum]; exact_mod_cast a2,
      by rw [h4]; exact_mod_cast a3, rfl, rfl⟩

variable (x C b S) in
/-- The encodings of the valid trial terms have admissible outer data. -/
def TrAdm (hb : b ∈ extBranches (keyData x C) (params x)) : Prop :=
  ∀ τ : TrialTerm (keyData x C) (params x) S, τ.Cond b S (numsG x C b 0).Rpf → τ.Valid b →
    (Ltr b S).outer (encT b hb τ) ∈ admSetT x C b S

/-- **The trial bijection.** -/
theorem trial_bijOn (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    (hS : RowHyp (P := params x) b S) (hadm : TrAdm x C b S hb) (σE : ℤ × ℤ) :
    Set.BijOn (encT b hb) (SLT b S (numsG x C b 0).Rpf σE) ↑(TRT b S σE) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro τ ⟨hc, hv, hcase⟩
    simp only [TRT, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    refine ⟨validT_encT hH hb hc hv, hadm τ hc hv, ?_⟩
    rw [keptTr_encT_iff hH hb hS (condD_of hc)]
    exact ⟨⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2, hc.2.1⟩, hcase⟩
  · rintro τ ⟨hc, -, -⟩ τ' ⟨hc', -, -⟩ e
    exact encT_inj hH hb hS (condD_of hc) (condD_of hc') e
  · intro t ht
    simp only [TRT, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht
    obtain ⟨hv, -, hk⟩ := ht
    have e := encT_decT hH hb hS hv
    have hd := condD_decT hH hS hv
    rw [← e, keptTr_encT_iff hH hb hS hd] at hk
    obtain ⟨⟨k1, k2, k3⟩, k4⟩ := hk
    refine ⟨decT t, ⟨⟨recs_decT hv, k3, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, k1, k2⟩,
      valid_decT hH hS hv, k4⟩, e⟩

/-- **The second half of `enc:bijection`**, given admissibility of the encodings. -/
theorem trial_half (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    (hS : RowHyp (P := params x) b S) (hadm : TrAdm x C b S hb) (σE : ℤ × ℤ) :
    (Ntr (P := params x) b S (numsG x C b 0).Rpf σE : ℤ) =
      ∑ o ∈ (admSetT x C b S).filter (KeptTr x C b S σE), Z0 (Qtr o) :=
  lhs_tr_main b S σE (encT b hb) (trial_bijOn hH hb hS hadm σE)

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.trial_half
