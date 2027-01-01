/-
Paper II, Appendix A, Part G, `enc:final-sum` (support): the expanded sum of step (6) is the sum
over the valid final terms of their coefficients times `A(a_U(𝔣))`; grouped by case, it is
`Σ_{(σ,E)} σ2^{-E}N_{σ,E}(A)`.
-/
import PaperII.Proofs.Enc8FinalSumAlg2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace PaperII.Batch8.G.Enc8Final

open PaperII.Batch8.G Finset PaperII.Batch6 PaperII.Batch1 Enc8Trial

open Classical

section Match

variable {x : PaperII.Batch5.Enc.RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The coefficient `σ2^{-E}` of a final term. -/
noncomputable def coefF (τ : FinalTerm x C b) : ℚ := (τ.case.1 : ℚ) * (2 : ℚ) ^ (-τ.case.2)

set_option maxHeartbeats 4000000 in
/-- The sum over the final terms of `termsF`, as the sum over their data. -/
theorem sum_termsF {ctr : ℕ} (hTr : TrBound (keyData x C) (params x) ctr) (nm : Nums) (F : ℕ)
    (g : FinalTerm x C b → ℚ) :
    ∑ τ ∈ termsF b ctr nm F, g τ = ∑ r ∈ recs (P := params x) b, ∑ f ∈ FS (b := b) r,
      ∑ T ∈ (CopyData.STC (copyData x C b r)).filter
          (fun T => CopyData.PinCons f T ∧ CopyData.Fcount f T = F),
        ∑ M ∈ Mk b, ∑ tc ∈ KT r T nm.Rtr,
          ∑ i ∈ idxsF (params x) ctr b (rowsOf (P := params x) b) nm.Ymax r M,
            ∑ κ ∈ KS nm.Rpf i, g (mkF r f T tc i κ) := by
  unfold termsF
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun M _ => ?_
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun tc _ => ?_
            rw [Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun i _ => ?_
              exact Finset.sum_image fun κ _ κ' _ h => mkF_inj_κ h
            · -- the inner indices
              intro i hi i' hi' hne
              refine disjoint_left.2 fun τ h1 h2 => hne ?_
              obtain ⟨κ, -, rfl⟩ := mem_image.1 h1
              obtain ⟨κ', -, he⟩ := mem_image.1 h2
              obtain ⟨hr1, -, -, -, -, ho1⟩ := (mem_idxsF hTr).1 hi
              obtain ⟨hr2, -, -, -, -, ho2⟩ := (mem_idxsF hTr).1 hi'
              rw [← idxOfF_mk hr1 ho1 κ, ← idxOfF_mk hr2 ho2 κ', he]
          · -- the tree codes
            intro tc _ tc' _ hne
            refine disjoint_left.2 fun τ h1 h2 => hne ?_
            simp only [mem_biUnion, mem_image] at h1 h2
            obtain ⟨i, -, κ, -, rfl⟩ := h1
            obtain ⟨i', -, κ', -, he⟩ := h2
            exact (mkF_inj_tc he).symm
        · -- the mark sets
          intro M _ M' _ hne
          refine disjoint_left.2 fun τ h1 h2 => hne ?_
          simp only [mem_biUnion, mem_image] at h1 h2
          obtain ⟨tc, -, i, hi, κ, -, rfl⟩ := h1
          obtain ⟨tc', -, i', hi', κ', -, he⟩ := h2
          have e1 := ((mem_idxsF hTr).1 hi).2.1
          have e2 := ((mem_idxsF hTr).1 hi').2.1
          have := congrArg FinalTerm.M he
          simp only [mkF_M] at this
          rw [← e1, ← e2, this]
      · -- the trees
        intro T _ T' _ hne
        refine disjoint_left.2 fun τ h1 h2 => hne ?_
        simp only [mem_biUnion, mem_image] at h1 h2
        obtain ⟨M, -, tc, -, i, -, κ, -, rfl⟩ := h1
        obtain ⟨M', -, tc', -, i', -, κ', -, he⟩ := h2
        exact (mkF_inj_f he).2.symm
    · -- the fields
      intro f _ f' _ hne
      refine disjoint_left.2 fun τ h1 h2 => hne ?_
      simp only [mem_biUnion, mem_image] at h1 h2
      obtain ⟨T, -, M, -, tc, -, i, -, κ, -, rfl⟩ := h1
      obtain ⟨T', -, M', -, tc', -, i', -, κ', -, he⟩ := h2
      exact (mkF_inj_f he).1.symm
  · -- the records
    intro r _ r' _ hne
    refine disjoint_left.2 fun τ h1 h2 => hne ?_
    simp only [mem_biUnion, mem_image] at h1 h2
    obtain ⟨f, -, T, -, M, -, tc, -, i, -, κ, -, rfl⟩ := h1
    obtain ⟨f', -, T', -, M', -, tc', -, i', -, κ', -, he⟩ := h2
    exact congrArg FinalTerm.r he.symm

set_option maxHeartbeats 1000000 in
/-- **Step (6), end**: the truncation of `E2` is the sum, over the valid final terms, of
`A(a_U(𝔣))` times the coefficient. -/
theorem trunc_E2_eq {B : ℕ} (hH : x.Hyp B C) (ν : NamingG x C b) (F : ℕ)
    (A : (Fin x.U.card → Bool) → ℕ) {ctr : ℕ} (hTr : TrBound (keyData x C) (params x) ctr)
    (nm : Nums) :
    Truncation.trunc (E2 b ν F A ctr nm) nm.Rpf =
      ∑ τ ∈ (termsF b ctr nm F).filter (fun τ => τ.ValidNu ν),
        (A (aUG x C b τ.r τ.f) : ℚ) * coefF τ := by
  rw [trunc_E2, Finset.sum_filter, sum_termsF hTr]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  split_ifs with hPF
  · refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun tc _ =>
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun κ _ => ?_
    obtain ⟨hir, hiM, -, -, hG, -⟩ := (mem_idxsF hTr).1 hi
    rw [if_congr (validNu_mkF ν hir hG κ) rfl rfl]
    unfold coefF
    rw [coef_caseF hG κ]
    unfold c2 ttF ctc ctcG
    rw [if_pos hPF.1, if_pos hPF.2, hiM]
    have hOK : (if TreeOKG (ν r) f T tc then (1 : ℚ) else 0) = if TreeOK ν r f T tc then 1 else 0 :=
      rfl
    rw [hOK]
    have hmk : (mkF r f T tc i κ).r = r := rfl
    have hmf : HEq (mkF r f T tc i κ).f f := HEq.rfl
    show _ = if varpiG x C b r f = 1 ∧ TreeOK ν r f T tc ∧
        (∀ y : i.ι, codeChecks b i.1.1 y.1.1 (i.test y) (κ y)) then
      (A (aUG x C b r f) : ℚ) * ((-1 : ℚ) ^ M.card * (cY i.1.2.2 : ℚ) *
        (∏ e, (tc e).coef (wNu (keyData x C) (params x))) * ∏ y, (κ y).coef (i.test y).2.2) else 0
    rcases varpiG01 hH b r f with hv | hv
    · rw [hv]; simp
    · rw [hv]
      by_cases h1 : TreeOK ν r f T tc <;>
        by_cases h2 : ∀ y : i.ι, codeChecks b i.1.1 y.1.1 (i.test y) (κ y) <;>
        simp [h1, h2] <;> ring
  · refine Finset.sum_eq_zero fun M _ => Finset.sum_eq_zero fun tc _ =>
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun κ _ => ?_
    unfold c2 ttF
    rcases not_and_or.1 hPF with h | h
    · rw [if_neg h]; ring
    · rw [if_neg h]; ring

/-- `N_{σ,E}(A)` as a sum over the final terms of `termsF`. -/
lemma NfinNu_eq (ν : NamingG x C b) {ctr : ℕ} (hTr : TrBound (keyData x C) (params x) ctr)
    (nm : Nums) (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ) (σE : ℤ × ℤ) :
    NfinNu b ν nm F A σE = ∑ τ ∈ (termsF b ctr nm F).filter
      (fun τ => τ.ValidNu ν ∧ τ.case = σE), A (aUG x C b τ.r τ.f) := by
  unfold NfinNu
  have hset : {τ : FinalTerm x C b | τ.Cond nm F ∧ τ.ValidNu ν ∧ τ.case = σE} =
      ↑((termsF b ctr nm F).filter (fun τ => τ.ValidNu ν ∧ τ.case = σE)) := by
    ext τ
    simp only [Set.mem_setOf_eq, coe_filter, cond_iffF hTr nm F τ]
  rw [hset, finsum_mem_coe_finset]

set_option maxHeartbeats 1000000 in
/-- **Collecting the valid final terms by case.** -/
theorem tot_eqF (ν : NamingG x C b) {ctr : ℕ} (hTr : TrBound (keyData x C) (params x) ctr)
    (nm : Nums) (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ) (cases : Finset (ℤ × ℤ))
    (hc : ∀ τ ∈ termsF b ctr nm F, τ.case ∈ cases) :
    ∑ σE ∈ cases, (σE.1 : ℚ) * (2 : ℚ) ^ (-σE.2) * (NfinNu b ν nm F A σE : ℚ) =
      ∑ τ ∈ (termsF b ctr nm F).filter (fun τ => τ.ValidNu ν),
        (A (aUG x C b τ.r τ.f) : ℚ) * coefF τ := by
  simp_rw [NfinNu_eq ν hTr nm F A]
  have h1 : ∀ σE ∈ cases, (σE.1 : ℚ) * (2 : ℚ) ^ (-σE.2) *
      ((∑ τ ∈ (termsF b ctr nm F).filter (fun τ => τ.ValidNu ν ∧ τ.case = σE),
        A (aUG x C b τ.r τ.f) : ℕ) : ℚ) =
      ∑ τ ∈ ((termsF b ctr nm F).filter (fun τ => τ.ValidNu ν)).filter (fun τ => τ.case = σE),
        (A (aUG x C b τ.r τ.f) : ℚ) * coefF τ := by
    intro σE _
    rw [Finset.filter_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    unfold coefF
    rw [(mem_filter.1 hτ).2.2]
    ring
  rw [Finset.sum_congr rfl h1]
  have hm : ∀ τ ∈ (termsF b ctr nm F).filter (fun τ => τ.ValidNu ν), (fun τ : FinalTerm x C b => τ.case) τ ∈ cases :=
    fun τ hτ => hc τ (mem_filter.1 hτ).1
  rw [Finset.sum_fiberwise_of_maps_to hm]

end Match

end PaperII.Batch8.G.Enc8Final
