import PaperII.Proofs.Enc8BijGTrArr
import PaperII.Proofs.Enc8BijGTrRec
import PaperII.Proofs.Enc8BijGTrBij
import PaperII.Proofs.Enc8BijGTrKind
import PaperII.Proofs.Enc8BijGAddNN

/-! `enc:bijection` (Part G): **admissibility of the trial encodings, given the length bounds of
the base and array kinds.** For a list of rows with `RowHyp`, the outer data of the encoding of a
trial term that meets the conditions and is valid is admissible as soon as the lengths of the base
links are at most `I_max` and those of the array and junction links at most `2I_max + B_arr`: the
other totals, the counts per type and the assembly weight hold by the counts proved here. Hence the
trial half of `enc:bijection` holds under these two length bounds. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}

lemma ty_le_kind (t : (Ltr b S).Term) (ϑ : TyG x) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => γ.1.2.2 = ϑ), ((Ltr b S).outer t).cnt γ ≤
      ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = kindT ϑ), ((Ltr b S).outer t).cnt γ :=
  sum_le_sum_of_subset (fun γ hγ => by
    simp only [mem_filter, mem_univ, true_and] at hγ ⊢
    rw [hγ])

lemma cTt_le (nm : Nums) (κ : Fin 8) : cTt x C nm κ ≤ cTm x C nm κ := by
  unfold cTt; split_ifs <;> omega

variable (x C b S) in
/-- **The length bounds of the base and array kinds** for the encodings of the trial terms. -/
def TrLen (hb : b ∈ extBranches (keyData x C) (params x)) : Prop :=
  ∀ τ : TrialTerm (keyData x C) (params x) S, τ.Cond b S (numsG x C b 0).Rpf → τ.Valid b →
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = 6),
      ((Ltr b S).outer (encT b hb τ)).len γ ≤ ImaxG x C (numsG x C b 0) ∧
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = 7),
      ((Ltr b S).outer (encT b hb τ)).len γ ≤ 2 * ImaxG x C (numsG x C b 0) + BarrG x C

/-- **Admissibility of the trial encodings from the length bounds.** -/
theorem trAdm_of_len {B : ℕ} (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    (hS : RowHyp (P := params x) b S) (hL : TrLen x C b S hb) : TrAdm x C b S hb := by
  intro τ hc hv
  have hc' := hc
  obtain ⟨hr, hM, -, -, -, hY, -⟩ := hc'
  have hr' : recOf (coresOf (encT b hb τ)) ∈ recs (P := params x) b := hr
  have hVas := card_Vas_encT hb τ hr
  obtain ⟨hL6, hL7⟩ := hL τ hc hv
  set t := encT b hb τ with ht
  refine (mem_admSetOf (Ltr b S) _ _ _ _ _ _ _).2 ?_
  have hK : ∀ κ : Fin 8,
      ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = κ), ((Ltr b S).outer t).cnt γ ≤
        cTt x C (numsG x C b 0) κ ∧
      ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = κ), ((Ltr b S).outer t).len γ ≤
        lTt x C b (numsG x C b 0) κ := by
    intro κ
    have hz := fun h1 h4 => trial_kinds_zero S t κ h1 h4
    fin_cases κ
    · refine ⟨(trial_rec_cnt t hr').trans (le_of_eq ?_), (trial_rec_len t hr').trans (le_of_eq ?_)⟩ <;>
        simp [cTt, lTt, cTm, lTm]
    · obtain ⟨h1, h2⟩ := hz (by simp) (by simp)
      exact ⟨h1.le.trans (Nat.zero_le _), h2.le.trans (Nat.zero_le _)⟩
    · obtain ⟨h1, h2⟩ := hz (by simp) (by simp)
      exact ⟨h1.le.trans (Nat.zero_le _), h2.le.trans (Nat.zero_le _)⟩
    · obtain ⟨h1, h2⟩ := hz (by simp) (by simp)
      exact ⟨h1.le.trans (Nat.zero_le _), h2.le.trans (Nat.zero_le _)⟩
    · obtain ⟨h1, h2⟩ := hz (by simp) (by simp)
      exact ⟨h1.le.trans (Nat.zero_le _), h2.le.trans (Nat.zero_le _)⟩
    · refine ⟨(trial_req_cnt t).trans ?_, (trial_req_len t).le⟩
      have e : ∑ ς, (rowT t ς).card = ∑ k, (τ.Y k).card := rfl
      rw [e]
      have hS1 := hS.1
      simp only [cTt, cTm, numsG, nums]
      simp
      omega
    · refine ⟨(encT_base_cnt hH hb τ (condD_of hc)).trans ((req_le_qmax τ hc hS).trans ?_), ?_⟩
      · simp [cTt, cTm]
      · simpa [lTt, lTm] using hL6
    · refine ⟨(trial_arr_cnt t).trans ?_, ?_⟩
      · have e : cTt x C (numsG x C b 0) 7 = cTm x C (numsG x C b 0) 7 := by simp [cTt]
        show _ ≤ cTt x C (numsG x C b 0) 7
        rw [e]
        simp only [cTm]
        have := Nat.mul_le_mul_left ((params x).h - (params x).hbar) hVas
        omega
      · simpa [lTt, lTm] using hL7
  refine admG_of (Ltr b S) (fun δ z i => addT_nonneg _ δ z i) (validT_encT hH hb hc hv) _ _ _ _ _ _
    hK ?_ ?_
  · intro ϑ
    have hgen := (ty_le_kind t ϑ).trans (hK (kindT ϑ)).1
    dsimp only [tcG]
    by_cases h1 : (ϑ.1 : ℕ) < 4 ∧ (ϑ.2 : ℕ) < (params x).h
    · rw [if_pos h1]; exact trial_rec_ty t hr' ϑ h1.1 h1.2
    rw [if_neg h1]
    by_cases h2 : (ϑ.1 : ℕ) = 4 ∧ (ϑ.2 : ℕ) < (params x).h
    · rw [if_pos h2]
      have hk : kindT ϑ = 1 := by simp [kindT, h2.1]
      rw [hk] at hgen
      exact hgen.trans (by simp [cTt])
    rw [if_neg h2]
    by_cases h3 : (ϑ.1 : ℕ) = 5
    · rw [if_pos h3]
      have hk : kindT ϑ = 1 := by simp [kindT, h3]
      rw [hk] at hgen
      exact hgen.trans (by simp [cTt])
    rw [if_neg h3]
    by_cases h4 : (ϑ.1 : ℕ) = 11
    · rw [if_pos h4]
      refine (trial_arr_ty t ϑ h4).trans ?_
      split_ifs
      · exact le_refl _
      · exact hVas
    rw [if_neg h4]
    by_cases h5 : (ϑ.1 : ℕ) = 12
    · rw [if_pos h5]; exact trial_junc_ty t ϑ h5
    rw [if_neg h5]
    exact hgen.trans (cTt_le _ _)
  · exact (trial_asm_zero S t).le

/-- **The trial half of `enc:bijection`, given the length bounds of the base and array kinds.** -/
theorem trial_half_of_len {B : ℕ} (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    (hS : RowHyp (P := params x) b S) (hL : TrLen x C b S hb) (σE : ℤ × ℤ) :
    (Ntr (P := params x) b S (numsG x C b 0).Rpf σE : ℤ) =
      ∑ o ∈ (admSetT x C b S).filter (KeptTr x C b S σE), Z0 (Qtr o) :=
  trial_half hH hb hS (trAdm_of_len hH hb hS hL) σE

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.trAdm_of_len
#print axioms PaperII.Batch8.G.BijG.trial_half_of_len
