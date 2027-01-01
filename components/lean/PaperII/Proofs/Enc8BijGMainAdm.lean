import PaperII.Proofs.Enc8BijGMainEdge
import PaperII.Proofs.Enc8BijGAddNN
import PaperII.Proofs.Enc8BijGTrAdm

/-! `enc:bijection` (Part G): **admissibility of the outer data of `ℒ_{𝔟,F,𝔛}`, reduced to the
kinds that depend on the vertex part.** For a locally valid term whose task cores carry a record
of `𝓡_𝔟`: the copy kind has at most `n` links, the outcome kind at most `r'` links of `2` bits;
the tasks with a second segment lie in `V_h̄(𝔯)` by (L4); with the shared kinds
(`Enc8BijGMainShared`) and the edge kind (`Enc8BijGMainEdge`) every condition of `AdmG` holds
except the following, which are hypotheses here (`AdmRest`): the totals of the rows
(`Σ|Y_ς| ≤ Y_max`), the number of positions with a transcript (`≤ q_max`), the number of assembly
links (`≤ V_max`), the lengths of the kinds edge, copy, assembly, base and array, and the assembly
weight `Σ_k 2^k cnt_k ≤ 4𝔡 m_tot`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}
  {X : Expo.Cand (nPV x C b)}

/-! ### Received payloads and local validity -/

/-- The payloads received at `δ` in a term of `ℒ_{𝔟,F,𝔛}`, on the raw links. -/
def rcvM (t : (Lsys b S X).Term) (δ : GCell x C b S.length) : RL x C b S.length → Option (List Bool) :=
  fun l => if _h : OKm S l ∧ rcvR l = δ then payM b S.length l (t (sndR l)) else none

/-- **Local validity of a term of `ℒ_{𝔟,F,𝔛}`** is `ChkM` at every cell with the received
payloads. -/
lemma validM_iff (t : (Lsys b S X).Term) :
    (Lsys b S X).Valid t ↔ ∀ δ, ChkM b S X δ (t δ) (rcvM t δ) := by
  unfold Loc.LocalSystem.Valid
  refine forall_congr' fun δ => ?_
  change decide (ChkM b S X δ (t δ) _) = true ↔ _
  rw [decide_eq_true_iff]
  rfl

/-- The common checks of a task cell of a locally valid term. -/
lemma coreChk_of_validM {t : (Lsys b S X).Term} (hv : (Lsys b S X).Valid t) (v : Fin (keyData x C).n) :
    CoreChk b S.length v (coresM t v) (rcvM t (.inl v)) :=
  ((validM_iff t).1 hv (.inl v)).1

/-- **The tasks with a second segment lie in `V_h̄(𝔯)`** (by (L4)). -/
theorem card_VasM_le {t : (Lsys b S X).Term} (hv : (Lsys b S X).Valid t)
    (hr : recOf (coresM t) ∈ recs (P := params x) b) :
    (VasM t).card ≤ nP (keyData x C) (params x) (params x).hbar := by
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨-, hD, -⟩ := hr'
  refine le_trans (card_le_card ?_) (Enc8Retained.card_Vr_le hD (fun i => Enc8Retained.tStd_pos i) _)
  intro v hvas
  simp only [VasM, mem_filter, mem_univ, true_and] at hvas
  have hL4 := (coreChk_of_validM hv v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [mem_Vr_InV _ _ (hbar_le (x := x))]
  exact hL4.1 hvas

/-! ### Copy and outcome links -/

lemma kind2_cases {m : ℕ} (l : RL x C b m) (h : kindT (tyR l) = 2) : ∃ v, l = .copy v := by
  cases l with
  | copy v => exact ⟨v, rfl⟩
  | _ => simp [tyR, tyMk, kindT] at h

lemma kind3_cases {m : ℕ} (l : RL x C b m) (h : kindT (tyR l) = 3) : ∃ q, l = .outcome q := by
  cases l with
  | outcome q => exact ⟨q, rfl⟩
  | _ => simp [tyR, tyMk, kindT] at h

/-- The index of a copy or outcome link. -/
def coIdx {m : ℕ} : RL x C b m → ℕ
  | .copy v => v
  | .outcome q => q
  | _ => 0

/-- **The copy kind: at most `n` links.** -/
theorem main_copy_cnt (t : (Lsys b S X).Term) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 2), ((Lsys b S X).outer t).cnt γ ≤
      (keyData x C).n := by
  have h1 := sum_cnt_le (Lsys b S X) t (fun ϑ => kindT ϑ = 2)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  refine (card_le_card_of_injOn (fun ψ : (Lsys b S X).Link => coIdx ψ.1)
    (t := range (keyData x C).n) ?_ ?_).trans (by simp)
  · intro ψ hψ
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
    obtain ⟨v, hq⟩ := kind2_cases ψ.1 hψ.1
    simp [hq, coIdx]
  · intro ψ hψ ψ' hψ' e
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ hψ'
    obtain ⟨v, hq⟩ := kind2_cases ψ.1 hψ.1
    obtain ⟨v', hq'⟩ := kind2_cases ψ'.1 hψ'.1
    simp only [hq, hq', coIdx] at e
    have : v = v' := Fin.ext e
    subst this
    exact Subtype.ext (hq.trans hq'.symm)

/-- **The outcome kind: at most `r'` links.** -/
theorem main_outcome_cnt (t : (Lsys b S X).Term) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 3), ((Lsys b S X).outer t).cnt γ ≤
      (keyData x C).r' := by
  have h1 := sum_cnt_le (Lsys b S X) t (fun ϑ => kindT ϑ = 3)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  refine (card_le_card_of_injOn (fun ψ : (Lsys b S X).Link => coIdx ψ.1)
    (t := range (keyData x C).r') ?_ ?_).trans (by simp)
  · intro ψ hψ
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
    obtain ⟨q, hq⟩ := kind3_cases ψ.1 hψ.1
    simp [hq, coIdx]
  · intro ψ hψ ψ' hψ' e
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ hψ'
    obtain ⟨q, hq⟩ := kind3_cases ψ.1 hψ.1
    obtain ⟨q', hq'⟩ := kind3_cases ψ'.1 hψ'.1
    simp only [hq, hq', coIdx] at e
    have : q = q' := Fin.ext e
    subst this
    exact Subtype.ext (hq.trans hq'.symm)

lemma relWord_length (r : Batch7.PF.Rel) : (Batch7.PF.relWord r).length = 2 := by
  cases r <;> rfl

/-- **The outcome kind: total length at most `2r'`.** -/
theorem main_outcome_len (t : (Lsys b S X).Term) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 3), ((Lsys b S X).outer t).len γ ≤
      2 * (keyData x C).r' := by
  have h1 := sum_len_le (Lsys b S X) t (fun ϑ => kindT ϑ = 3)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  have hc : (paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 3)).card ≤ (keyData x C).r' := by
    refine (card_le_card_of_injOn (fun ψ : (Lsys b S X).Link => coIdx ψ.1)
      (t := range (keyData x C).r') ?_ ?_).trans (by simp)
    · intro ψ hψ
      simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
      obtain ⟨q, hq⟩ := kind3_cases ψ.1 hψ.1
      simp [hq, coIdx]
    · intro ψ hψ ψ' hψ' e
      simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ hψ'
      obtain ⟨q, hq⟩ := kind3_cases ψ.1 hψ.1
      obtain ⟨q', hq'⟩ := kind3_cases ψ'.1 hψ'.1
      simp only [hq, hq', coIdx] at e
      have : q = q' := Fin.ext e
      subst this
      exact Subtype.ext (hq.trans hq'.symm)
  have hle : ∀ ψ ∈ paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 3), plen (Lsys b S X) t ψ ≤ 2 := by
    intro ψ hψ
    simp only [paidP, mem_filter, mem_univ, true_and] at hψ
    obtain ⟨q, hq⟩ := kind3_cases ψ.1 hψ.1
    have hp' : (Lsys b S X).pay ψ (t ((Lsys b S X).snd ψ)) =
        payM b S.length ψ.1 (t (sndR ψ.1)) := rfl
    unfold plen
    rw [hp']
    obtain ⟨l, hl⟩ := ψ
    simp only at hq ⊢
    subst hq
    simp only [payM]
    cases (portV (b := b) (2 * (q : ℕ))) with
    | none => simp
    | some zz => simp [relWord_length]
  refine (sum_le_sum hle).trans ?_
  rw [sum_const, smul_eq_mul]
  omega

/-! ### Admissibility from the remaining kinds -/

variable (x C b S X) in
/-- **The conditions of `AdmG` that depend on the vertex part**, for the numbers `nm`. -/
def AdmRest (nm : Nums) (t : (Lsys b S X).Term) : Prop :=
  ∑ ς, (rowM t ς).card ≤ nm.Ymax ∧
  (univ.filter fun q => ((posvM t q).2).isSome).card ≤ nm.qmax ∧
  ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 4), ((Lsys b S X).outer t).cnt γ ≤
    Vmax (keyData x C) (params x) ∧
  (∀ κ : Fin 8, (κ = 1 ∨ κ = 2 ∨ κ = 4 ∨ κ = 6 ∨ κ = 7) →
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = κ), ((Lsys b S X).outer t).len γ ≤
      lTm x C b nm κ) ∧
  ∑ γ : (Lsys b S X).Chan, awG x γ.1.2.2 * ((Lsys b S X).outer t).cnt γ ≤
    4 * ddG x * mTot (keyData x C) (params x)

/-- **Admissibility of the outer data of a locally valid term of `ℒ_{𝔟,F,𝔛}`** whose record lies in
`𝓡_𝔟`, given `AdmRest`. -/
theorem admM_of {nm : Nums} {t : (Lsys b S X).Term} (hv : (Lsys b S X).Valid t)
    (hr : recOf (coresM t) ∈ recs (P := params x) b) (hR : AdmRest x C b S X nm t) :
    (Lsys b S X).outer t ∈ admSetOf (Lsys b S X) kindT (cTm x C nm) (lTm x C b nm) (tcG x C nm)
      (awG x) (4 * ddG x * mTot (keyData x C) (params x)) := by
  obtain ⟨hY, hQ, hA4, hL, hW⟩ := hR
  have hVas := card_VasM_le hv hr
  refine (mem_admSetOf (Lsys b S X) _ _ _ _ _ _ _).2 ?_
  have hK : ∀ κ : Fin 8,
      ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = κ), ((Lsys b S X).outer t).cnt γ ≤
        cTm x C nm κ ∧
      ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = κ), ((Lsys b S X).outer t).len γ ≤
        lTm x C b nm κ := by
    intro κ
    fin_cases κ
    · exact ⟨(main_rec_cnt t hr).trans (le_of_eq (by simp [cTm])),
        (main_rec_len t hr).trans (le_of_eq (by simp [lTm]))⟩
    · exact ⟨(main_edge_cnt t hr).trans (le_of_eq (by simp [cTm])), hL 1 (by simp)⟩
    · exact ⟨(main_copy_cnt t).trans (le_of_eq (by simp [cTm])), hL 2 (by simp)⟩
    · exact ⟨(main_outcome_cnt t).trans (le_of_eq (by simp [cTm])),
        (main_outcome_len t).trans (le_of_eq (by simp [lTm]))⟩
    · exact ⟨hA4.trans (le_of_eq (by simp [cTm])), hL 4 (by simp)⟩
    · refine ⟨(main_req_cnt t).trans (hY.trans (le_of_eq (by simp [cTm]))), ?_⟩
      exact le_trans (le_of_eq (main_req_len t)) (Nat.zero_le _)
    · exact ⟨(main_base_cnt t).trans ((Nat.mul_le_mul_left 2 hQ).trans (le_of_eq (by simp [cTm]))),
        hL 6 (by simp)⟩
    · refine ⟨(main_arr_cnt t).trans ?_, hL 7 (by simp)⟩
      simp only [cTm]
      have := Nat.mul_le_mul_left ((params x).h - (params x).hbar) hVas
      simp
      omega
  refine admG_of (Lsys b S X) (fun δ z i => addM_nonneg _ δ z i) hv _ _ _ _ _ _ hK ?_ hW
  intro ϑ
  have hgen : ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => γ.1.2.2 = ϑ),
      ((Lsys b S X).outer t).cnt γ ≤ cTm x C nm (kindT ϑ) := by
    refine le_trans (sum_le_sum_of_subset (fun γ hγ => ?_)) (hK (kindT ϑ)).1
    simp only [mem_filter, mem_univ, true_and] at hγ ⊢
    rw [hγ]
  dsimp only [tcG]
  by_cases h1 : (ϑ.1 : ℕ) < 4 ∧ (ϑ.2 : ℕ) < (params x).h
  · rw [if_pos h1]; exact main_rec_ty t hr ϑ h1.1 h1.2
  rw [if_neg h1]
  by_cases h2 : (ϑ.1 : ℕ) = 4 ∧ (ϑ.2 : ℕ) < (params x).h
  · rw [if_pos h2]; exact main_edge_ty4 t hr ϑ h2.1 h2.2
  rw [if_neg h2]
  by_cases h3 : (ϑ.1 : ℕ) = 5
  · rw [if_pos h3]; exact main_edge_ty5 t ϑ h3
  rw [if_neg h3]
  by_cases h4 : (ϑ.1 : ℕ) = 11
  · rw [if_pos h4]
    refine (main_arr_ty t ϑ h4).trans ?_
    split_ifs
    · exact le_refl _
    · exact hVas
  rw [if_neg h4]
  by_cases h5 : (ϑ.1 : ℕ) = 12
  · rw [if_pos h5]; exact main_junc_ty t ϑ h5
  rw [if_neg h5]
  exact hgen

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.card_VasM_le
#print axioms PaperII.Batch8.G.BijG.main_copy_cnt
#print axioms PaperII.Batch8.G.BijG.main_outcome_cnt
#print axioms PaperII.Batch8.G.BijG.main_outcome_len
#print axioms PaperII.Batch8.G.BijG.admM_of
