import PaperII.Proofs.Enc8BijGRecCnt
import PaperII.Proofs.Enc8BijGAdmLinks
import PaperII.Proofs.Enc8BijGRcv

/-! `enc:bijection` (Part G): **the record kind of the trial system.** For a trial term whose task
cores carry a record of `𝓡_𝔟`, the record links number at most `Σ_i 2(i+1)(t_i+2)⌊n/P_i⌋` with
total length at most `Σ_i 2(i+1)(t_i+2)⌊n/P_i⌋ · recPayMax i`, and the record links of one type
`record_{i,ρ}` at most `2(i+1)(t_i+2)⌊n/P_i⌋`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}

lemma recLvl_uniq {m : ℕ} {l : RL x C b m} {i j : Fin (params x).h} (hi : recLvl i l) (hj : recLvl j l) :
    i = j := by
  cases l <;> simp only [recLvl] at hi hj <;> exact hi.symm.trans hj

lemma recLvl_of_kind {m : ℕ} (l : RL x C b m) (h : kindT (tyR l) = 0) : ∃ i, recLvl i l := by
  cases l with
  | notice i _ _ => exact ⟨i, rfl⟩
  | copyL i _ _ => exact ⟨i, rfl⟩
  | copyW i _ _ => exact ⟨i, rfl⟩
  | cert i _ _ _ _ _ => exact ⟨i, rfl⟩
  | _ => simp [tyR, tyMk, kindT] at h

lemma tyMk_snd (a : ℕ) (i : Fin (params x).h) : ((tyMk (x := x) a i).2 : ℕ) = i := by
  simp only [tyMk]
  exact Nat.mod_eq_of_lt (by unfold tyB; omega)

lemma recLvl_of_ty {m : ℕ} (l : RL x C b m) (ϑ : TyG x) (hϑ : tyR l = ϑ) (h4 : (ϑ.1 : ℕ) < 4)
    (hh : (ϑ.2 : ℕ) < (params x).h) : recLvl ⟨ϑ.2, hh⟩ l := by
  subst hϑ
  cases l with
  | notice i _ _ => exact Fin.ext (tyMk_snd 0 i).symm
  | copyL i _ _ => exact Fin.ext (tyMk_snd 1 i).symm
  | copyW i _ _ => exact Fin.ext (tyMk_snd 2 i).symm
  | cert i _ _ _ _ _ => exact Fin.ext (tyMk_snd 3 i).symm
  | _ => simp [tyR, tyMk] at h4

lemma pay_rec_eq (t : (Ltr b S).Term) (ψ : (Ltr b S).Link) {i : Fin (params x).h} (hi : recLvl i ψ.1) :
    (Ltr b S).pay ψ (t ((Ltr b S).snd ψ)) = payRec b (coresOf t) ψ.1 := by
  obtain ⟨l, hl⟩ := ψ
  cases l <;> simp only [recLvl] at hi <;> rfl

/-- The paid record links of level `i`. -/
def recB (t : (Ltr b S).Term) (i : Fin (params x).h) : Finset (Ltr b S).Link :=
  univ.filter fun ψ => recLvl i ψ.1 ∧ ((Ltr b S).pay ψ (t ((Ltr b S).snd ψ))).isSome

lemma card_recB (t : (Ltr b S).Term) (hr : recOf (coresOf t) ∈ recs (P := params x) b)
    (i : Fin (params x).h) :
    (recB t i).card ≤ 2 * ((i : ℕ) + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i := by
  have key := card_rec_le (coresOf t) hr i ((recB t i).map (Function.Embedding.subtype _)) ?_
  · exact le_trans (le_of_eq (card_map _).symm) key
  intro l hl
  obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_map.1 hl
  obtain ⟨hi, hp⟩ := (Finset.mem_filter.1 hψ).2
  exact ⟨hi, by
    show (payRec b (coresOf t) ψ.1).isSome = true
    rwa [← pay_rec_eq t ψ hi]⟩

lemma len_recB (t : (Ltr b S).Term) (i : Fin (params x).h) (ψ : (Ltr b S).Link) (hψ : ψ ∈ recB t i) :
    plen (Ltr b S) t ψ ≤ recPayMax x C b i := by
  simp only [recB, mem_filter, mem_univ, true_and] at hψ
  obtain ⟨hi, hp⟩ := hψ
  have he := pay_rec_eq t ψ hi
  rw [he] at hp
  obtain ⟨pl, hpl⟩ := Option.isSome_iff_exists.1 hp
  simp only [plen, he, hpl, Option.map_some, Option.getD_some]
  exact recPay_len (coresOf t) i ψ.1 hi hpl

lemma paidP_rec_sub (t : (Ltr b S).Term) :
    paidP (Ltr b S) t (fun ϑ => kindT ϑ = 0) ⊆ univ.biUnion (recB t) := by
  intro ψ hψ
  simp only [paidP, mem_filter, mem_univ, true_and] at hψ
  obtain ⟨i, hi⟩ := recLvl_of_kind ψ.1 hψ.1
  simp only [mem_biUnion, mem_univ, true_and, recB, mem_filter]
  exact ⟨i, hi, hψ.2⟩

lemma recB_disj (t : (Ltr b S).Term) :
    ((univ : Finset (Fin (params x).h)) : Set (Fin (params x).h)).PairwiseDisjoint (recB t) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro ψ h1 h2
  simp only [recB, mem_filter, mem_univ, true_and] at h1 h2
  exact hij (recLvl_uniq h1.1 h2.1)

/-- **The record kind of a trial term: count.** -/
theorem trial_rec_cnt (t : (Ltr b S).Term) (hr : recOf (coresOf t) ∈ recs (P := params x) b) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = 0), ((Ltr b S).outer t).cnt γ ≤
      ∑ i ∈ range (params x).h, 2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i := by
  have h1 := sum_cnt_le (Ltr b S) t (fun ϑ => kindT ϑ = 0)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  refine (card_le_card (paidP_rec_sub t)).trans ?_
  rw [card_biUnion (recB_disj t)]
  rw [← Fin.sum_univ_eq_sum_range (fun i => 2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i)]
  exact sum_le_sum fun i _ => card_recB t hr i

/-- **The record kind of a trial term: length.** -/
theorem trial_rec_len (t : (Ltr b S).Term) (hr : recOf (coresOf t) ∈ recs (P := params x) b) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = 0), ((Ltr b S).outer t).len γ ≤
      ∑ i ∈ range (params x).h,
        2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i * recPayMax x C b i := by
  have h1 := sum_len_le (Ltr b S) t (fun ϑ => kindT ϑ = 0)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  refine (sum_le_sum_of_subset (paidP_rec_sub t)).trans ?_
  rw [sum_biUnion (recB_disj t)]
  rw [← Fin.sum_univ_eq_sum_range (fun i => 2 * (i + 1) * ((params x).t i + 2) *
    nP (keyData x C) (params x) i * recPayMax x C b i)]
  refine sum_le_sum fun i _ => ?_
  refine (sum_le_sum fun ψ hψ => len_recB t i ψ hψ).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_recB t hr i)

/-- **The record links of one type `record_{i,ρ}` in a trial term.** -/
theorem trial_rec_ty (t : (Ltr b S).Term) (hr : recOf (coresOf t) ∈ recs (P := params x) b)
    (ϑ : TyG x) (h4 : (ϑ.1 : ℕ) < 4) (hh : (ϑ.2 : ℕ) < (params x).h) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => γ.1.2.2 = ϑ), ((Ltr b S).outer t).cnt γ ≤
      2 * ((ϑ.2 : ℕ) + 1) * ((params x).t ϑ.2 + 2) * nP (keyData x C) (params x) ϑ.2 := by
  refine (sum_cnt_le (Ltr b S) t (fun ϑ' => ϑ' = ϑ)).trans ?_
  refine le_trans (card_le_card ?_) (card_recB t hr ⟨ϑ.2, hh⟩)
  intro ψ hψ
  simp only [paidP, mem_filter, mem_univ, true_and] at hψ
  simp only [recB, mem_filter, mem_univ, true_and]
  exact ⟨recLvl_of_ty ψ.1 ϑ hψ.1 h4 hh, hψ.2⟩

/-- **A type of level at least `h` with tag `< 4` carries no link.** -/
theorem trial_rec_ty_high (t : (Ltr b S).Term) (ϑ : TyG x) (h4 : (ϑ.1 : ℕ) < 4)
    (hh : ¬ (ϑ.2 : ℕ) < (params x).h) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => γ.1.2.2 = ϑ), ((Ltr b S).outer t).cnt γ = 0 := by
  refine Nat.eq_zero_of_le_zero ((sum_cnt_le (Ltr b S) t (fun ϑ' => ϑ' = ϑ)).trans ?_)
  rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
  intro ψ hψ
  simp only [paidP, mem_filter, mem_univ, true_and] at hψ
  obtain ⟨l, hl⟩ := ψ
  have hty := hψ.1
  change tyR l = ϑ at hty
  subst hty
  cases l with
  | notice i _ _ => exact hh (by simp only [tyR]; rw [tyMk_snd]; exact i.2)
  | copyL i _ _ => exact hh (by simp only [tyR]; rw [tyMk_snd]; exact i.2)
  | copyW i _ _ => exact hh (by simp only [tyR]; rw [tyMk_snd]; exact i.2)
  | cert i _ _ _ _ _ => exact hh (by simp only [tyR]; rw [tyMk_snd]; exact i.2)
  | _ => simp [tyR, tyMk] at h4

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.trial_rec_cnt
#print axioms PaperII.Batch8.G.BijG.trial_rec_len
#print axioms PaperII.Batch8.G.BijG.trial_rec_ty
#print axioms PaperII.Batch8.G.BijG.trial_rec_ty_high
