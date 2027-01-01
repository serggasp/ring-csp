import PaperII.Proofs.Enc8BijGMainCopy
import PaperII.Proofs.Enc8BijGTrLenB

/-! `enc:bijection` (Part G): **the base kind of a kept term of `ℒ_{𝔟,F,𝔛}` has length at most
`I_max`.** The base links carry the instruction words of the transcripts; a transcript with codes
of total grade `ρ` has an instruction word of at most `I_0 + 2(2ρ + 3c_tr λ + 20(h+1))` bits
(`insOf_len`). In a locally valid kept term at most `q_max` positions carry a transcript
(`Enc8BijGMainRows`) and the total prefix grade is the subtotal of coordinate `5`, at most
`R_pf`; so the base kind has at most `q_max I_0 + 2b_pf = I_max` bits. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}
  {X : Expo.Cand (nPV x C b)}

/-- **The base kind of a term of `ℒ_{𝔟,F,𝔛}`: length at most the base words of the position values.** -/
theorem main_base_len (t : (Lsys b S X).Term) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 6), ((Lsys b S X).outer t).len γ ≤
      ∑ q, baseW (posvM t q) := by
  have h1 := sum_len_le (Lsys b S X) t (fun ϑ => kindT ϑ = 6)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  let F : Option (Side × Fin (M0 (params x) b)) → ℕ := fun o => match o with
    | some (s, q) => ((payPos s (posvM t q)).getD []).length
    | none => 0
  have hA : ∀ ψ ∈ paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 6), plen (Lsys b S X) t ψ = F (baseKey' ψ.1) := by
    intro ψ hψ
    simp only [paidP, mem_filter, mem_univ, true_and] at hψ
    obtain ⟨s, q, hq⟩ := kind6_base ψ.1 hψ.1
    simp only [plen, paid_baseM t ψ s q hq, F, hq, baseKey']
    cases payPos s (posvM t q) <;> rfl
  rw [sum_congr rfl hA]
  have hinj : Set.InjOn (fun ψ : (Lsys b S X).Link => baseKey' ψ.1)
      (paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 6)) := by
    intro ψ hψ ψ' hψ' he
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hψ hψ'
    obtain ⟨s, q, hq⟩ := kind6_base ψ.1 hψ.1
    obtain ⟨s', q', hq'⟩ := kind6_base ψ'.1 hψ'.1
    simp only [hq, hq', baseKey', Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Subtype.ext (hq.trans hq'.symm)
  rw [← sum_image (f := F) hinj]
  refine (sum_le_sum_of_subset (subset_univ _)).trans (le_of_eq ?_)
  rw [Fintype.sum_option]
  simp only [F, zero_add]
  rw [Fintype.sum_prod_type_right]
  exact sum_congr rfl fun q _ => sum_sides (posvM t q)

/-- The grade total of the codes at a position value. -/
def rhoV (pv : PosV x C) : ℕ :=
  match pv.2 with
  | some pc => (pc.1.2.map Codes.Code.ρ).sum
  | none => 0

lemma posAdd5_eq (hH : x.Hyp B C) (pv : PosV x C) : posAdd pv 5 = (rhoV pv : ℤ) := by
  rw [(posAdd_eq pv).2.1]
  rcases pv with ⟨m, _ | ⟨⟨tr, cs⟩, hpc⟩⟩
  · rfl
  · obtain ⟨obs, bits, hr, hlen, -⟩ := (mem_trCodeSet_iff hH).1 hpc
    simp only [Option.map_some, zc, rhoV]
    have hl : cs.length ≤ (prefLs x C tr).length := by
      simp only [prefLs, hr, List.length_map]; omega
    have e : ((prefLs x C tr).zip cs).map (fun e => (e.2.ρ : ℤ)) = cs.map (fun c => (c.ρ : ℤ)) := by
      rw [show (fun e : ℕ × Codes.Code => (e.2.ρ : ℤ)) = (fun c : Codes.Code => (c.ρ : ℤ)) ∘ Prod.snd
        from rfl, ← List.map_map, List.map_snd_zip hl]
    rw [e, Nat.cast_list_sum, List.map_map]
    rfl

/-- **The base words of a locally valid kept term total at most `I_max`.** -/
theorem main_baseW_le (hH : x.Hyp B C) {F : ℕ} {σE : ℤ × ℤ} {X : Expo.Cand (nPV x C b)}
    {t : (Lsys b (rowsOf (P := params x) b) X).Term} (hv : (Lsys b (rowsOf (P := params x) b) X).Valid t)
    (hK : KeptG x C b F σE ⟨X, (Lsys b (rowsOf (P := params x) b) X).outer t⟩) :
    ∑ q, baseW (posvM t q) ≤ ImaxG x C (numsG x C b x.μ') := by
  set Q := univ.filter fun q : Fin (M0 (params x) b) => ((posvM t q).2).isSome with hQ
  set A := I0G x C + 2 * (3 * ctrG x C * (params x).lam + 2 * 10 * ((params x).h + 1)) with hA
  have hpt : ∀ q, baseW (posvM t q) ≤ if ((posvM t q).2).isSome then A + 4 * rhoV (posvM t q) else 0 := by
    intro q
    rcases e : (posvM t q).2 with _ | pc
    · simp [baseW, e]
    · have h1 : baseW (posvM t q) = (insListWord (insOf (x := x) (C := C) pc.1)).length := by
        simp [baseW, e]
      have h2 : rhoV (posvM t q) = (pc.1.2.map Codes.Code.ρ).sum := by simp [rhoV, e]
      rw [h1, h2]
      simp only [Option.isSome_some, if_true]
      have := insOf_len hH pc.2
      unfold posBound at this
      omega
  refine (sum_le_sum fun q _ => hpt q).trans ?_
  rw [← sum_filter, ← hQ, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
  obtain ⟨hY, hM⟩ := kept_rows_marks hK
  have hQc := card_trans_le hv
  have hqm : (numsG x C b x.μ').qmax = (params x).kstar - 1 + (numsG x C b x.μ').Ymax := by
    simp only [numsG, nums]
  have hQq : Q.card ≤ (numsG x C b x.μ').qmax := by rw [hQ]; omega
  have hρ : ∑ q ∈ Q, rhoV (posvM t q) ≤ (numsG x C b x.μ').Rpf := by
    have h5 := hK.2.2.2.1
    simp only [subTotG] at h5
    have e5 : ∑ g : Fin (JG x), ((Lsys b (rowsOf (P := params x) b) X).outer t).sub g (5 : Fin 11) =
        ∑ ς, rowAdd (rowM t ς) 5 + ∑ q, posAdd (posvM t q) 5 := subtotM t 5 (by decide)
    rw [e5] at h5
    have hr5 : ∀ Y : Row (keyData x C), rowAdd Y 5 = 0 := fun _ => rfl
    simp only [hr5, sum_const_zero, zero_add, posAdd5_eq hH] at h5
    have : ∑ q ∈ Q, rhoV (posvM t q) ≤ ∑ q, rhoV (posvM t q) := sum_le_sum_of_subset (subset_univ _)
    exact this.trans (by exact_mod_cast h5)
  have hMpf : (numsG x C b x.μ').Mpf = 2 * 10 * ((params x).h + 1) * (numsG x C b x.μ').qmax := rfl
  unfold ImaxG bpfG
  rw [hMpf]
  have := Nat.mul_le_mul_right A hQq
  rw [hA] at this ⊢
  nlinarith

/-- **The base kind of a locally valid kept term: length at most `I_max`.** -/
theorem main_base_len_le (hH : x.Hyp B C) {F : ℕ} {σE : ℤ × ℤ} {X : Expo.Cand (nPV x C b)}
    {t : (Lsys b (rowsOf (P := params x) b) X).Term} (hv : (Lsys b (rowsOf (P := params x) b) X).Valid t)
    (hK : KeptG x C b F σE ⟨X, (Lsys b (rowsOf (P := params x) b) X).outer t⟩) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b (rowsOf (P := params x) b) X).Chan => kindT γ.1.2.2 = 6),
      ((Lsys b (rowsOf (P := params x) b) X).outer t).len γ ≤ lTm x C b (numsG x C b x.μ') 6 :=
  (main_base_len t).trans ((main_baseW_le hH hv hK).trans (le_of_eq (by simp [lTm])))

/-- **Admissibility of a kept locally valid term of `ℒ_{𝔟,F,𝔛}`** whose record lies in `𝓡_𝔟`, given
the lengths of the kinds edge, assembly and array and the assembly weight. -/
theorem admM_of_kept'' (hH : x.Hyp B C) {F : ℕ} {σE : ℤ × ℤ} {X : Expo.Cand (nPV x C b)}
    {t : (Lsys b (rowsOf (P := params x) b) X).Term} (hv : (Lsys b (rowsOf (P := params x) b) X).Valid t)
    (hr : recOf (coresM t) ∈ recs (P := params x) b)
    (hK : KeptG x C b F σE ⟨X, (Lsys b (rowsOf (P := params x) b) X).outer t⟩)
    (hL : ∀ κ : Fin 8, (κ = 1 ∨ κ = 4 ∨ κ = 7) →
      ∑ γ ∈ univ.filter (fun γ : (Lsys b (rowsOf (P := params x) b) X).Chan => kindT γ.1.2.2 = κ),
        ((Lsys b (rowsOf (P := params x) b) X).outer t).len γ ≤ lTm x C b (numsG x C b x.μ') κ)
    (hW : ∑ γ : (Lsys b (rowsOf (P := params x) b) X).Chan,
        awG x γ.1.2.2 * ((Lsys b (rowsOf (P := params x) b) X).outer t).cnt γ ≤
      4 * ddG x * mTot (keyData x C) (params x)) :
    (Lsys b (rowsOf (P := params x) b) X).outer t ∈ admSetM x C b X := by
  refine admM_of_kept' hv hr hK (fun κ hκ => ?_) hW
  rcases hκ with h | h | h | h
  · exact hL κ (Or.inl h)
  · exact hL κ (Or.inr (Or.inl h))
  · subst h; exact main_base_len_le hH hv hK
  · exact hL κ (Or.inr (Or.inr h))

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.main_base_len
#print axioms PaperII.Batch8.G.BijG.main_baseW_le
#print axioms PaperII.Batch8.G.BijG.main_base_len_le
#print axioms PaperII.Batch8.G.BijG.admM_of_kept''
