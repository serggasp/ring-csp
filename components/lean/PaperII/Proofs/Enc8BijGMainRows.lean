import PaperII.Proofs.Enc8BijGMainAsm
import PaperII.Proofs.Enc8BijGTrKept
import PaperII.Proofs.Enc8BijGMainHalf

/-! `enc:bijection` (Part G): **the rows and the positions of a kept term of `ℒ_{𝔟,F,𝔛}`.** The
totals of the coordinates `4` (marks) and `8` (`|Y_ς|`) of a term are the number of mark bits and
`Σ_ς |Y_ς|`; for kept outer data they are below `k_*` and at most `Y_max`. In a locally valid
term, by (T), a position carries a transcript only if its mark bit is set or it receives a
*request* link, which a row `ς` sends only to the positions of `Y_ς`; so at most
`k_* - 1 + Y_max = q_max` positions carry a transcript. These are the first two conditions of
`AdmRest`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}
  {X : Expo.Cand (nPV x C b)}

lemma vAdd_high {z : PV x C b} (val : VValG b z) (i : Fin 11) (hi : 4 ≤ (i : ℕ)) : vAdd val i = 0 := by
  unfold vAdd
  split <;> simp_all <;> omega

/-- The totals of the coordinates `i ≥ 4` of a term of `ℒ_{𝔟,F,𝔛}`: rows and positions. -/
lemma subtotM (t : (Lsys b S X).Term) (i : Fin 11) (hi : 4 ≤ (i : ℕ)) :
    ∑ g, ((Lsys b S X).outer t).sub g i =
      ∑ ς : Fin S.length, rowAdd (rowM t ς) i + ∑ q : Fin (M0 (params x) b), posAdd (posvM t q) i := by
  refine (subtot_eq (Lsys b S X) t i).trans ?_
  change ∑ δ : GCell x C b S.length, addM b S.length δ (t δ) i = _
  simp only [Fintype.sum_sum_type]
  have h1 : ∑ v : Fin (keyData x C).n, addM b S.length (.inl v) (t (.inl v)) i = 0 := by
    refine sum_eq_zero fun v _ => ?_
    simp only [addM]
    refine sum_eq_zero fun a _ => ?_
    split
    · exact vAdd_high _ i hi
    · rfl
  have h2 : ∑ q : Fin (2 * (keyData x C).r'), addM b S.length (.inr (.inl q)) (t (.inr (.inl q))) i = 0 := by
    refine sum_eq_zero fun q _ => ?_
    simp only [addM]
    split
    · exact vAdd_high _ i hi
    · rfl
  rw [h1, h2]
  simp only [addM, Finset.sum_const_zero, zero_add]
  rfl

/-- **For kept outer data: `Σ|Y_ς| ≤ Y_max`, and fewer than `k_*` marks.** -/
theorem kept_rows_marks {F : ℕ} {σE : ℤ × ℤ} {X : Expo.Cand (nPV x C b)}
    {t : (Lsys b (rowsOf (P := params x) b) X).Term}
    (hK : KeptG x C b F σE ⟨X, (Lsys b (rowsOf (P := params x) b) X).outer t⟩) :
    ∑ ς, (rowM t ς).card ≤ (numsG x C b x.μ').Ymax ∧
      (univ.filter fun q => (posvM t q).1 = true).card < (params x).kstar := by
  obtain ⟨-, -, h8, -, h4, -⟩ := hK
  simp only [subTotG] at h8 h4
  have e8 : ∑ g : Fin (JG x), ((Lsys b (rowsOf (P := params x) b) X).outer t).sub g (8 : Fin 11) =
      ∑ ς, rowAdd (rowM t ς) 8 + ∑ q, posAdd (posvM t q) 8 := subtotM t 8 (by decide)
  have e4 : ∑ g : Fin (JG x), ((Lsys b (rowsOf (P := params x) b) X).outer t).sub g (4 : Fin 11) =
      ∑ ς, rowAdd (rowM t ς) 4 + ∑ q, posAdd (posvM t q) 4 := subtotM t 4 (by decide)
  rw [e8] at h8
  rw [e4] at h4
  have hr8 : ∀ Y : Row (keyData x C), rowAdd Y 8 = (Y.card : ℤ) := fun _ => rfl
  have hp8 : ∀ pv : PosV x C, posAdd pv 8 = 0 := fun _ => rfl
  have hr4 : ∀ Y : Row (keyData x C), rowAdd Y 4 = 0 := fun _ => rfl
  have hp4 : ∀ pv : PosV x C, posAdd pv 4 = if pv.1 then 1 else 0 := fun pv => (posAdd_eq pv).1
  simp only [hr8, hp8, hr4, hp4, sum_const_zero, add_zero, zero_add] at h8 h4
  refine ⟨by exact_mod_cast h8, ?_⟩
  rw [Finset.sum_boole] at h4
  exact_mod_cast h4

/-- **In a locally valid term, the positions with a transcript are marked or requested by a row.** -/
theorem card_trans_le {t : (Lsys b S X).Term} (hv : (Lsys b S X).Valid t) :
    (univ.filter fun q => ((posvM t q).2).isSome).card ≤
      (univ.filter fun q => (posvM t q).1 = true).card + ∑ ς, (rowM t ς).card := by
  set Mk := univ.filter fun q : Fin (M0 (params x) b) => (posvM t q).1 = true
  set Rq := univ.filter fun q : Fin (M0 (params x) b) => ∃ ς, posOf b q ∈ rowM t ς
  have hsub : (univ.filter fun q => ((posvM t q).2).isSome) ⊆ Mk ∪ Rq := by
    intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    have hP := ((validM_iff t).1 hv (.inr (.inr (.inr (.inr (.inr q)))))).1
    rcases hP.1 hq with hm | ⟨ς, hς⟩
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hm⟩)
    · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ς, ?_⟩)
      unfold rcvM at hς
      split_ifs at hς with hok
      · have hp : (payRow q (rowM t ς)).isSome := hς
        simp only [payRow] at hp
        split_ifs at hp with hm
        · exact hm
        · simp at hp
      · simp at hς
  have hR : Rq.card ≤ ∑ ς, (rowM t ς).card := by
    rw [← card_image_of_injective Rq Enc8PayloadG.posOf_inj]
    refine (card_le_card ?_).trans card_biUnion_le
    intro p hp
    simp only [Rq, mem_image, mem_filter, mem_univ, true_and] at hp
    obtain ⟨q, ⟨ς, hς⟩, rfl⟩ := hp
    exact mem_biUnion.2 ⟨ς, mem_univ _, hς⟩
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hR _))

/-- **Admissibility of a kept locally valid term of `ℒ_{𝔟,F,𝔛}`** whose record lies in `𝓡_𝔟`, given
the lengths of the kinds edge, copy, assembly, base and array and the assembly weight. -/
theorem admM_of_kept {F : ℕ} {σE : ℤ × ℤ} {X : Expo.Cand (nPV x C b)}
    {t : (Lsys b (rowsOf (P := params x) b) X).Term} (hv : (Lsys b (rowsOf (P := params x) b) X).Valid t)
    (hr : recOf (coresM t) ∈ recs (P := params x) b)
    (hK : KeptG x C b F σE ⟨X, (Lsys b (rowsOf (P := params x) b) X).outer t⟩)
    (hL : ∀ κ : Fin 8, (κ = 1 ∨ κ = 2 ∨ κ = 4 ∨ κ = 6 ∨ κ = 7) →
      ∑ γ ∈ univ.filter (fun γ : (Lsys b (rowsOf (P := params x) b) X).Chan => kindT γ.1.2.2 = κ),
        ((Lsys b (rowsOf (P := params x) b) X).outer t).len γ ≤ lTm x C b (numsG x C b x.μ') κ)
    (hW : ∑ γ : (Lsys b (rowsOf (P := params x) b) X).Chan,
        awG x γ.1.2.2 * ((Lsys b (rowsOf (P := params x) b) X).outer t).cnt γ ≤
      4 * ddG x * mTot (keyData x C) (params x)) :
    (Lsys b (rowsOf (P := params x) b) X).outer t ∈ admSetM x C b X := by
  obtain ⟨hY, hM⟩ := kept_rows_marks hK
  have hQ := card_trans_le hv
  refine admM_of hv hr ⟨hY, ?_, main_asm_cnt hv hr, hL, hW⟩
  have : (numsG x C b x.μ').qmax = (params x).kstar - 1 + (numsG x C b x.μ').Ymax := by
    simp only [numsG, nums]
  omega

variable (x C) in
/-- **An encoding of the valid final terms** with the properties of the proof of `enc:bijection`
(Part G), admissibility reduced to the lengths of the kinds edge, copy, assembly, base and array
and the assembly weight. -/
def MainEncK (b : ExtBranch (keyData x C)) (F : ℕ) (σE : ℤ × ℤ)
    (enc : FinalTerm x C b → Σ X : Expo.Cand (nPV x C b), (Lsys b (rowsOf (P := params x) b) X).Term) :
    Prop :=
  (∀ τ ∈ SL b (nuPot x C b) (numsG x C b x.μ') F σE,
    (enc τ).1 ∈ candSetG x C b ∧
    (Lsys b (rowsOf (P := params x) b) (enc τ).1).Valid (enc τ).2 ∧
    recOf (coresM (enc τ).2) ∈ recs (P := params x) b ∧
    (∀ κ : Fin 8, (κ = 1 ∨ κ = 2 ∨ κ = 4 ∨ κ = 6 ∨ κ = 7) →
      ∑ γ ∈ univ.filter (fun γ : (Lsys b (rowsOf (P := params x) b) (enc τ).1).Chan =>
        kindT γ.1.2.2 = κ), ((Lsys b (rowsOf (P := params x) b) (enc τ).1).outer (enc τ).2).len γ ≤
        lTm x C b (numsG x C b x.μ') κ) ∧
    ∑ γ : (Lsys b (rowsOf (P := params x) b) (enc τ).1).Chan,
        awG x γ.1.2.2 * ((Lsys b (rowsOf (P := params x) b) (enc τ).1).outer (enc τ).2).cnt γ ≤
      4 * ddG x * mTot (keyData x C) (params x) ∧
    KeptG x C b F σE ⟨(enc τ).1, (Lsys b (rowsOf (P := params x) b) (enc τ).1).outer (enc τ).2⟩ ∧
    aUG x C b τ.r τ.f = (Lsys b (rowsOf (P := params x) b) (enc τ).1).out (enc τ).2) ∧
  Set.InjOn enc (SL b (nuPot x C b) (numsG x C b x.μ') F σE) ∧
  ∀ p ∈ TRG b F σE, ∃ τ ∈ SL b (nuPot x C b) (numsG x C b x.μ') F σE, enc τ = p

/-- **The first half of `enc:bijection` from an encoding with `MainEncK`.** -/
theorem main_half_ofK {F : ℕ} {σE : ℤ × ℤ}
    {enc : FinalTerm x C b → Σ X : Expo.Cand (nPV x C b), (Lsys b (rowsOf (P := params x) b) X).Term}
    (h : MainEncK x C b F σE enc) (A : (Fin x.U.card → Bool) → ℕ) :
    (NfinNu b (nuPot x C b) (numsG x C b x.μ') F A σE : ℤ) =
      ∑ o ∈ (outerSetG x C b).filter (KeptG x C b F σE), (Qo o).ZA A := by
  obtain ⟨hE, hI, hS⟩ := h
  refine lhs_main b F σE A enc ⟨fun τ hτ => ?_, hI, fun p hp => ?_⟩ fun τ hτ => ?_
  · obtain ⟨hX, hv, hr, hL, hW, hk, -⟩ := hE τ hτ
    simp only [TRG, coe_sigma, Set.mem_sigma_iff, mem_coe, coe_filter, mem_univ, true_and,
      Set.mem_setOf_eq]
    exact ⟨hX, hv, admM_of_kept hv hr hk hL hW, hk⟩
  · obtain ⟨τ, hτ, e⟩ := hS p hp
    exact ⟨τ, hτ, e⟩
  · rw [(hE τ hτ).2.2.2.2.2.2]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.kept_rows_marks
#print axioms PaperII.Batch8.G.BijG.card_trans_le
#print axioms PaperII.Batch8.G.BijG.admM_of_kept
#print axioms PaperII.Batch8.G.BijG.main_half_ofK
