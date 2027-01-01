/-
Paper II, Appendix A, Part G, `enc:trial-sum` (support): counts of indices, transcripts and code
tuples of the trial sum.
-/
import PaperII.Proofs.Enc8TrialTrunc
import PaperII.Proofs.Enc8Rows

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.Enc8Trial

open PaperII.Batch8.G Finset PaperII.Batch6 PaperII.Batch1

open Classical

variable {K : KeyData} {P : GParams} {ctr : ℕ} {b : ExtBranch K} {S : List (Row K)}

lemma req_card_le (hTr : TrBound K P ctr) {i : Idx K P S.length} (hi : i ∈ idxs P ctr b S) :
    i.req.card ≤ P.kstar + (Hb (P := P) b + S.length) := by
  obtain ⟨-, -, hM, -, hK2, -, -⟩ := (mem_idxs hTr).1 hi
  unfold Idx.req reqOf
  calc (i.1.2.1 ∪ univ.biUnion i.1.2.2).card ≤ i.1.2.1.card + (univ.biUnion i.1.2.2).card :=
        card_union_le _ _
    _ ≤ P.kstar + ∑ k, (i.1.2.2 k).card := by rw [hM]; exact Nat.add_le_add_left card_biUnion_le _
    _ ≤ _ := by omega

lemma req_sub (hTr : TrBound K P ctr) (hS : RowHyp (P := P) b S) {i : Idx K P S.length}
    (hi : i ∈ idxs P ctr b S) : i.req ⊆ G0 P b := by
  obtain ⟨-, hMG, -, hY, -, -, -⟩ := (mem_idxs hTr).1 hi
  intro p hp
  rcases mem_union.1 hp with hp | hp
  · exact hMG hp
  · obtain ⟨k, -, hk⟩ := mem_biUnion.1 hp
    exact (hS.2.1 _ (List.get_mem S k)).1 (hY k hk)

lemma card_TR_le (r : ORec K P) (M : Finset (Ps K)) (Y : Fin S.length → Finset (Ps K)) :
    (TR ctr b S r M Y).card ≤ 2 ^ (ctr * P.lam * (reqOf M Y).card) := by
  unfold TR
  rw [Fintype.card_piFinset]
  have : ∀ p, (if p ∈ reqOf M Y then Vr ctr b r p else {[]}).card ≤
      if p ∈ reqOf M Y then 2 ^ (ctr * P.lam) else 1 := fun p => by
    split_ifs
    · exact (card_le_card (filter_subset _ _)).trans (card_VT_le _)
    · simp
  refine (Finset.prod_le_prod' fun p _ => this p).trans (le_of_eq ?_)
  rw [Finset.prod_ite_mem, univ_inter, prod_const, ← pow_mul]

lemma card_recs_marks (hb : b ∈ extBranches K P) (ht : ∀ i, 1 ≤ P.t i) :
    (recs (P := P) b).card * ((G0 P b).powersetCard P.kstar).card ≤ 2 ^ Hb (P := P) b := by
  rw [card_powersetCard, Hb, pow_add]
  refine Nat.mul_le_mul ((Enc8RecCount.card_recs hb ht).trans (Nat.pow_le_pow_right (by norm_num) ?_))
    (((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by unfold M0; omega) _)).trans
      (Enc8RecCount.pow_le_two_pow_clog _ _))
  unfold Hrec; omega

lemma sum_rows_le (hS : RowHyp (P := P) b S) :
    ∑ k : Fin S.length, (S.get k).card ≤ Lmax (P := P) b := by
  calc ∑ k : Fin S.length, (S.get k).card ≤ ∑ _k : Fin S.length, dc (P := P) b :=
        sum_le_sum fun k _ => (hS.2.1 _ (List.get_mem S k)).2
    _ = S.length * dc (P := P) b := by simp
    _ ≤ nrw (P := P) b * dc (P := P) b := Nat.mul_le_mul_right _ hS.1
    _ = Lmax (P := P) b := rfl

/-- The number of indices. -/
lemma card_idxs_le (hb : b ∈ extBranches K P) (hP : P.Pos) (hTr : TrBound K P ctr)
    (hS : RowHyp (P := P) b S) {Ym q : ℕ} (hYm : Hb (P := P) b + S.length ≤ Ym) (hYm1 : 1 ≤ Ym)
    (hq : P.kstar + (Hb (P := P) b + S.length) ≤ q) :
    (idxs P ctr b S).card ≤ 2 ^ Hb (P := P) b *
      2 ^ ⌈(Ym : ℝ) * Real.logb 2 (Real.exp 1 * ((Lmax (P := P) b : ℝ) + Ym) / Ym)⌉₊ *
      2 ^ (ctr * P.lam * q) := by
  unfold idxs
  rw [card_sigma]
  have h1 : ∀ x ∈ (recs (P := P) b) ×ˢ ((G0 P b).powersetCard P.kstar) ×ˢ Ysel P b S,
      (TR ctr b S x.1 x.2.1 x.2.2).card ≤ 2 ^ (ctr * P.lam * q) := by
    intro x hx
    simp only [mem_product, mem_powersetCard, Ysel, mem_filter] at hx
    refine (card_TR_le _ _ _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ ?_))
    refine le_trans ?_ hq
    unfold reqOf
    calc (x.2.1 ∪ univ.biUnion x.2.2).card ≤ x.2.1.card + (univ.biUnion x.2.2).card :=
          card_union_le _ _
      _ ≤ P.kstar + ∑ k, (x.2.2 k).card := by
          rw [hx.2.1.2]; exact Nat.add_le_add_left card_biUnion_le _
      _ ≤ _ := by have := hx.2.2.2; omega
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, smul_eq_mul, card_product, card_product]
  refine Nat.mul_le_mul_right _ ?_
  rw [← mul_assoc]
  refine Nat.mul_le_mul (card_recs_marks hb hP.2.1) ?_
  refine (card_sel_le _ _).trans ?_
  exact choose_le_logterm (sum_rows_le hS) hYm hYm1

lemma sum_lam_le (hTr : TrBound K P ctr) {i : Idx K P S.length} (hi : i ∈ idxs P ctr b S) :
    ∑ y : i.ι, Codes.lamW (i.test y).2.2 ≤ i.req.card * (ctr * P.lam) := by
  rw [Fintype.sum_sigma]
  have : ∀ p : {p // p ∈ i.req}, ∑ j : Fin (i.ell p.1), Codes.lamW (i.test ⟨p, j⟩).2.2 ≤
      ctr * P.lam := by
    intro p
    obtain ⟨obs, bits, hrep, -⟩ := replay_of_idx hTr hi p.2
    have h := (hTr _ obs bits hrep).2
    rw [← obsOf_eq hrep] at h
    refine le_trans (le_of_eq ?_) h
    exact sum_get_cast (prefTests (obsOf P K (i.2 p.1))) rfl (fun e => Nat.clog 2 (2 * e.2.2))
  refine (sum_le_sum fun p _ => this p).trans (le_of_eq ?_)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_coe]

lemma card_ι_le (hK : K.Good) (hP : P.Pos) (hb : b ∈ extBranches K P) (hTr : TrBound K P ctr)
    (hS : RowHyp (P := P) b S) {i : Idx K P S.length} (hi : i ∈ idxs P ctr b S) :
    Fintype.card i.ι ≤ i.req.card * (2 * 10 * (P.h + 1)) := by
  rw [Fintype.card_sigma]
  have : ∀ p : {p // p ∈ i.req}, Fintype.card (Fin (i.ell p.1)) ≤ 2 * 10 * (P.h + 1) := by
    intro p
    obtain ⟨obs, bits, hrep, -⟩ := replay_of_idx hTr hi p.2
    have hr : i.1.1 ∈ recs (P := P) b := ((mem_idxs hTr).1 hi).1
    have h := (Enc8Transcript.transcriptM.1 K P hK hP b hb p.1 (req_sub hTr hS hi p.2) i.1.1 hr).2
      _ obs bits hrep
    rw [Fintype.card_fin]
    simp only [Idx.ell, obsOf_eq hrep]; exact h
  refine (sum_le_sum fun p _ => this p).trans (le_of_eq ?_)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_coe]

/-- The number of code tuples of an index. -/
lemma card_KS_le (hK : K.Good) (hP : P.Pos) (hb : b ∈ extBranches K P) (hTr : TrBound K P ctr)
    (R : ℕ) {i : Idx K P S.length} (hi : i ∈ idxs P ctr b S) :
    (KS R i).card ≤ 2 ^ (3 * R + ∑ y : i.ι, (2 * Codes.lamW (i.test y).2.2 + 1)) := by
  set N := Fintype.card i.ι
  let L : i.ι → ℕ := fun y => (i.test y).2.2
  let E : Fin N → Truncation.EqTest := fun x =>
    ⟨L (gφ i x), test_pos hK hP hTr hb hi (gφ i x), fun _ => false, fun _ => false⟩
  have h := (PaperII.Batch6.TruncCodesProof.encTruncCodesM.2 N E R).2.1
  have hcs := code_sum_gen (M := ℕ) (gφ i) L R (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hcs
  have hKS : (KS R i).card = ((Fintype.piFinset fun y => codesAll (L y)).filter
      (fun κ' => ∑ y, (κ' y).ρ ≤ R)).card := rfl
  rw [hKS, ← hcs]
  refine h.trans (le_of_eq ?_)
  congr 2
  exact Equiv.sum_comp (gφ i) (fun y => 2 * Codes.lamW (L y) + 1)

end PaperII.Batch8.G.Enc8Trial

#print axioms PaperII.Batch8.G.Enc8Trial.card_idxs_le
#print axioms PaperII.Batch8.G.Enc8Trial.card_KS_le
