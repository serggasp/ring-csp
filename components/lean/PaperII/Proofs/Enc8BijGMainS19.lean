import PaperII.Proofs.Enc8BijGMainS18
import PaperII.Proofs.Enc8BijGMainY15
import PaperII.Proofs.Enc7BijCells
import PaperII.Proofs.Enc7Rounding

/-! `enc:bijection` (Part G), vertex part, soundness: **the constraint and test cells of the encoded
term.** The *outcome* payload of the port cell `2q` of the encoded vertex part is the two-bit word of
`oc 𝔣 q` (`outcome_pay`), so a cell receives exactly the relations `oc 𝔣 t` of its test pairs
(`rcv_outcome`). (C3) at a constraint cell `c` is `ϖ_c(𝔣) = 1`, which follows from `ϖ(𝔣) = 1`
since every factor lies in `{0, 1}` under `x.Hyp B C` (`varpi_factor`, `conChk_vpD`); (C4) at a
test cell holds since its relation is read off the same port cell (`testChk_vpD`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {S : List (Row (keyData x C))}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

lemma q_lt_nI {q : ℕ} (hq : q < (keyData x C).r') : q < (CG b r).nI := by
  have := nI_CG (b := b) (r := r); omega

/-- **The *outcome* payload of the port cell `2q`** of the encoded vertex part. -/
lemma outcome_pay (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) {m : ℕ}
    (q : Fin (keyData x C).r') :
    payM b m (.outcome q) (pxD hb hr 𝔣 T tc (2 * (q : ℕ))) =
      some (Batch7.PF.relWord (CopyData.oc 𝔣 ⟨q, q_lt_nI q.2⟩)) := by
  have hI := nI_CG (b := b) (r := r)
  have hq := q.2
  have hV := (CG b r).nV_eq
  rw [n_CG] at hV
  have hyl : (keyData x C).n + 2 * (q : ℕ) < (CG b r).nV := by omega
  set y : Fin (CG b r).nV := ⟨(keyData x C).n + 2 * (q : ℕ), hyl⟩ with hy
  have a1 : (keyData x C).n ≤ (y : ℕ) := by simp only [y]; omega
  have i1 : ((y : ℕ) - (keyData x C).n) / 2 = q := by simp only [y]; omega
  obtain ⟨k1, p1⟩ := pKind_emb_perm hb hr a1 (by rw [i1]; exact hq)
  have p1' : pA (emb hb hr y) = 2 * (q : ℕ) := by rw [p1]; simp only [y]; omega
  obtain ⟨zz, hzz, hz1⟩ := portV_eq k1 p1'
  obtain ⟨y', hy', -, -, hw⟩ := pxD_val hc (cSh_of hT) zz
  have : y' = y := emb_inj hb hr (hy'.trans hz1)
  subst this
  show (portV (b := b) (2 * (q : ℕ))).map (fun zz => Batch7.PF.relWord
    (ocG (pxD hb hr 𝔣 T tc (2 * (q : ℕ)) zz).1.1.own)) = _
  rw [hzz, Option.map_some, hw]
  have hp : (primD hb hr 𝔣 T tc y).own = (recD hb hr 𝔣 T tc y).own := by simp only [primD]
  rw [hp, ocG_recD_perm (q : ℕ) hq]

/-- **The relation received on an *outcome* link** at the destination cell of its test pair. -/
lemma rcv_outcome (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r))
    (τ' : TrialTerm (keyData x C) (params x) S) (q : Fin (keyData x C).r')
    {d : DestG x} (hd : testDest (x := x) (q : ℕ) = some d) :
    rcvM (tD hb 𝔣 T tc hr τ') (destCellG (b := b) (m := S.length) (q : ℕ)) (.outcome q) =
      some (Batch7.PF.relWord (CopyData.oc 𝔣 ⟨q, q_lt_nI q.2⟩)) := by
  have h1 : OKpot S (RL.outcome (b := b) q) := by
    show (testDest (x := x) (q : ℕ)).isSome; rw [hd]; rfl
  have h2 : rcvR (RL.outcome (b := b) (m := S.length) q) ≠ sndR (RL.outcome q) := by
    show destCellG (q : ℕ) ≠ _
    unfold destCellG; rw [hd]; cases d <;> simp [sndR]
  rw [rcvM_eq, if_pos ⟨⟨h1, h2⟩, rfl⟩]
  exact outcome_pay hc hT q

lemma testsD_len_le : (testsD x).length ≤ (CG b r).nI := by
  have := nI_CG (b := b) (r := r)
  have e : (keyData x C).r' = (testsD x).length := r'_eqG x C
  omega

/-- **Every factor `ϖ_c(𝔣)` is `1`** if `ϖ(𝔣) = 1`, under `x.Hyp B C` (the factors lie in `{0,1}`). -/
lemma varpi_factor (hH : x.Hyp B C) (hv : varpiG x C b r 𝔣 = 1) (c : Fin (NF.I1 x).further.length) :
    Batch7.PF.varpiRel (Fin.cast rfl c : Fin (Batch7.PF.nc x))
      (fun t => CopyData.oc 𝔣 ⟨t, lt_of_lt_of_le t.2 testsD_len_le⟩) = 1 := by
  unfold varpiG at hv
  set F : Fin (NF.I1 x).further.length → ℚ := fun c =>
    let cc := (NF.I1 x).further.get c
    let ts := (List.finRange (testsD x).length).filter fun t => ((testsD x).get t).2.2 = Sum.inl c
    if h : ∃ bb ∈ scopeBox cc.scope (NF.lo1 x) (NF.hi1 x), ∀ t ∈ ts,
        ∀ (h1 : ((testsD x).get t).1 ∈ cc.scope) (h2 : ((testsD x).get t).2.1 ∈ cc.scope),
          ∀ (ht : (t : ℕ) < (copyData x C b r).nI),
            relOfG (bb ⟨_, h1⟩) (bb ⟨_, h2⟩) = CopyData.oc 𝔣 ⟨t, ht⟩
    then cc.f h.choose else 0 with hF
  have hne : F c ≠ 0 := by
    intro h0
    have : (∏ c, F c) = 0 := Finset.prod_eq_zero (Finset.mem_univ c) h0
    rw [this] at hv; exact zero_ne_one hv
  have hF1 : F c = 1 := by
    revert hne
    simp only [hF]
    split_ifs with hh
    · intro hne
      rcases PaperII.Batch7.Proofs.cons01 x hH _ (List.get_mem _ _) _ hh.choose_spec.1 with e | e
      · exact absurd e hne
      · exact e
    · intro hne; exact absurd rfl hne
  rw [← hF1]
  simp only [hF]
  unfold Batch7.PF.varpiRel
  dsimp only
  have hPQ : (fun bb => bb ∈ scopeBox ((NF.I1 x).further.get c).scope (NF.lo1 x) (NF.hi1 x) ∧
      ∀ t ∈ (List.finRange (testsD x).length).filter (fun t => ((testsD x).get t).2.2 = Sum.inl c),
        ∀ (h1 : ((testsD x).get t).1 ∈ ((NF.I1 x).further.get c).scope)
          (h2 : ((testsD x).get t).2.1 ∈ ((NF.I1 x).further.get c).scope),
          ∀ (ht : (t : ℕ) < (copyData x C b r).nI),
            relOfG (bb ⟨_, h1⟩) (bb ⟨_, h2⟩) = CopyData.oc 𝔣 ⟨t, ht⟩) =
      (fun bb => bb ∈ scopeBox ((Batch7.PF.cons1 x).get (Fin.cast rfl c)).scope (NF.lo1 x) (NF.hi1 x) ∧
      ∀ t ∈ Batch7.PF.testsOfCon (Fin.cast rfl c : Fin (Batch7.PF.nc x)),
        ∀ (h1 : ((Batch7.PF.tests x).get t).1 ∈ ((Batch7.PF.cons1 x).get (Fin.cast rfl c)).scope)
          (h2 : ((Batch7.PF.tests x).get t).2.1 ∈ ((Batch7.PF.cons1 x).get (Fin.cast rfl c)).scope),
          Batch7.PF.relOf (bb ⟨_, h1⟩) (bb ⟨_, h2⟩) =
            CopyData.oc 𝔣 ⟨t, lt_of_lt_of_le t.2 testsD_len_le⟩) := by
    funext bb
    apply propext
    constructor
    · rintro ⟨hb, hh⟩
      exact ⟨hb, fun t ht h1 h2 => hh t
        (List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (Finset.mem_filter.1 ht).2⟩) h1 h2 _⟩
    · rintro ⟨hb, hh⟩
      exact ⟨hb, fun t ht h1 h2 _ => hh t
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, of_decide_eq_true (List.mem_filter.1 ht).2⟩) h1 h2⟩
  split_ifs with h3 h1 h1
  · exact congrArg ((NF.I1 x).further.get c).f (Batch7.Proofs.Bij.choose_congr hPQ.symm h3 h1)
  · exfalso; exact h1 (hPQ ▸ h3)
  · exfalso; exact h3 (hPQ.symm ▸ h1)
  · rfl

/-- (C3) **at a constraint cell of the encoded term.** -/
theorem conChk_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) (hH : x.Hyp B C)
    (hv : varpiG x C b r 𝔣 = 1) (τ' : TrialTerm (keyData x C) (params x) S)
    (c : Fin (NF.I1 x).further.length) :
    let t := tD hb 𝔣 T tc hr τ'
    ChkM b S (XN hb hr 𝔣 T) (.inr (.inr (.inl c))) (t (.inr (.inr (.inl c))))
      (rcvM t (.inr (.inr (.inl c)))) := by
  intro t
  have hrel : ∀ t' ∈ Batch7.PF.testsOfCon (Fin.cast rfl c : Fin (Batch7.PF.nc x)),
      relAt (rcvM t (.inr (.inr (.inl c)))) t' =
        some (CopyData.oc 𝔣 ⟨t', lt_of_lt_of_le t'.2 testsD_len_le⟩) := by
    intro t' ht'
    have hd : testDest (x := x) ((Fin.cast (r'_eqG x C).symm t' : Fin (keyData x C).r') : ℕ) =
        some (Sum.inl c) := by
      rw [Enc8PayloadG.testDest_eq]
      exact congrArg some (Finset.mem_filter.1 ht').2
    have hδ : destCellG (b := b) (m := S.length)
        ((Fin.cast (r'_eqG x C).symm t' : Fin (keyData x C).r') : ℕ) = .inr (.inr (.inl c)) := by
      unfold destCellG; rw [hd]
    unfold relAt
    rw [← hδ, rcv_outcome hc hT τ' _ hd, Option.bind_some, Batch7.Proofs.Bij.relOfWord_relWord]
    rfl
  refine ⟨fun t' ht' => by rw [hrel t' ht']; rfl, ?_⟩
  show Batch7.PF.varpiRel (Fin.cast rfl c : Fin (Batch7.PF.nc x))
    (fun t' => (relAt (rcvM t (.inr (.inr (.inl c)))) t').getD .eq) = 1
  rw [Batch7.Proofs.Bij.varpiRel_congr _
    (rel' := fun t' => CopyData.oc 𝔣 ⟨t', lt_of_lt_of_le t'.2 testsD_len_le⟩)
    (fun t' ht' => by rw [hrel t' ht']; rfl)]
  exact varpi_factor hH hv c

lemma qU_lt (u : Fin x.U.card) : (keyData x C).r' - x.U.card + (u : ℕ) < (keyData x C).r' := by
  have hU := U_card_le_r' (x := x) (C := C); have := u.2; omega

/-- The relation of the encoded vertex part at a test cell. -/
lemma relD_eq (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) (u : Fin x.U.card) :
    relD hb hr 𝔣 T tc u = CopyData.oc 𝔣 ⟨(keyData x C).r' - x.U.card + (u : ℕ), q_lt_nI (qU_lt u)⟩ := by
  have hI := nI_CG (b := b) (r := r)
  set q := (keyData x C).r' - x.U.card + (u : ℕ) with hqd
  have hq : q < (keyData x C).r' := qU_lt u
  have hV := (CG b r).nV_eq
  rw [n_CG] at hV
  have hyl : (keyData x C).n + 2 * q < (CG b r).nV := by omega
  set y : Fin (CG b r).nV := ⟨(keyData x C).n + 2 * q, hyl⟩ with hy
  have a1 : (keyData x C).n ≤ (y : ℕ) := by simp only [y]; omega
  have i1 : ((y : ℕ) - (keyData x C).n) / 2 = q := by simp only [y]; omega
  obtain ⟨k1, p1⟩ := pKind_emb_perm hb hr a1 (by rw [i1]; exact hq)
  have p1' : pA (emb hb hr y) = 2 * q := by rw [p1]; simp only [y]; omega
  obtain ⟨zz, hzz, hz1⟩ := portV_eq k1 p1'
  obtain ⟨y', hy', -, -, hw⟩ := pxD_val hc (cSh_of hT) zz
  have : y' = y := emb_inj hb hr (hy'.trans hz1)
  subst this
  unfold relD
  rw [dif_pos (show 2 * q < 2 * (keyData x C).r' by omega)]
  rw [hzz]
  simp only
  rw [hw]
  have hp : (primD hb hr 𝔣 T tc y).own = (recD hb hr 𝔣 T tc y).own := by simp only [primD]
  rw [hp]
  exact ocG_recD_perm q hq

lemma testDest_U (u : Fin x.U.card) :
    testDest (x := x) ((keyData x C).r' - x.U.card + (u : ℕ)) = some (Sum.inr u) := by
  have e : (keyData x C).r' = (testsD x).length := r'_eqG x C
  have hl : (Batch7.PF.tests x).length - Batch7.PF.k x + (u : ℕ) < (Batch7.PF.tests x).length := by
    have := qU_lt (C := C) u; rw [e] at this; exact this
  have h3 := Batch7.Proofs.Count.tests_get_U (x := x) u hl
  unfold testDest
  have hi : (keyData x C).r' - x.U.card + (u : ℕ) = (Batch7.PF.tests x).length - Batch7.PF.k x + (u : ℕ) := by
    rw [e]; rfl
  show ((Batch7.PF.tests x)[(keyData x C).r' - x.U.card + (u : ℕ)]?).map (fun e => e.2.2) = _
  rw [hi, List.getElem?_eq_getElem hl]
  simp only [Option.map_some]
  have h4 := congrArg (fun e => e.2.2) h3
  simp only [List.get_eq_getElem] at h4
  exact congrArg some h4

/-- (C4) **at a test cell of the encoded term.** -/
theorem testChk_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r))
    (τ' : TrialTerm (keyData x C) (params x) S) (u : Fin x.U.card) :
    let t := tD hb 𝔣 T tc hr τ'
    ChkM b S (XN hb hr 𝔣 T) (.inr (.inr (.inr (.inl u)))) (t (.inr (.inr (.inr (.inl u)))))
      (rcvM t (.inr (.inr (.inr (.inl u))))) := by
  intro t
  have h := qU_lt (C := C) u
  simp only [ChkM]
  rw [dif_pos h]
  have hd := testDest_U (C := C) u
  have hδ : destCellG (b := b) (m := S.length) ((keyData x C).r' - x.U.card + (u : ℕ)) =
      .inr (.inr (.inr (.inl u))) := by
    unfold destCellG; rw [hd]
  have hro := rcv_outcome (hb := hb) (hr := hr) (𝔣 := 𝔣) (tc := tc) hc hT τ' ⟨_, h⟩ hd
  rw [hδ] at hro
  rw [hro, Option.bind_some, Batch7.Proofs.Bij.relOfWord_relWord]
  show _ = some (relD hb hr 𝔣 T tc u)
  rw [relD_eq hc hT u]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.conChk_vpD
#print axioms PaperII.Batch8.G.BijG.testChk_vpD
