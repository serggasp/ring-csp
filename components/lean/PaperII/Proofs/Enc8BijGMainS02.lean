import PaperII.Proofs.Enc8BijGMainS01

/-! `enc:bijection` (Part G), vertex part: **the incoming edge payload of the encoded vertex part.**
For the encoded vertex part `vpD` and task cores holding the slots of `𝔯`, the *edge* payload that
the vertex `emb y` reads for its incoming edge (`edgeIn`) is the payload of the copied fields of
`recD y`: the sender (the even port of a test pair, the issuer's port of a retained arc, which names
`emb y` on the slots of its task, or the anchor `v - 1`) is the designated end `y0` of the edge and
holds these fields (`inc_eq_own`). So the computed copy of `emb y` is the received payload. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

lemma mate_mate {y : Fin (CG b r).nV} (h1 : (keyData x C).n ≤ (y : ℕ)) :
    CG.mate (CG b r) (CG.mate (CG b r) y) = y := by
  have hm := mate_val (r := r) h1
  have m1 : (keyData x C).n ≤ ((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) := by
    rw [hm]; split_ifs <;> omega
  apply Fin.ext
  rw [mate_val m1, hm]
  split_ifs <;> omega

lemma cnb_item {y y0 : Fin (CG b r).nV} (h : CG.cnb (CG b r) y .item = some y0) :
    (keyData x C).n ≤ (y : ℕ) ∧ y0 = CG.mate (CG b r) y := by
  simp only [CG.cnb] at h
  split_ifs at h with h1
  exact ⟨h1, (Option.some.inj h).symm⟩

set_option maxHeartbeats 1600000 in
/-- **The incoming edge payload of `emb y` in the encoded vertex part** is the payload of the copied
fields of `recD y`. -/
theorem edgeIn_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r))
    (cr : Fin (keyData x C).n → TaskCore x C) (hcr : ∀ w, (cr w).sl = fun i => r i w)
    {y : Fin (CG b r).nV} {s : ESlot} (hs : incSlot (emb hb hr y) = some s) :
    edgeIn (vpD hb hr 𝔣 T tc) cr (emb hb hr y) =
      some (payWordG s ((recD hb hr 𝔣 T tc y).inc.getD (EI.dflt x C))) := by
  obtain ⟨y0, s0, hnb, hdes, hk, hinc⟩ := inc_eq_own hb hr hs (𝔣 := 𝔣) (T := T) (tc := tc)
  rw [hinc, Option.getD_some]
  obtain ⟨val, hval, hv1⟩ := vAt_vpD_emb hc hT y0 (𝔣 := 𝔣) (tc := tc)
  have hown : val.1.1.own = (recD hb hr 𝔣 T tc y0).own := by rw [hv1]; rfl
  have hkind := pKind_emb hb hr y
  rcases incSlot_cases hs with ⟨rfl, ⟨hk1, hodd⟩ | ⟨hk2, hni⟩⟩ | ⟨rfl, hk0, hpa⟩
  · -- an odd permanent port
    obtain ⟨hy, rfl⟩ := cnb_item hnb
    have h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r' := by
      by_contra h2; rw [if_neg (by omega), if_neg h2] at hkind; omega
    have hp := pKind_emb_perm hb hr hy h2
    have hm := mate_val (r := r) hy
    have hodd' : ((y : ℕ) - (keyData x C).n) % 2 = 1 := by rw [hp.2] at hodd; exact hodd
    rw [if_neg (by omega)] at hm
    have m1 : (keyData x C).n ≤ ((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) := by omega
    have m2 : (((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) - (keyData x C).n) / 2 < (keyData x C).r' := by
      omega
    have hp' := pKind_emb_perm hb hr m1 m2
    have hpid : pidx b [1, pA (emb hb hr y) - 1, 0, 0, 0, 0, 0] =
        some (emb hb hr (CG.mate (CG b r) y)) := by
      have e : pkey (emb hb hr (CG.mate (CG b r) y)) = [1, pA (emb hb hr y) - 1, 0, 0, 0, 0, 0] := by
        rw [pkey_kind1 hp'.1, hp'.2, hp.2, hm]
        simp only [List.cons.injEq, and_true, true_and]; omega
      rw [← e]; exact pidx_pkeyY _
    unfold edgeIn
    simp only [hs, if_pos hk1, hpid, Option.bind_some, hval, Option.map_some, hown]
  · -- a hosted port that is not the issuer's port
    obtain ⟨hy, rfl⟩ := cnb_item hnb
    have h2 : (keyData x C).r' ≤ ((y : ℕ) - (keyData x C).n) / 2 := by
      by_contra h2; rw [if_neg (by omega), if_pos (by omega)] at hkind; omega
    have hih := item_host hb hr hy h2
    rw [if_neg hni] at hih
    have hm := mate_val (r := r) hy
    have m1 : (keyData x C).n ≤ ((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) := by
      rw [hm]; split_ifs <;> omega
    have m2 : (keyData x C).r' ≤ (((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) - (keyData x C).n) / 2 := by
      rw [hm]; split_ifs <;> omega
    have hiss : IsIssuerPort (emb hb hr (CG.mate (CG b r) y)) := issuerOf_iss hih
    have hih' := item_host hb hr m1 m2
    rw [if_pos hiss, mate_mate hy] at hih'
    have hk1 : pKind (emb hb hr y) ≠ 1 := by omega
    unfold edgeIn
    simp only [hs, if_neg hk1, hih, Option.bind_some, hval, hcr, pTask_emb, hih', if_true, hown]
  · -- an anchor `v > 0`
    have hy := (pKind_emb_eq0 hb hr y).1 hk0
    have hpa' := pA_emb_anchor hb hr hy
    have hy0 : y0 = ⟨(y : ℕ) - 1, by have := CopyData.nV_eq (CG b r); omega⟩ := by
      simp only [CG.cnb] at hnb
      rw [dif_pos (show (y : ℕ) < (CG b r).n ∧ 0 < (y : ℕ) from ⟨hy, by omega⟩)] at hnb
      exact (Option.some.inj hnb).symm
    have han := anchorOf_eq' hb hr (b := b) (r := r) (a := pA (emb hb hr y) - 1) (by omega)
    have he : (⟨pA (emb hb hr y) - 1, nV_ge_anchor _ (by omega)⟩ : Fin (CG b r).nV) = y0 := by
      rw [hy0]; apply Fin.ext; simp only; omega
    rw [he] at han
    unfold edgeIn
    simp only [hs, if_pos hpa, han, Option.bind_some, hval, Option.map_some, hown]
    exact congrArg some (payWordG_kind rfl _)

/-- **The copy of the encoded vertex part is the received payload.** -/
theorem copy_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r))
    (cr : Fin (keyData x C).n → TaskCore x C) (hcr : ∀ w, (cr w).sl = fun i => r i w)
    (y : Fin (CG b r).nV) (hs : incSlot (emb hb hr y) ≠ none) :
    (compD hb hr 𝔣 T tc y).copy.map Batch7.PF.BW.toL = edgeIn (vpD hb hr 𝔣 T tc) cr (emb hb hr y) := by
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hs
  rw [edgeIn_vpD hc hT cr hcr hs]
  simp only [compD, hs, Option.map_some, bwOf_payWordG]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.edgeIn_vpD
#print axioms PaperII.Batch8.G.BijG.copy_vpD
