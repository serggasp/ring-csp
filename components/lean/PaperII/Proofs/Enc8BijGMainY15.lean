import PaperII.Proofs.Enc8BijGMainY14

/-! `enc:bijection` (Part G), vertex part: **the relations at the test cells** of the encoded vertex
part are those of the item edges of the test pairs `(⊥, u)`: `aUG 𝔣 u = decide (rel_u = <)`. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

variable {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

lemma U_card_le_r' : x.U.card ≤ (keyData x C).r' := by
  have h := Batch7.Proofs.Bij.k_le_r' (x := x)
  have e : (keyData x C).r' = Batch7.PF.r' x := by
    simp only [KeyData.r', keyData, testsD, Batch7.PF.r']; exact List.length_map _
  rw [e]; exact h

/-- The relation of the item edge of a permanent port `2q` is `oc 𝔣 q`. -/
lemma ocG_recD_perm (q : ℕ) (hq : q < (keyData x C).r') :
    ocG (recD hb hr 𝔣 T tc ⟨(keyData x C).n + 2 * q, by
      have := (CG b r).nV_eq; have := nI_CG (b := b) (r := r); simp only [n_CG] at *; omega⟩).own =
      CopyData.oc 𝔣 ⟨q, by have := nI_CG (b := b) (r := r); omega⟩ := by
  set y : Fin (CG b r).nV := ⟨(keyData x C).n + 2 * q, _⟩ with hy
  have a1 : (keyData x C).n ≤ (y : ℕ) := by simp only [y]; omega
  have i1 : ((y : ℕ) - (keyData x C).n) / 2 = q := by simp only [y]; omega
  obtain ⟨k1, p1⟩ := pKind_emb_perm hb hr a1 (by rw [i1]; exact hq)
  have hd : desSlot (emb hb hr y) = some .item :=
    (desSlot_item_iff a1).2 (Or.inl ⟨k1, by rw [p1]; simp only [y]; omega⟩)
  have hI := nI_CG (b := b) (r := r)
  have hM := (CG b r).M1_eq
  have he : CG.cedge (CG b r) y .item = some ⟨2 * (CG b r).nI + q, by omega⟩ := by
    simp only [CG.cedge]; rw [dif_pos (by simp only [n_CG]; exact a1)]
    exact congrArg some (Fin.ext (by rw [Fin.val_mk, Fin.val_mk, n_CG, i1]))
  have hdes : desE hb hr y = some ⟨2 * (CG b r).nI + q, by omega⟩ := by
    unfold desE; rw [hd, Option.bind_some, he]
  rw [own_recD, hdes, Option.elim_some]
  unfold eiOf ocG CopyData.oc
  simp only
  have c1 : 2 * (CG b r).nI ≤ 2 * (CG b r).nI + q ∧ 2 * (CG b r).nI + q < 3 * (CG b r).nI := by omega
  rw [dif_pos c1, dif_pos c1]
  have hf : (⟨2 * (CG b r).nI + q - 2 * (CG b r).nI, by omega⟩ : Fin (CG b r).nI) = ⟨q, by omega⟩ :=
    Fin.ext (by simp only; omega)
  rw [hf]
  rfl

/-- **The relations at the test cells.** -/
theorem aUG_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) (u : Fin x.U.card) :
    aUG x C b r 𝔣 u = decide ((vpD hb hr 𝔣 T tc).2.2 u = .lt) := by
  have hU := U_card_le_r' (x := x) (C := C)
  have hI := nI_CG (b := b) (r := r)
  set q := (keyData x C).r' - x.U.card + (u : ℕ) with hqd
  have hq : q < (keyData x C).r' := by have := u.2; omega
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
  have hrel : (vpD hb hr 𝔣 T tc).2.2 u = CopyData.oc 𝔣 ⟨q, by omega⟩ := by
    show relD hb hr 𝔣 T tc u = _
    unfold relD
    rw [dif_pos (show 2 * q < 2 * (keyData x C).r' by omega)]
    rw [hzz]
    simp only
    rw [hw]
    have hp : (primD hb hr 𝔣 T tc y).own = (recD hb hr 𝔣 T tc y).own := by simp only [primD]
    rw [hp]
    exact ocG_recD_perm q hq
  rw [hrel]
  unfold aUG
  rw [dif_pos (show q < (CG b r).nI by omega)]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.aUG_vpD
