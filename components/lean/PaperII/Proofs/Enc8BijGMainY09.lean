import PaperII.Proofs.Enc8BijGMainY08

/-! `enc:bijection` (Part G), vertex part: **the totals of the encoded vertex part** are the sums of
the additive quantities of `(primD y, compD y)` over the vertices `y` of `Γ(𝔟,𝔯)`. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

variable {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

/-- The additive quantities of primary and computed fields (as `vAdd`). -/
def vA (pc : PrimG x C × CompG b) (i : Fin 11) : ℤ :=
  match (i : ℕ), pc.1.own.code, pc.1.own.mb with
  | 0, some cd, false => cd.1.ρ
  | 1, some cd, false => Batch7.PF.cexp (wN x C) cd.1
  | 2, some cd, false => if cd.1.plus then 0 else 1
  | 3, _, _ => (pc.2.Fv : ℕ)
  | _, _, _ => 0

lemma vAdd_eq_vA {z : PV x C b} (val : VValG b z) (i : Fin 11) : vAdd val i = vA val.1 i := by
  unfold vAdd vA; rfl

lemma vAt_vpD_some (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) {z : PV x C b}
    {val : VValG b z} (h : vAt (vpD hb hr 𝔣 T tc) z = some val) :
    ∃ y, emb hb hr y = z ∧ val.1 = (primD hb hr 𝔣 T tc y, compD hb hr 𝔣 T tc y) := by
  unfold vAt at h
  split_ifs at h with h1 h2
  · exact vsD_some h
  · obtain ⟨y, hy, -, -, hw⟩ := pxD_val hc (cSh_of hT) (atP z (Decidable.of_not_not h1) h2)
    obtain rfl := Option.some.inj h
    exact ⟨y, hy, hw⟩

lemma vAt_vpD_emb (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) (y : Fin (CG b r).nV) :
    ∃ val, vAt (vpD hb hr 𝔣 T tc) (emb hb hr y) = some val ∧
      val.1 = (primD hb hr 𝔣 T tc y, compD hb hr 𝔣 T tc y) := by
  unfold vAt
  by_cases hk : pKind (emb hb hr y) = 1
  · have hk' : ¬ pKind (emb hb hr y) ≠ 1 := not_not.2 hk
    rw [dif_neg hk', dif_pos (Enc8PayloadG.pA_lt_of_kind1 hk)]
    obtain ⟨y', hy', -, -, hw⟩ := pxD_val hc (cSh_of hT)
      (atP (emb hb hr y) (Decidable.of_not_not hk') (Enc8PayloadG.pA_lt_of_kind1 hk))
    have : y' = y := emb_inj hb hr hy'
    subst this
    exact ⟨_, rfl, hw⟩
  · rw [dif_pos hk]
    exact vsD_emb hc (cSh_of hT) (z := ⟨emb hb hr y, rfl, hk⟩) rfl

/-- **The totals of the encoded vertex part.** -/
theorem vTot_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) (i : Fin 11) :
    vTot (vpD hb hr 𝔣 T tc) i =
      ∑ y : Fin (CG b r).nV, vA (primD hb hr 𝔣 T tc y, compD hb hr 𝔣 T tc y) i := by
  rw [vTot_eq_sum]
  have hsub : ∑ z, vAddO (vAt (vpD hb hr 𝔣 T tc) z) i =
      ∑ z ∈ univ.map (embO hb hr).toEmbedding, vAddO (vAt (vpD hb hr 𝔣 T tc) z) i := by
    refine (sum_subset (subset_univ _) fun z _ hz => ?_).symm
    cases hv : vAt (vpD hb hr 𝔣 T tc) z with
    | none => rfl
    | some val =>
      obtain ⟨y, rfl, -⟩ := vAt_vpD_some hc hT hv
      exact absurd (mem_map_of_mem _ (mem_univ y)) hz
  rw [hsub, sum_map]
  refine sum_congr rfl fun y _ => ?_
  obtain ⟨val, hv, hw⟩ := vAt_vpD_emb hc hT y (𝔣 := 𝔣) (tc := tc)
  simp only [RelEmbedding.coe_toEmbedding, embO_apply]
  rw [hv, vAddO_some, vAdd_eq_vA, hw]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.vTot_vpD
