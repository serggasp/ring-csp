import PaperII.Proofs.Enc8BijGMainY06

/-! `enc:bijection` (Part G), vertex part: **the assembly bounds of the encoded vertex part.** Every
present vertex of `vpD` is an image `emb y` carrying `compA` (`AsmVP`), so the assembly weight is at
most `4𝔡 m_tot`, and the assembly length is at most `lTm 4` under the record budget. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

variable {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

/-- Every present vertex of `vpD` is an image of a vertex of `Γ(𝔟,𝔯)` with the computed fields
`compA`. -/
theorem asmVP_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) :
    AsmVP hb hr 𝔣 T (rwD hb hr 𝔣 T tc) (vpD hb hr 𝔣 T tc) := by
  intro z val hv
  unfold vAt at hv
  split_ifs at hv with h1 h2
  · obtain ⟨y, hy, hw⟩ := vsD_some hv
    exact ⟨y, cpD hb hr 𝔣 T tc y, hy.symm, by rw [hw, compD_eq]⟩
  · obtain ⟨y, hy, -, -, hw⟩ := pxD_val hc (cSh_of hT) (atP z (Decidable.of_not_not h1) h2)
    refine ⟨y, cpD hb hr 𝔣 T tc y, hy.symm, ?_⟩
    obtain rfl := Option.some.inj hv
    show (pxD hb hr 𝔣 T tc _ (atP z (Decidable.of_not_not h1) h2)).1.2 = _
    rw [hw, compD_eq]

/-- **The assembly weight bound** for the encoded vertex part. -/
theorem asmWt_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) :
    asmWt b (vpD hb hr 𝔣 T tc) ≤ 4 * ddG x * mTot (keyData x C) (params x) :=
  asmData_wt hT (asmVP_vpD hc hT)

/-- **The assembly length bound** for the encoded vertex part, under the record budget. -/
theorem asmLen_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r))
    (hB : ∑ y : Fin (CG b r).nV, ((rwD hb hr 𝔣 T tc (emb hb hr y)).toL.length + 3) ≤
      Vmax (keyData x C) (params x) * (r0G x C + 3) +
      3 * cidG x C b * (params x).lam * mTot (keyData x C) (params x) + 2 * btrG x C (numsG x C b x.μ')) :
    asmLen b (vpD hb hr 𝔣 T tc) ≤ lTm x C b (numsG x C b x.μ') 4 :=
  asmData_len_lTm hT (asmVP_vpD hc hT) hB

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.asmWt_vpD
#print axioms PaperII.Batch8.G.BijG.asmLen_vpD
