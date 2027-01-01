import PaperII.Proofs.Enc8BijGMainS11

/-! `enc:bijection` (Part G), vertex part: **(C7) at a host, the free count.** With the view of the
genuine records on `out_z`, `F_z = F_loc` computed in the view (`c7F_vpD`). -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

set_option linter.constructorNameAsVariable false in
/-- **(C7) at a host, `F_z`**: for the view of (C7), `F_z = F_loc` of `out_z` in the view. -/
theorem c7F_vpD (hT : T ∈ CopyData.STC (CG b r)) (y : Fin (CG b r).nV)
    (hz : emb hb hr y ∈ (XN hb hr 𝔣 T).hosts) {vw : ViewG x C b}
    (hag : ViewAg (hb := hb) (hr := hr) (𝔣 := 𝔣) (T := T) ((asmA hb hr 𝔣 T).S y) vw)
    (hpc : (asmA hb hr 𝔣 T).S y = Expo.pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y) :
    let c := compD hb hr 𝔣 T tc y
    let z := emb hb hr y
    (c.Fv : ℕ) = FlocLocN (DG x C) vw.fr (Expo.restr vw.grT (c.out z)) (c.out z)
      (termsAtN (XN hb hr 𝔣 T) z) := by
  intro c z
  have hy := (asmData_host_iff y).1 hz
  have hP : c.out z = Tr.sm (embO hb hr) ((asmA hb hr 𝔣 T).S y) := out_compD hT y
  have hc : c = compA hb hr 𝔣 T (rwD hb hr 𝔣 T tc) (cpD hb hr 𝔣 T tc y) y := compD_eq y
  rw [hP]
  rw [hc] at hP ⊢
  rw [← hP]
  refine asmData_Fv_flocLocN hT _ _ hy vw.fr _ ?_ ?_ ?_
  · intro a ha c' hc'
    rw [hP, CentroidsProof.restr_adj, ← embO_apply hb hr a, ← embO_apply hb hr c', Tr.mem_sm, Tr.mem_sm,
      embO_apply, embO_apply]
    rw [← hpc] at ha hc'
    rw [hag.adjT a ha c']
    exact ⟨fun h => h.1, fun h => ⟨h, ha, hc'⟩⟩
  · intro a ha c' _ hadj
    rw [← hpc] at ha
    exact hag.prio a ha c' hadj
  · intro a ha
    rw [← hpc] at ha
    exact hag.pins a ha

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.c7F_vpD
