import PaperII.Proofs.Enc8BijGMainY05
import PaperII.Proofs.Enc8BijGMainZ03

/-! `enc:bijection` (Part G), vertex part: **the computed fields `compD` are the canonical computed
fields `compA`** (of the record words `bwOf (recW ·)` and the copy word of `y`), hence they have the
shapes of local values (`CSh`) when `T` spans the copy graph. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

variable {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

variable (hb hr 𝔣 T tc) in
/-- The record words of all potential vertices. -/
def rwD (z : PV x C b) : Batch7.PF.BW (rmaxG x C b) := bwOf _ (recW hb hr 𝔣 T tc z)

variable (hb hr 𝔣 T tc) in
/-- The copy word at `emb y`. -/
def cpD (y : Fin (CG b r).nV) : Option (Batch7.PF.BW (WcG x C)) :=
  (incSlot (emb hb hr y)).map fun s =>
    bwOf _ (payWordG s ((recD hb hr 𝔣 T tc y).inc.getD (EI.dflt x C)))

lemma FvY_eq (y : Fin (CG b r).nV) : FvY hb hr 𝔣 T y = FvA hb hr 𝔣 T y := by
  unfold FvY FvA HostY
  split_ifs <;> rfl

lemma compD_eq (y : Fin (CG b r).nV) :
    compD hb hr 𝔣 T tc y = compA hb hr 𝔣 T (rwD hb hr 𝔣 T tc) (cpD hb hr 𝔣 T tc y) y := by
  unfold compD compA
  simp only [FvY_eq]
  rfl

/-- **`CSh` holds when `T` spans the copy graph.** -/
theorem cSh_of (hT : T ∈ CopyData.STC (CG b r)) : CSh hb hr 𝔣 T tc := by
  intro y
  rw [compD_eq]
  refine asmData_compShape hT _ _ y fun h => ?_
  unfold cpD; rw [h]; rfl

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.cSh_of
