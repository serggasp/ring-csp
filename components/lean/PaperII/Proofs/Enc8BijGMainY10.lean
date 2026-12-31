import PaperII.Proofs.Enc8BijGMainY09

/-! `enc:bijection` (Part G), vertex part: **the fourth total** of the encoded vertex part is
`F(𝔣, T) - F_ext(𝔛(𝔣, T))`: the sum of `F_y = F_loc(Π_y)` over the hosts is the sum of `F_loc` over
the pieces. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

variable {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

lemma vA_three (pc : PrimG x C × CompG b) : vA pc 3 = ((pc.2.Fv : ℕ) : ℤ) := by
  unfold vA; rfl

/-- `Σ_y F_y = Σ_Q F_loc(Q)`. -/
lemma sum_FvA (hT : T ∈ CopyData.STC (CG b r)) :
    ∑ y : Fin (CG b r).nV, FvA hb hr 𝔣 T y =
      ∑ Q ∈ Expo.pieces (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be,
        Expo.Floc (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be (CG b r).D Q := by
  have hh := h0_frD hb hr 𝔣 hT
  unfold FvA
  rw [← sum_filter, ← Batch7.Proofs.Bij.sum_hosts hh (params x).Be (CG b r).D]
  refine sum_congr ?_ fun _ _ => rfl
  ext h; simp [Expo.extData]

/-- **`vTot 3 = F(𝔣, T) - F_ext(𝔛(𝔣, T))`.** -/
theorem vTot_three (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) (hpc : CopyData.PinCons 𝔣 T) :
    vTot (vpD hb hr 𝔣 T tc) 3 = (CopyData.Fcount 𝔣 T : ℤ) - (XN hb hr 𝔣 T).Fext (DG x C) := by
  rw [vTot_vpD hc hT, Fcount_eqN hb hr 𝔣 hT hpc, ← sum_FvA hT]
  simp only [vA_three]
  push_cast
  rw [add_sub_cancel_right]
  refine sum_congr rfl fun y _ => ?_
  show (((min (FvY hb hr 𝔣 T y) (DG x C * (params x).Be) : ℕ)) : ℤ) = _
  rw [FvY_eq, min_eq_left (FvA_le (hb := hb) (hr := hr) (𝔣 := 𝔣) (T := T) hT y)]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.vTot_three
