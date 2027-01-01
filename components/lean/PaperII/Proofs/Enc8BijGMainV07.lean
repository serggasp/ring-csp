import PaperII.Proofs.Enc8BijGMainV06
import PaperII.Proofs.Enc7BijXofE
import PaperII.Proofs.Enc7TreePartI

/-! `enc:bijection` (Part G), vertex part: **the candidate `𝔛(𝔣, T)` over `V^pot(𝔟)` in normal
form** (`XN`: masses `0` and flags `small` off the hosts, statuses `none` off the terminals and the
digits `[D]`, as `PF.normC`). It passes (E) and has the same `F_ext`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

lemma Fext_normC {n : ℕ} (D : ℕ) (E : Expo.Cand n) : (Batch7.PF.normC D E).Fext D = E.Fext D := by
  unfold Expo.Cand.Fext
  have hg : ∀ j, (Batch7.PF.normC D E).extGt j = E.extGt j := fun j => rfl
  have ht : (Batch7.PF.normC D E).terms = E.terms := rfl
  simp only [hg, ht]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  refine Finset.filter_congr fun Y _ => forall₂_congr fun t ht' => ?_
  simp only [Batch7.PF.normC]
  rw [Finset.mem_Icc] at hj
  rw [if_pos ⟨(Finset.mem_inter.1 ht').2, hj⟩]

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

/-- **The candidate `𝔛(𝔣, T)` over `V^pot(𝔟)`, in normal form.** -/
def XN (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1)) : Expo.Cand (nPV x C b) :=
  Batch7.PF.normC (DG x C) (XG hb hr 𝔣 T)

theorem XN_E (𝔣 : (CG b r).Fields) {T : Finset (Fin (CG b r).M1)} (hT : T ∈ CopyData.STC (CG b r))
    (hpc : CopyData.PinCons 𝔣 T) : (XN hb hr 𝔣 T).E (params x).Be (DG x C) := by
  obtain ⟨h1, h2, h3⟩ := XG_E hb hr 𝔣 hT hpc
  exact ⟨(Batch7.Proofs.Bij.normC_E1 _ _).2 h1, Batch7.Proofs.Bij.normC_passes _ _ _ h2 le_rfl,
    (Batch7.Proofs.TreePart.normC_E3 _ _).2 h3⟩

theorem Fcount_eqN (𝔣 : (CG b r).Fields) {T : Finset (Fin (CG b r).M1)} (hT : T ∈ CopyData.STC (CG b r))
    (hpc : CopyData.PinCons 𝔣 T) :
    CopyData.Fcount 𝔣 T = ∑ Q ∈ Expo.pieces (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be,
        Expo.Floc (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be (CG b r).D Q +
      (XN hb hr 𝔣 T).Fext (DG x C) := by
  rw [XN, Fext_normC]; exact Fcount_eq hb hr 𝔣 hT hpc

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.XN_E
#print axioms PaperII.Batch8.G.BijG.Fcount_eqN
