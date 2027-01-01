import PaperII.Spec.Batch7

namespace PaperII.Batch7.Proofs

open PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

theorem proofClassesM : RedF.ProofClassesM := by
  intro x C 𝔣 T
  unfold Fcount
  have h := Finset.sum_le_card_nsmul (Finset.Icc 1 (D x C))
    (fun j => ((comps (gt 𝔣 T j)).filter fun X =>
        Expo.status (frame 𝔣) X j = Expo.Status.none).card) (nV x) (by
      intro j _
      refine (Finset.card_filter_le _ _).trans ?_
      unfold comps
      refine Finset.card_image_le.trans ?_
      simp)
  simpa using h

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.proofClassesM
