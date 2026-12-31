import PaperII.Proofs.Enc7Graph

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

lemma card_fields (x : RedInput) (C : ℕ) : Fintype.card (Fields x C) = Φ x C := by
  rw [Fintype.ofEquiv_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_option]
  unfold Φ
  rw [mul_pow, two_mul (n x), pow_add]
  ring

theorem encCopyGraphM : PF.EncCopyGraphM := by
  intro x C
  refine ⟨Γ_connected x, deg_le x, ends_ne x, ends_inj x, ?_, ?_, ?_⟩
  · rw [nV_eq, nI_eq]
  · rw [M1_eq, nI_eq]; have := n_pos x; omega
  · rw [← card_fields]; exact (Finset.card_filter_le _ _).trans (Finset.card_univ.le)

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.encCopyGraphM
