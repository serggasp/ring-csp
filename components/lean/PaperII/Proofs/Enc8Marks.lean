/-
Paper II, Appendix A, Part G: proof of `enc:marks` (`PaperII.Batch8.G.MarksM`).
-/
import PaperII.Spec.Batch8b

namespace PaperII.Batch8

namespace G

open Finset

/-- **enc:marks** (`MarksM`). -/
theorem marksM : MarksM := by
  intro M0 kstar z
  simp only
  constructor
  · intro hW
    rw [filter_true_of_mem (fun M hM => lt_of_le_of_lt (card_le_card (mem_powerset.mp hM)) hW),
      sum_powerset_neg_one_pow_card]
    congr 1
    apply propext
    rw [filter_eq_empty_iff]
    simp
  · rw [← powersetCard_eq_filter, card_powersetCard]

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.marksM
