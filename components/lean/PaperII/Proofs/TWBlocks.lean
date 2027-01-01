/-
Proof of the step *wide blocks* of thm:tandon-width (`TWBlocksR`). Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.TWBlocksSum
import PaperII.Proofs.TWBlocksUnion
import PaperII.Proofs.TWBlocksCount

namespace PaperII.Batch5
namespace TWBlocksProof

open TW

theorem twBlocks : TWBlocksR := by
  intro I π hNF hL hπ
  refine ⟨fun a => afun_congr hNF π (by omega), fun a => ?_, nBlocks_le_J I hL,
    fun j _ => block_sum_le I j, card_CVar_U I hNF, fun j _ => block_scope_card I hNF j,
    sigma_eq I π, fun Q hQ hT => ⟨union_Z π hQ, union_occ π hQ hT, union_nX π, union_len π⟩⟩
  exact (afun_le hNF π (by omega)).trans (Nat.pow_le_pow_right (by omega) (nBlocks_le_J I hL))

end TWBlocksProof

theorem twBlocksR : TWBlocksR := TWBlocksProof.twBlocks

end PaperII.Batch5

#print axioms PaperII.Batch5.twBlocksR
