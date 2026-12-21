module

public import RingCSP.Rcsp.GridDefs

@[expose] public section

namespace RingCSP.Rcsp.Grid

variable {g : ℕ} {d : Sym2 (Cell g) → ℕ} (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e)

theorem ZC_sum {n : ℕ} (A : Fin n → Pieces g) :
    OVal.Eq (ZC hd (fun q x y u v => ∑ θ, A θ q x y u v))
      (OVal.sum Finset.univ fun ι : Rect g → Fin n => ZC hd fun q => A (ι q) q) := by
  intro R _ env
  simp only [ZC, OVal.sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Int.cast_sum]
  rw [Fintype.prod_sum, Finset.mul_sum]

end RingCSP.Rcsp.Grid
