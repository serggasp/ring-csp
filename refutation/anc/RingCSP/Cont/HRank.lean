module

public import RingCSP.Cont.HParity

@[expose] public section

namespace RingCSP.Cont

open Finset

theorem mcMatrix_rank_le (t : ℕ) : (mcMatrix t).rank ≤ 2 ^ (2 * (t + 1)) := by
  rw [mcMatrix_eq_mul]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  simp [Fintype.card_prod, ZMod.card, pow_mul, ← mul_pow]

theorem le_rank_of_triangular {m n K : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Field K] (Mx : Matrix m n K) (t : ℕ) (rows : Fin t → m) (cols : Fin t → n)
    (hdiag : ∀ i, Mx (rows i) (cols i) ≠ 0) (hup : ∀ i j, i < j → Mx (rows i) (cols j) = 0) :
    t ≤ Mx.rank := by
  set S : Matrix (Fin t) (Fin t) K := Matrix.transpose (Mx.submatrix rows cols) with hS
  have hU : S.IsUpperTriangular := by
    intro i j hij
    simp only [hS, Matrix.transpose_apply, Matrix.submatrix_apply]
    exact hup j i hij
  have hdet : S.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hU, Finset.prod_ne_zero_iff]
    intro i _
    simpa [hS] using hdiag i
  have hrk : S.rank = t := by
    rw [Matrix.rank_of_isUnit S ((Matrix.isUnit_iff_isUnit_det S).2 (isUnit_iff_ne_zero.2 hdet))]
    simp
  calc t = S.rank := hrk.symm
    _ = (Mx.submatrix rows cols).rank := Matrix.rank_transpose _
    _ ≤ Mx.rank := Matrix.rank_submatrix_le _ _ _

end RingCSP.Cont
