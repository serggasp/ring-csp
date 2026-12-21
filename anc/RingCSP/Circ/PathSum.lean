module

public import RingCSP.Circ.Gates

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits Groundwork

theorem PathSum_circMat_cons (R : Type) [CommRing R] (n : ℕ) (g : Gate R) (gs : List (Gate R)) :
    circMat R n (g :: gs) = circMat R n gs * gateMat R n g := by
  unfold circMat
  simp [List.reverse_cons, List.prod_append]

theorem circMat_apply_path (R : Type) [CommRing R] (n : ℕ) (gs : List (Gate R))
    (y x : Fin n → Bool) :
    circMat R n gs y x =
      ∑ z : Fin (gs.length + 1) → (Fin n → Bool),
        (if z 0 = x then (1 : R) else 0) * (if z (Fin.last gs.length) = y then (1 : R) else 0) *
          ∏ j : Fin gs.length, gateMat R n (gs.getD j.val ⟨[], []⟩) (z j.succ) (z j.castSucc) := by
  induction gs generalizing x with
  | nil =>
    simp [circMat, Matrix.one_apply]
    rw [← (Equiv.funUnique (Fin 1) (Fin n → Bool)).symm.sum_comp]
    simp [eq_comm]
  | cons g gs ih =>
    rw [PathSum_circMat_cons, Matrix.mul_apply]
    simp only [ih, List.length_cons]
    rw [← (Fin.consEquiv (fun _ : Fin (gs.length + 2) => Fin n → Bool)).sum_comp, Fintype.sum_prod_type]
    simp [Fin.prod_univ_succ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hy : w (Fin.last gs.length) = y
    · simp [hy, Finset.sum_ite_eq', Finset.sum_ite_eq, mul_comm]
    · simp [hy]

end RingCSP.Circ
