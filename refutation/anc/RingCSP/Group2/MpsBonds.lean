module

public import RingCSP.Group2.G2MpsDefs

@[expose] public section

namespace RingCSP.Group2.Mps

open RingCSPSpec RingCSPSpecGroup2

variable (M : MPSShape)

theorem constraintFn_eq_sum_bonds {R : Type} [CommRing R] (h : M.Query → R) (c : Fin M.S.m)
    (φ : M.S.FullAssign) :
    M.constraintFn h c φ =
      ∑ β : Fin (M.arity c - 1) → Fin M.p, ∏ i : Fin (M.arity c), h (qOfB M φ c β i) := by
  have hint : ∀ j : ℕ, 1 ≤ j → j < M.arity c → M.bond c j = M.p := by
    intro j h1 h2
    unfold MPSShape.bond
    rw [if_neg (by omega)]
  let e : (Fin (M.arity c - 1) → Fin M.p) ≃ ((j : Fin (M.arity c + 1)) → Fin (M.bond c j)) :=
    { toFun := fun β j => bondValB M c β j.1 (by have := j.2; omega)
      invFun := fun ℓ k => Fin.cast (hint (k.1 + 1) (by have := k.2; omega) (by have := k.2; omega))
        (ℓ ⟨k.1 + 1, by have := k.2; omega⟩)
      left_inv := by
        intro β
        funext k
        have hk := k.2
        apply Fin.ext
        simp only [bondValB]
        rw [dif_pos ⟨by omega, by omega⟩]
        simp only [Fin.val_cast]
        exact congrArg (fun t => (β t).val) (Fin.ext (by show k.1 + 1 - 1 = k.1; omega))
      right_inv := by
        intro ℓ
        funext j
        by_cases hj : 1 ≤ j.1 ∧ j.1 < M.arity c
        · apply Fin.ext
          simp only [bondValB]
          rw [dif_pos hj]
          simp only [Fin.val_cast]
          exact congrArg (fun t => (ℓ t).val) (Fin.ext (by show j.1 - 1 + 1 = j.1; omega))
        · have h1 := (ℓ j).isLt
          have h2 : M.bond c j.1 = 1 := by
            unfold MPSShape.bond
            split_ifs <;> omega
          apply Fin.ext
          simp only [bondValB]
          rw [dif_neg hj]
          show (0 : ℕ) = (ℓ j).val
          omega }
  unfold MPSShape.constraintFn
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl (fun β _ => rfl)

end RingCSP.Group2.Mps
