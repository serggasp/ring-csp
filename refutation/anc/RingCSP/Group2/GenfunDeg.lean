module

public import RingCSP.SpecGroup2

@[expose] public section

namespace RingCSP.Group2

open RingCSPSpec

theorem degreeOf_partitionFn_le {S : Shape} {s W : ℕ} (f : Fns S (MvPolynomial (Fin s) ℤ))
    (hf : ∀ c y i, (f c y).degreeOf i ≤ W) (i : Fin s) :
    (partitionFn S _ f).degreeOf i ≤ S.m * W := by
  unfold partitionFn
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans ?_
  apply Finset.sup_le
  intro φ _
  refine (MvPolynomial.degreeOf_prod_le i _ _).trans ?_
  calc ∑ c : Fin S.m, (f c (fun x => φ x)).degreeOf i
      ≤ ∑ _c : Fin S.m, W := Finset.sum_le_sum (fun c _ => hf c _ i)
    _ = S.m * W := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end RingCSP.Group2
