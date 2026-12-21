module

public import RingCSP.SpecLastB

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

theorem remNegCostsShift : RemNegCostsShift := by
  intro S R _ u f
  unfold partitionFn
  have hprod : ∀ φ : S.FullAssign,
      ∏ c : Fin S.m, u * f c (fun x => φ x) = u ^ S.m * ∏ c : Fin S.m, f c (fun x => φ x) := by
    intro φ
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [hprod]
  rw [Finset.mul_sum]

end RingCSP.LastB
