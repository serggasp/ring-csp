module

public import RingCSP.Costs.LinBitDefs

@[expose] public section

namespace RingCSP.Costs.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecCosts RingCSP.Group2.Mps

open Classical in
theorem coeff_lsum (n s : ℕ) (F : List (List (ℕ × Bool))) (a : Fin s → Fin n → ℕ)
    (v : Fin s → ℕ) :
    (∑ φ : Fin n → Bool, if SatF F (asgnN n φ) then
        MvPolynomial.monomial (∑ i, if φ i then colE a i else 0) (1 : ℤ) else 0).coeff
      (Finsupp.equivFunOnFinite.symm v) = (numV n s F a v : ℤ) := by
  rw [MvPolynomial.coeff_sum]
  unfold numV
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have key : (∑ i, if φ i then colE a i else 0) = Finsupp.equivFunOnFinite.symm v ↔
      ∀ j, ∑ i, a j i * (if φ i then 1 else 0) = v j := by
    rw [Finsupp.ext_iff]
    refine forall_congr' fun j => ?_
    rw [Finset.sum_apply']
    simp only [colE, apply_ite (fun f : Fin s →₀ ℕ => f j),
      Finsupp.coe_zero, Pi.zero_apply]
    refine Eq.congr (Finset.sum_congr rfl fun i _ => ?_) rfl
    split_ifs <;> simp
  by_cases h : SatF F (asgnN n φ)
  · rw [if_pos h, MvPolynomial.coeff_monomial]
    simp only [h, true_and, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact if_congr key rfl rfl
  · rw [if_neg h]; simp [h]

end RingCSP.Costs.Lin
