module

public import RingCSP.Costs.LinBitDefs

@[expose] public section

namespace RingCSP.Costs.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecCosts RingCSP.Group2.Mps

private theorem LBounded_H (n s W : ℕ) (sh : List (List ℕ)) (pol : ℕ → ℕ → Bool)
    (a : Fin s → Fin n → ℕ) (ha : ∀ j i, a j i ≤ W) (q : (lM n sh).Query) :
    (∀ i, (lH n s sh pol a q).degreeOf i ≤ W) ∧ ∀ e, |(lH n s sh pol a q).coeff e| ≤ 2 ^ W := by
  classical
  obtain ⟨c, i, ℓ, y, ℓ'⟩ := q
  have h1 : ∀ i : Fin s, (1 : MvPolynomial (Fin s) ℤ).degreeOf i ≤ W := by
    intro i; simp
  have hone : ∀ e, |(1 : MvPolynomial (Fin s) ℤ).coeff e| ≤ 2 ^ W := by
    intro e
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs <;> simp <;> exact one_le_pow₀ (by norm_num)
  have hzero : ∀ e, |(0 : MvPolynomial (Fin s) ℤ).coeff e| ≤ 2 ^ W := by
    intro e; simp
  have hmono : ∀ x : Fin n, (∀ i, (MvPolynomial.monomial (colE a x) (1 : ℤ)).degreeOf i ≤ W) ∧
      ∀ e, |(MvPolynomial.monomial (colE a x) (1 : ℤ)).coeff e| ≤ 2 ^ W := by
    intro x
    refine ⟨fun i => ?_, fun e => ?_⟩
    · rw [MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero]
      simp [colE, ha]
    · rw [MvPolynomial.coeff_monomial]
      split_ifs <;> simp <;> exact one_le_pow₀ (by norm_num)
  unfold lH
  simp only
  split_ifs
  · exact hmono _
  · exact ⟨h1, hone⟩
  · exact ⟨h1, hone⟩
  · exact ⟨fun i => by simp, hzero⟩

theorem lP_bounded (n s W : ℕ) (sh : List (List ℕ)) (pol : ℕ → ℕ → Bool)
    (a : Fin s → Fin n → ℕ) (ha : ∀ j i, a j i ≤ W) :
    Bounded (lP n sh) s W (fP (lM n sh) (lM_p_pos n sh) _ (lH n s sh pol a)) := by
  intro c y
  exact LBounded_H n s W sh pol a ha _

end RingCSP.Costs.Lin
