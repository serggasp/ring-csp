module

public import RingCSP.Par.ParDefs
public import RingCSP.Prog.TruncCoef

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

theorem coefT_mk (D : ℕ) (p : MvPolynomial (Fin 1) (ZMod (2 ^ 1))) {i : ℕ} (hi : i ≤ D) :
    coefT (Ideal.Quotient.mk _ p : PRing D) i = p.coeff (Finsupp.single 0 i) := by
  have hexp : expOf (fun _ : Fin 1 => (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (D + 1)))
      = Finsupp.single 0 i := by
    refine Finsupp.ext fun j => ?_
    fin_cases j
    simp [expOf]
  unfold coefT
  rw [← hexp]
  exact RingCSP.Prog.Bit.tcoef_mk p _

theorem coefT_sum (D : ℕ) {ι : Type} (s : Finset ι) (a e : ι → ℕ) {i : ℕ} (hi : i ≤ D) :
    coefT (∑ x ∈ s, (a x : PRing D) * tT D ^ e x) i =
      ∑ x ∈ s.filter (fun x => e x = i), (a x : ZMod (2 ^ 1)) := by
  classical
  have hsum : (∑ x ∈ s, (a x : PRing D) * tT D ^ e x)
      = Ideal.Quotient.mk _ (∑ x ∈ s, (a x : MvPolynomial (Fin 1) (ZMod (2 ^ 1))) *
          MvPolynomial.X 0 ^ e x) := by
    unfold tT
    simp only [map_sum, map_mul, map_pow, map_natCast]
  rw [hsum, coefT_mk D _ hi, MvPolynomial.coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← map_natCast MvPolynomial.C (a x), MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_monomial]
  by_cases h : e x = i
  · subst h
    simp
  · simp [h]

end RingCSP.Par
