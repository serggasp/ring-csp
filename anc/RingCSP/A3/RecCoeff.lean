module

public import RingCSP.A3.A3Defs
public import RingCSP.Prog.TruncCoef

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open RingCSP.Prog.Bit

private theorem recCoeff_mem_of_coeff {s N D : ℕ} (Q : MvPolynomial (Fin s) (ZMod (2 ^ N)))
    (h : ∀ e : Exps s D, Q.coeff (expOf e) = 0) :
    Q ∈ Ideal.span (Set.range fun i : Fin s =>
      (MvPolynomial.X i : MvPolynomial (Fin s) (ZMod (2 ^ N))) ^ (D + 1)) := by
  have hgen : Ideal.span (Set.range fun i : Fin s =>
        (MvPolynomial.X i : MvPolynomial (Fin s) (ZMod (2 ^ N))) ^ (D + 1))
      = Ideal.span ((fun e => (MvPolynomial.monomial e (1 : ZMod (2 ^ N)))) ''
          Set.range (fun i : Fin s => Finsupp.single i (D + 1))) := by
    rw [← Set.range_comp]
    congr 2
    funext i
    exact MvPolynomial.X_pow_eq_monomial
  rw [hgen, MvPolynomial.mem_ideal_span_monomial_image]
  intro m hm
  by_cases hall : ∀ i, m i ≤ D
  · exfalso
    let e : Exps s D := fun i => ⟨m i, by have := hall i; omega⟩
    have hme : expOf e = m := by ext i; rfl
    rw [MvPolynomial.mem_support_iff, ← hme, h e] at hm
    exact hm rfl
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    refine ⟨Finsupp.single i (D + 1), ⟨i, rfl⟩, ?_⟩
    intro j
    by_cases hj : j = i
    · subst hj; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hj]; exact Nat.zero_le _

theorem lem_recovery_coeff : LemRecoveryCoeff := by
  intro s N D
  refine ⟨fun Q e => tcoef_mk Q e, ?_, fun P e => tcoef_truncMap P e⟩
  intro x y hxy
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
  apply Ideal.Quotient.eq.mpr
  apply recCoeff_mem_of_coeff
  intro e
  have := hxy e
  change tcoef _ e = tcoef _ e at this
  rw [tcoef_mk, tcoef_mk] at this
  rw [MvPolynomial.coeff_sub, this, sub_self]

end RingCSP.A3
