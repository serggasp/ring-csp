module

public import RingCSP.Cont.PDefs

@[expose] public section

namespace RingCSP.Cont.Pack

open Finset

theorem phi_mem_homog (P q : ℕ) (A : Finset ℕ) :
    phi P q A ∈ MvPolynomial.homogeneousSubmodule (Fin (q + 1)) (ZMod P) A.card := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  unfold phi
  have hF : ∀ a ∈ A, (∑ j : Fin (q + 1), MvPolynomial.C ((a : ZMod P) ^ (j : ℕ)) *
      MvPolynomial.X j : MvPolynomial (Fin (q + 1)) (ZMod P)).IsHomogeneous 1 := by
    intro a _
    refine MvPolynomial.IsHomogeneous.sum _ (fun j : Fin (q + 1) =>
      MvPolynomial.C ((a : ZMod P) ^ (j : ℕ)) * MvPolynomial.X j) 1 ?_
    intro j _
    have h1 : (MvPolynomial.C ((a : ZMod P) ^ (j : ℕ)) : MvPolynomial (Fin (q + 1)) (ZMod P)).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C _ _
    have h2 : (MvPolynomial.X j : MvPolynomial (Fin (q + 1)) (ZMod P)).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X _ _
    simpa using h1.mul h2
  rw [Finset.card_eq_sum_ones]
  exact MvPolynomial.IsHomogeneous.prod A _ (fun _ => 1) hF

theorem qPoly_natDegree_le (P : ℕ) (Y : Finset ℕ) : (qPoly P Y).natDegree ≤ Y.card := by
  unfold qPoly
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h1 : ∀ y ∈ Y, (Polynomial.X - Polynomial.C (y : ZMod P)).natDegree ≤ 1 :=
    fun y _ => Polynomial.natDegree_X_sub_C_le _
  refine (Finset.sum_le_sum h1).trans ?_
  simp

theorem eval_phi (P q : ℕ) (A Y : Finset ℕ) (hY : Y.card ≤ q) :
    MvPolynomial.eval (yCoeffs P q Y) (phi P q A) = ∏ a ∈ A, (qPoly P Y).eval (a : ZMod P) := by
  unfold phi
  rw [map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [map_sum]
  have hdeg : (qPoly P Y).natDegree < q + 1 := by
    have := qPoly_natDegree_le P Y; omega
  rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range
    (fun i => (qPoly P Y).coeff i * (a : ZMod P) ^ i) (q + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [yCoeffs, mul_comm]

theorem eval_phi_ne_zero_iff (P q : ℕ) [Fact P.Prime] (A Y : Finset ℕ) (hY : Y.card ≤ q)
    (hA : ∀ a ∈ A, a < P) (hYP : ∀ y ∈ Y, y < P) :
    MvPolynomial.eval (yCoeffs P q Y) (phi P q A) ≠ 0 ↔ Disjoint A Y := by
  have key : ∀ a ∈ A, (qPoly P Y).eval (a : ZMod P) ≠ 0 ↔ a ∉ Y := by
    intro a ha
    rw [qPoly, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    constructor
    · intro h hay
      exact h a hay rfl
    · intro h y hy heq
      have h2 := (ZMod.natCast_eq_natCast_iff' a y P).1 heq
      rw [Nat.mod_eq_of_lt (hA a ha), Nat.mod_eq_of_lt (hYP y hy)] at h2
      exact h (h2 ▸ hy)
  rw [eval_phi P q A Y hY, Finset.prod_ne_zero_iff, Finset.disjoint_left]
  constructor
  · intro h a ha hay
    exact (key a ha).1 (h a ha) hay
  · intro h a ha
    exact (key a ha).2 (h ha)

end RingCSP.Cont.Pack
