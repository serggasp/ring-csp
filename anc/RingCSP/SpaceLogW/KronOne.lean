module

public import RingCSP.SpaceLogW.LemSpaceW
public import RingCSP.SpaceLogW.Kron
public import RingCSP.SpaceLogW.BetaFor

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpaceLogW

/-- **M8.** Computing the coefficients one at a time, modulo `2^ν`, with the degree bound `D`. -/
theorem kronOneAtATime : KronOneAtATime := by
  intro s D
  refine ⟨betaFor_pos s D, betaFor_ge s D, betaFor_lt s D, ?_, betaFor_le s D, ?_⟩
  · -- (2^β − 1)(D+1)^s < 2 (D+1)^{2s}
    have h1 := betaFor_lt s D
    have h2 : 0 < (D + 1) ^ s := by positivity
    calc (2 ^ betaFor s D - 1) * (D + 1) ^ s < 2 * (D + 1) ^ s * (D + 1) ^ s :=
          Nat.mul_lt_mul_of_pos_right h1 h2
      _ = 2 * (D + 1) ^ (2 * s) := by ring
  · intro ν hν f hf P hP e he
    have hβ : 1 ≤ betaFor s D := betaFor_pos s D
    obtain ⟨_, _, _, hId⟩ := lemSpaceW 2 ν (betaFor s D) Nat.prime_two hν hβ f hf
    obtain ⟨hdeg, hcoef⟩ := kronSubst s D P hP
    obtain ⟨hlt, hc⟩ := hcoef e he
    have hr : (D + 1) ^ s ≤ 2 ^ betaFor s D - 1 := betaFor_ge s D
    have key := hId (kronPoly s D P) (lt_of_lt_of_le hdeg hr) (kronIdx s D e)
      (lt_of_lt_of_le hlt hr)
    -- the substituted polynomial evaluates as the multivariate one
    have hA : ∀ y : GalRing 2 ν f,
        Polynomial.aeval y (kronPoly s D P) =
          MvPolynomial.aeval (fun i : Fin s => y ^ ((D + 1) ^ (i : ℕ))) P := by
      intro y
      have h := MvPolynomial.comp_aeval (R := ℤ) (Polynomial.aeval y : Polynomial ℤ →ₐ[ℤ] GalRing 2 ν f)
        (f := fun i : Fin s => (Polynomial.X : Polynomial ℤ) ^ ((D + 1) ^ (i : ℕ)))
      have h' := congrArg (fun φ => φ P) h
      simp only [AlgHom.comp_apply, Polynomial.aeval_X_pow] at h'
      exact h'
    simp only [hA] at key
    rw [hc] at key
    exact key

end RingCSP.SpaceLogW
