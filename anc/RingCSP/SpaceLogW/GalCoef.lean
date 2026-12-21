module

public import RingCSP.SpaceLogW.GalOrth
public import RingCSP.SpaceLogW.BetaFor
public import RingCSP.SpaceLogW.KronOne
public import RingCSP.SpaceLogW.GalBasic
public import RingCSP.SpaceLogW.RDefs

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpaceLogW

/-- **R2.** `invOdd ν r` is the inverse of the odd number `r` in `𝔾_{2,ν,β}`. -/
theorem invOdd_mul (ν r : ℕ) (f : Polynomial ℤ) (hr : Odd r) :
    ((invOdd ν r : ℕ) : GalRing 2 ν f) * (r : GalRing 2 ν f) = 1 := by
  have : NeZero (2 ^ ν) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hcop : Nat.Coprime r (2 ^ ν) := Nat.Coprime.pow_right ν hr.coprime_two_right
  have hu : IsUnit (r : ZMod (2 ^ ν)) := by
    rw [← ZMod.coe_unitOfCoprime r hcop]
    exact Units.isUnit _
  have hinv : (r : ZMod (2 ^ ν))⁻¹ * (r : ZMod (2 ^ ν)) = 1 := ZMod.inv_mul_of_unit _ hu
  have h1 : ((((r : ZMod (2 ^ ν))⁻¹).val : ℕ) : GalRing 2 ν f) =
      algebraMap (ZMod (2 ^ ν)) (GalRing 2 ν f) ((r : ZMod (2 ^ ν))⁻¹) := by
    rw [← map_natCast (algebraMap (ZMod (2 ^ ν)) (GalRing 2 ν f)), ZMod.natCast_zmod_val]
  unfold invOdd
  rw [h1, ← map_natCast (algebraMap (ZMod (2 ^ ν)) (GalRing 2 ν f)) r, ← map_mul, hinv, map_one]

/-- **R2.** Computing the coefficients one at a time (`s` indeterminates, Kronecker): with
`β = betaFor s D`, `r = 2^β − 1`, the coefficient of `t^e` is `r^{-1} Σ_{p<r} y_p^{r − kron e}
P(y_p, y_p^{D+1}, …)`. -/
theorem galCoef_kron (s D ν : ℕ) (f : Polynomial ℤ) (hν : 1 ≤ ν)
    (hf : IsGaloisModulus 2 (betaFor s D) f) (P : MvPolynomial (Fin s) ℤ)
    (hP : ∀ i, P.degreeOf i ≤ D) (e : Fin s → ℕ) (he : ∀ i, e i ≤ D) :
    ((invOdd ν (2 ^ betaFor s D - 1) : ℕ) : GalRing 2 ν f) *
        ∑ p ∈ Finset.range (2 ^ betaFor s D - 1),
          teichPt 2 ν (betaFor s D) f p ^ (2 ^ betaFor s D - 1 - kronIdx s D e) *
            MvPolynomial.aeval (fun i : Fin s => teichPt 2 ν (betaFor s D) f p ^ ((D + 1) ^ (i : ℕ))) P =
      (P.coeff (Finsupp.equivFunOnFinite.symm e) : GalRing 2 ν f) := by
  have hβ : 1 ≤ betaFor s D := betaFor_pos s D
  have hodd : Odd (2 ^ betaFor s D - 1) := by
    have h2 : 2 ∣ 2 ^ betaFor s D := dvd_pow_self 2 (by omega)
    have hpos : 1 ≤ 2 ^ betaFor s D := Nat.one_le_two_pow
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨_, _, _, _, _, hK⟩ := kronOneAtATime s D
  have key := hK ν hν f hf P hP e he
  have hsum : ∑ y ∈ teichSet 2 ν (betaFor s D) f,
        y ^ (2 ^ betaFor s D - 1 - kronIdx s D e) *
          MvPolynomial.aeval (fun i : Fin s => y ^ ((D + 1) ^ (i : ℕ))) P =
      ∑ p ∈ Finset.range (2 ^ betaFor s D - 1),
        teichPt 2 ν (betaFor s D) f p ^ (2 ^ betaFor s D - 1 - kronIdx s D e) *
          MvPolynomial.aeval (fun i : Fin s => teichPt 2 ν (betaFor s D) f p ^ ((D + 1) ^ (i : ℕ))) P :=
    sum_teichSet_eq_range 2 ν (betaFor s D) f Nat.prime_two hν hβ hf
      (fun y => y ^ (2 ^ betaFor s D - 1 - kronIdx s D e) *
        MvPolynomial.aeval (fun i : Fin s => y ^ ((D + 1) ^ (i : ℕ))) P)
  rw [← hsum, ← key, ← mul_assoc, invOdd_mul ν _ f hodd, one_mul]

/-- **R2.** One indeterminate, integer coefficients. -/
theorem galCoef_one (D ν : ℕ) (f : Polynomial ℤ) (hν : 1 ≤ ν)
    (hf : IsGaloisModulus 2 (betaFor 1 D) f) (P : Polynomial ℤ) (hP : P.natDegree ≤ D)
    (e : ℕ) (he : e ≤ D) :
    ((invOdd ν (2 ^ betaFor 1 D - 1) : ℕ) : GalRing 2 ν f) *
        ∑ p ∈ Finset.range (2 ^ betaFor 1 D - 1),
          teichPt 2 ν (betaFor 1 D) f p ^ (2 ^ betaFor 1 D - 1 - e) *
            Polynomial.aeval (teichPt 2 ν (betaFor 1 D) f p) P =
      (P.coeff e : GalRing 2 ν f) := by
  have hβ : 1 ≤ betaFor 1 D := betaFor_pos 1 D
  have hodd : Odd (2 ^ betaFor 1 D - 1) := by
    have h2 : 2 ∣ 2 ^ betaFor 1 D := dvd_pow_self 2 (by omega)
    have hpos : 1 ≤ 2 ^ betaFor 1 D := Nat.one_le_two_pow
    exact Nat.odd_iff.mpr (by omega)
  have hge := betaFor_ge 1 D
  rw [pow_one] at hge
  obtain ⟨_, _, _, hId⟩ := lemSpaceW 2 ν (betaFor 1 D) Nat.prime_two hν hβ f hf
  have hlt : P.natDegree < 2 ^ betaFor 1 D - 1 := by omega
  have hsumeq := hId P hlt e (by omega)
  have hsum : ∑ y ∈ teichSet 2 ν (betaFor 1 D) f,
        y ^ (2 ^ betaFor 1 D - 1 - e) * Polynomial.aeval y P =
      ∑ p ∈ Finset.range (2 ^ betaFor 1 D - 1),
        teichPt 2 ν (betaFor 1 D) f p ^ (2 ^ betaFor 1 D - 1 - e) *
          Polynomial.aeval (teichPt 2 ν (betaFor 1 D) f p) P :=
    sum_teichSet_eq_range 2 ν (betaFor 1 D) f Nat.prime_two hν hβ hf
      (fun y => y ^ (2 ^ betaFor 1 D - 1 - e) * Polynomial.aeval y P)
  rw [← hsum, ← hsumeq, ← mul_assoc, invOdd_mul ν _ f hodd, one_mul]

/-- Private helper: a polynomial over `ℤ/2^ν` of degree `≤ D` lifts to `ℤ[t]` of degree `≤ D`,
with coefficients the representatives in `[0, 2^ν)`. -/
theorem GalCoef_lift (D ν : ℕ) (P : Polynomial (ZMod (2 ^ ν))) (hP : P.natDegree ≤ D) :
    ∃ Q : Polynomial ℤ, Q.natDegree ≤ D ∧
      Q.map (algebraMap ℤ (ZMod (2 ^ ν))) = P ∧
      ∀ j, Q.coeff j = ((P.coeff j).val : ℤ) := by
  refine ⟨∑ i ∈ Finset.range (D + 1), Polynomial.C ((P.coeff i).val : ℤ) * Polynomial.X ^ i,
    ?_, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    have := Finset.mem_range.mp hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · ext j
    rw [Polynomial.coeff_map]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    by_cases hj : j < D + 1
    · simp [hj, algebraMap_int_eq]
    · have h0 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hj, h0]
  · intro j
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    by_cases hj : j < D + 1
    · simp [hj]
    · have h0 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hj, h0]

/-- **R2.** One indeterminate, coefficients in `ℤ/2^ν` (for the parity runs, `ν = 1`). -/
theorem galCoef_zmod (D ν : ℕ) (f : Polynomial ℤ) (hν : 1 ≤ ν)
    (hf : IsGaloisModulus 2 (betaFor 1 D) f) (P : Polynomial (ZMod (2 ^ ν)))
    (hP : P.natDegree ≤ D) (e : ℕ) (he : e ≤ D) :
    ((invOdd ν (2 ^ betaFor 1 D - 1) : ℕ) : GalRing 2 ν f) *
        ∑ p ∈ Finset.range (2 ^ betaFor 1 D - 1),
          teichPt 2 ν (betaFor 1 D) f p ^ (2 ^ betaFor 1 D - 1 - e) *
            Polynomial.aeval (teichPt 2 ν (betaFor 1 D) f p) P =
      algebraMap (ZMod (2 ^ ν)) (GalRing 2 ν f) (P.coeff e) := by
  have : NeZero (2 ^ ν) := ⟨pow_ne_zero _ two_ne_zero⟩
  obtain ⟨Q, hdeg, hmap, hQ⟩ := GalCoef_lift D ν P hP
  have hae : ∀ y : GalRing 2 ν f, Polynomial.aeval y P = Polynomial.aeval y Q := by
    intro y
    rw [← hmap, Polynomial.aeval_map_algebraMap]
  have hcoef : ((Q.coeff e : ℤ) : GalRing 2 ν f) =
      algebraMap (ZMod (2 ^ ν)) (GalRing 2 ν f) (P.coeff e) := by
    rw [hQ e, Int.cast_natCast, ← map_natCast (algebraMap (ZMod (2 ^ ν)) (GalRing 2 ν f)),
      ZMod.natCast_zmod_val]
  have h := galCoef_one D ν f hν hf Q hdeg e he
  simp only [hae]
  rw [h]
  exact hcoef

end RingCSP.SpaceLogW
