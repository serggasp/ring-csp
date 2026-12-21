module

public import RingCSP.SpecGroup2

@[expose] public section

namespace RingCSP.Group2

open RingCSPSpecGroup2 MvPolynomial

private lemma genfunInj_degreeOf_map_le {σ R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (i : σ) (P : MvPolynomial σ R) :
    (map f P).degreeOf i ≤ P.degreeOf i := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  exact Finset.sup_mono (support_map_subset f P)

theorem eq_zero_of_mem_span_X_pow {s D : ℕ} {R : Type} [CommRing R] (P : MvPolynomial (Fin s) R)
    (hdeg : ∀ i, P.degreeOf i ≤ D)
    (hmem : P ∈ Ideal.span (Set.range fun i : Fin s => (X i : MvPolynomial (Fin s) R) ^ (D + 1))) :
    P = 0 := by
  have hgen : Ideal.span (Set.range fun i : Fin s => (X i : MvPolynomial (Fin s) R) ^ (D + 1))
      = Ideal.span ((fun e => (monomial e (1 : R))) ''
          Set.range (fun i : Fin s => Finsupp.single i (D + 1))) := by
    rw [← Set.range_comp]
    congr 2
    funext i
    exact X_pow_eq_monomial
  rw [hgen, mem_ideal_span_monomial_image] at hmem
  rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨si, ⟨i, rfl⟩, hle⟩ := hmem e he
  have h1 := hle i
  rw [Finsupp.single_eq_same] at h1
  have h2 := monomial_le_degreeOf i he
  have h3 := hdeg i
  omega

theorem eq_zero_of_map_eq_zero {s N : ℕ} (P : MvPolynomial (Fin s) ℤ)
    (hc : ∀ e, |P.coeff e| < 2 ^ N) (h : map (Int.castRingHom (ZMod (2 ^ N))) P = 0) : P = 0 := by
  ext e
  show P.coeff e = 0
  have h1 : (map (Int.castRingHom (ZMod (2 ^ N))) P).coeff e = (0 : MvPolynomial (Fin s) (ZMod (2 ^ N))).coeff e := by
    rw [h]
  rw [coeff_map] at h1
  have h0 : (0 : MvPolynomial (Fin s) (ZMod (2 ^ N))).coeff e = 0 := rfl
  rw [h0] at h1
  have hd : ((2 ^ N : ℕ) : ℤ) ∣ P.coeff e :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using h1)
  have hlt : |P.coeff e| < ((2 ^ N : ℕ) : ℤ) := by
    push_cast
    exact hc e
  exact Int.eq_zero_of_abs_lt_dvd hd hlt

theorem truncMap_injOn (s N D : ℕ) (hN : 1 ≤ N) :
    Set.InjOn (truncMap s N D) (Box s D (2 ^ (N - 1))) := by
  intro P hP Q hQ hPQ
  obtain ⟨hPd, hPc⟩ := hP
  obtain ⟨hQd, hQc⟩ := hQ
  have hdiff : P - Q = 0 := by
    have hab : (2 : ℤ) ^ N = 2 * 2 ^ (N - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    refine eq_zero_of_map_eq_zero (N := N) (P - Q) ?_ ?_
    · intro e
      rw [coeff_sub, hab]
      obtain ⟨a1, a2⟩ := abs_lt.1 (hPc e)
      obtain ⟨b1, b2⟩ := abs_lt.1 (hQc e)
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    · have hz : truncMap s N D (P - Q) = 0 := by
        rw [map_sub, hPQ, sub_self]
      simp only [truncMap, RingHom.comp_apply] at hz
      rw [Ideal.Quotient.eq_zero_iff_mem] at hz
      have hdeg' : ∀ i, (map (Int.castRingHom (ZMod (2 ^ N))) (P - Q)).degreeOf i ≤ D := by
        intro i
        refine le_trans (genfunInj_degreeOf_map_le _ i _) ?_
        refine le_trans (degreeOf_sub_le i P Q) ?_
        exact max_le (hPd i) (hQd i)
      exact eq_zero_of_mem_span_X_pow _ hdeg' hz
  exact sub_eq_zero.1 hdiff

end RingCSP.Group2
