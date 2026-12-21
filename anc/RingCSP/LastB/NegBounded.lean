module

public import RingCSP.SpecLastB

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

theorem shiftUp_bounded {s W : ℕ} (q : MvLaurent s) (hq : LBounded W q) :
    (∀ i, (shiftUp W q).degreeOf i ≤ 2 * W) ∧ ∀ e, |(shiftUp W q).coeff e| ≤ 2 ^ (2 * W) := by
  have hlow := hq.1
  -- the coefficient of the shifted polynomial at `e + W·1`, read coordinatewise
  have hσ : ∀ (e : Fin s →₀ ℤ) (i : Fin s),
      (Finsupp.mapRange Int.toNat Int.toNat_zero (e + (W : ℤ) • onesZ s)) i
        = (e i + W).toNat := by
    intro e i
    simp [onesZ]
  have hsum : shiftUp W q = ∑ e ∈ q.coeff.support,
      MvPolynomial.monomial (Finsupp.mapRange Int.toNat Int.toNat_zero (e + (W : ℤ) • onesZ s))
        (q.coeff e) := by
    simp only [shiftUp, Finsupp.sum]
  have hinj : ∀ e ∈ q.coeff.support, ∀ e' ∈ q.coeff.support,
      Finsupp.mapRange Int.toNat Int.toNat_zero (e + (W : ℤ) • onesZ s)
        = Finsupp.mapRange Int.toNat Int.toNat_zero (e' + (W : ℤ) • onesZ s) → e = e' := by
    intro e he e' he' h
    ext i
    have h2 := congrArg (fun f : Fin s →₀ ℕ => f i) h
    simp only [hσ] at h2
    have h1 := hlow e he i
    have h3 := hlow e' he' i
    omega
  constructor
  · intro i
    rw [hsum, MvPolynomial.degreeOf_le_iff]
    intro m hm
    have hm' := MvPolynomial.support_sum hm
    rw [Finset.mem_biUnion] at hm'
    obtain ⟨e, he, hme⟩ := hm'
    have hm'' := MvPolynomial.support_monomial_subset hme
    rw [Finset.mem_singleton] at hm''
    subst hm''
    rw [hσ]
    have h1 := (hlow e he i).2
    omega
  · intro ν
    rw [hsum, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hν : ∃ e ∈ q.coeff.support,
        Finsupp.mapRange Int.toNat Int.toNat_zero (e + (W : ℤ) • onesZ s) = ν
    · obtain ⟨e₀, he₀, rfl⟩ := hν
      rw [Finset.sum_eq_single e₀]
      · rw [if_pos rfl]
        exact le_trans (hq.2 e₀) (pow_le_pow_right₀ (by norm_num) (by omega))
      · intro e he hne
        rw [if_neg]
        intro h
        exact hne (hinj e he e₀ he₀ h)
      · intro h
        exact absurd he₀ h
    · push_neg at hν
      rw [Finset.sum_eq_zero]
      · simp
      · intro e he
        rw [if_neg (hν e he)]

end RingCSP.LastB
