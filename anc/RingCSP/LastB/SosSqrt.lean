module

public import RingCSP.SpecLastB
public import RingCSP.LastB.SosReps
public import RingCSP.A3.SqRings

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

theorem SosSqrt_two_ne_zero {K : Type} [Field K] (hK : ringChar K ≠ 2) : (2 : K) ≠ 0 := by
  intro h2
  have hd : ringChar K ∣ 2 := (ringChar.spec K 2).mp (by exact_mod_cast h2)
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
  · have hc : CharP K 1 := ringChar.eq_iff.mp h1
    have h10 : ((1 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K 1 1).mpr (dvd_refl 1)
    rw [Nat.cast_one] at h10
    exact one_ne_zero h10
  · exact hK h1

theorem SosSqrt_bilin_comb {K : Type} [Field K] {N : ℕ} (M M' : Fin N → Fin N → K) (c d : K) :
    bilin (fun x y => c * M x y + d * M' x y)
      = MvPolynomial.C c * bilin M + MvPolynomial.C d * bilin M' := by
  unfold bilin
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [map_add, map_mul]
  ring

theorem SosSqrt_alg {R : Type} [CommRing R] (u t a b : R) (hu : 2 * u = 1) (ht : t ^ 2 = -1) :
    a * b = (u * a + u * b) ^ 2 + (t * u * a + -t * u * b) ^ 2 := by
  linear_combination (-(u ^ 2 * (a - b) ^ 2)) * ht + (-(2 * u + 1) * a * b) * hu

theorem sqRep_of_prodRep_sqrt {K : Type} [Field K] (hK : ringChar K ≠ 2) (hi : ∃ i : K, i * i = -1)
    {N k : ℕ} (h : ProdRep K N k) : SqRep K N (2 * k) := by
  obtain ⟨G, G', hG⟩ := h
  obtain ⟨t, ht⟩ := hi
  have ht' : t ^ 2 = -1 := by rw [sq]; exact ht
  obtain ⟨u, hu⟩ : ∃ u : K, 2 * u = 1 := ⟨(2 : K)⁻¹, mul_inv_cancel₀ (SosSqrt_two_ne_zero hK)⟩
  let A : Fin k → Fin N → Fin N → K := fun i x y => u * G i x y + u * G' i x y
  let B : Fin k → Fin N → Fin N → K := fun i x y => (t * u) * G i x y + (-t * u) * G' i x y
  refine ⟨fun j => Fin.append A B (Fin.cast (two_mul k) j), ?_⟩
  rw [hG]
  have hsplit : ∑ j : Fin (2 * k), bilin (Fin.append A B (Fin.cast (two_mul k) j)) ^ 2
      = ∑ j : Fin (k + k), bilin (Fin.append A B j) ^ 2 :=
    Fintype.sum_equiv (finCongr (two_mul k)) _ _ fun _ => rfl
  rw [hsplit, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← Finset.sum_add_distrib]
  have hC : 2 * (MvPolynomial.C u : MvPolynomial (Fin N ⊕ Fin N) K) = 1 := by
    rw [show (2 : MvPolynomial (Fin N ⊕ Fin N) K) = MvPolynomial.C 2 from (map_ofNat _ 2).symm,
      ← map_mul, hu, map_one]
  have hT : (MvPolynomial.C t : MvPolynomial (Fin N ⊕ Fin N) K) ^ 2 = -1 := by
    rw [← map_pow, ht', map_neg, map_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hA : bilin (A i) = MvPolynomial.C u * bilin (G i) + MvPolynomial.C u * bilin (G' i) :=
    SosSqrt_bilin_comb (G i) (G' i) u u
  have hB : bilin (B i) = MvPolynomial.C (t * u) * bilin (G i)
      + MvPolynomial.C (-t * u) * bilin (G' i) :=
    SosSqrt_bilin_comb (G i) (G' i) (t * u) (-t * u)
  rw [hA, hB]
  simp only [map_mul, map_neg]
  exact SosSqrt_alg (MvPolynomial.C u) (MvPolynomial.C t) _ _ hC hT

theorem remSosSqrtNegOne : RemSosSqrtNegOne := by
  intro N r F F' hF K _ hK hi
  have hP : ProdRep K N r :=
    ⟨fun i x y => ((F i x y : ℤ) : K), fun i x y => ((F' i x y : ℤ) : K),
      RingCSP.A3.sos_all_rings N r F F' hF K⟩
  exact sigmaF_le (sqRep_of_prodRep_sqrt hK hi hP)

theorem remSosCharTwo : RemSosCharTwo := by
  intro K _ _ N
  have hb : bilin (fun _ _ : Fin N => (1 : K)) =
      (∑ x : Fin N, MvPolynomial.X (Sum.inl x)) * ∑ y : Fin N, MvPolynomial.X (Sum.inr y) := by
    unfold bilin
    rw [Finset.sum_mul_sum]
    simp
  have hS : (∑ x : Fin N, MvPolynomial.X (Sum.inl x) : MvPolynomial (Fin N ⊕ Fin N) K) ^ 2
      = ∑ x : Fin N, MvPolynomial.X (Sum.inl x) ^ 2 :=
    sum_pow_char (p := 2) _ _
  have hT : (∑ y : Fin N, MvPolynomial.X (Sum.inr y) : MvPolynomial (Fin N ⊕ Fin N) K) ^ 2
      = ∑ y : Fin N, MvPolynomial.X (Sum.inr y) ^ 2 :=
    sum_pow_char (p := 2) _ _
  have hsq : sqNorms K N = bilin (fun _ _ : Fin N => (1 : K)) ^ 2 := by
    rw [hb, mul_pow, hS, hT]
    rfl
  refine ⟨hsq, sigmaF_le (k := 1) ⟨fun _ => fun _ _ => 1, ?_⟩⟩
  rw [Fin.sum_univ_one]
  exact hsq

end RingCSP.LastB
