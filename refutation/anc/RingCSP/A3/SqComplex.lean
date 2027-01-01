module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.SqRings

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

private lemma sosc_bilin_comb {N : ℕ} (M M' : Fin N → Fin N → ℂ) (c d : ℂ) :
    bilin (fun x y => c * M x y + d * M' x y)
      = MvPolynomial.C c * bilin M + MvPolynomial.C d * bilin M' := by
  unfold bilin
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [map_add, map_mul]
  ring

private lemma sosc_alg {R : Type} [CommRing R] (u t a b : R) (hu : 2 * u = 1) (ht : t ^ 2 = -1) :
    a * b = (u * a + u * b) ^ 2 + (t * u * a + -t * u * b) ^ 2 := by
  linear_combination (-(u ^ 2 * (a - b) ^ 2)) * ht + (-(2 * u + 1) * a * b) * hu

theorem sos_complex : SosComplex := by
  intro N r F F' h
  have hc := sos_all_rings N r F F' h ℂ
  let A : Fin r → Fin N → Fin N → ℂ :=
    fun i x y => (1 / 2 : ℂ) * (F i x y : ℂ) + (1 / 2 : ℂ) * (F' i x y : ℂ)
  let B : Fin r → Fin N → Fin N → ℂ :=
    fun i x y => (Complex.I / 2) * (F i x y : ℂ) + (-Complex.I / 2) * (F' i x y : ℂ)
  refine ⟨fun j => Fin.append A B (Fin.cast (two_mul r) j), ?_⟩
  rw [hc]
  have hsplit : ∑ j : Fin (2 * r), bilin (Fin.append A B (Fin.cast (two_mul r) j)) ^ 2
      = ∑ j : Fin (r + r), bilin (Fin.append A B j) ^ 2 :=
    Fintype.sum_equiv (finCongr (two_mul r)) _ _ fun _ => rfl
  rw [hsplit, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← Finset.sum_add_distrib]
  have hu : (2 : MvPolynomial (Fin N ⊕ Fin N) ℂ) * MvPolynomial.C (1 / 2) = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul]
    norm_num
  have hI : (MvPolynomial.C Complex.I : MvPolynomial (Fin N ⊕ Fin N) ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hv : (MvPolynomial.C (Complex.I / 2) : MvPolynomial (Fin N ⊕ Fin N) ℂ)
      = MvPolynomial.C Complex.I * MvPolynomial.C (1 / 2) := by
    rw [← map_mul]
    congr 1
    ring
  have hw : (MvPolynomial.C (-Complex.I / 2) : MvPolynomial (Fin N ⊕ Fin N) ℂ)
      = -MvPolynomial.C Complex.I * MvPolynomial.C (1 / 2) := by
    rw [← map_neg, ← map_mul]
    congr 1
    ring
  refine Finset.sum_congr rfl fun i _ => ?_
  have hA : bilin (A i) = MvPolynomial.C (1 / 2 : ℂ) * bilin (fun x y => (F i x y : ℂ))
      + MvPolynomial.C (1 / 2 : ℂ) * bilin (fun x y => (F' i x y : ℂ)) :=
    sosc_bilin_comb (fun x y => (F i x y : ℂ)) (fun x y => (F' i x y : ℂ)) _ _
  have hB : bilin (B i) = MvPolynomial.C (Complex.I / 2) * bilin (fun x y => (F i x y : ℂ))
      + MvPolynomial.C (-Complex.I / 2) * bilin (fun x y => (F' i x y : ℂ)) :=
    sosc_bilin_comb (fun x y => (F i x y : ℂ)) (fun x y => (F' i x y : ℂ)) _ _
  rw [hA, hB, hv, hw]
  exact sosc_alg _ _ _ _ hu hI

end RingCSP.A3
