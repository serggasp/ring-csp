module

public import RingCSP.SpecLastB
public import RingCSP.LastB.SosReps

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

/-- `f f' = (h(f+f'))^2 + (-1)(h(f-f'))^2` when `2h = 1`. -/
theorem SosOdd_key {R : Type} [CommRing R] (h P Q : R) (hh : 2 * h = 1) :
    P * Q = (h * (P + Q)) ^ 2 + (-1) * (h * (P + (-1) * Q)) ^ 2 := by
  linear_combination (-(1 + 2 * h) * (P * Q)) * hh

/-- Square number `q = (a, i)`: for `a = 0` the sum form of product `i`, otherwise the
difference form. -/
noncomputable def SosOdd_H {K : Type} [Field K] (p N k : ℕ) (G G' : Fin k → Fin N → Fin N → K)
    (q : Fin p × Fin k) : Fin N → Fin N → K :=
  if (q.1 : ℕ) = 0 then fun x y => (2⁻¹ : K) * (G q.2 x y + G' q.2 x y)
  else fun x y => (2⁻¹ : K) * (G q.2 x y + (-1) * G' q.2 x y)

theorem sqRep_of_prodRep_odd {K : Type} [Field K] {p : ℕ} [CharP K p] (hp : p.Prime) (h2 : p ≠ 2)
    {N k : ℕ} (h : ProdRep K N k) : SqRep K N (p * k) := by
  have h2K : (2 : K) ≠ 0 := by
    intro h20
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by exact_mod_cast h20)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
  obtain ⟨G, G', hG⟩ := h
  have hn : ((n : ℕ) : MvPolynomial (Fin N ⊕ Fin N) K) = -1 := by
    have h0 : ((n + 1 : ℕ) : K) = 0 := CharP.cast_eq_zero K (n + 1)
    have h1 : (n : K) = -1 := by
      push_cast at h0
      linear_combination h0
    rw [← map_natCast MvPolynomial.C n, h1, map_neg, map_one]
  have hh' : (2 : MvPolynomial (Fin N ⊕ Fin N) K) * MvPolynomial.C 2⁻¹ = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul, mul_inv_cancel₀ h2K, map_one]
  have hplus : ∀ i : Fin k, bilin (fun x y => (2⁻¹ : K) * (G i x y + G' i x y)) =
      MvPolynomial.C 2⁻¹ * (bilin (G i) + bilin (G' i)) := by
    intro i
    have e1 := bilin_mul (2⁻¹ : K) (fun x y => G i x y + G' i x y)
    have e2 := bilin_add (G i) (G' i)
    rw [e2] at e1
    exact e1
  have hneg : ∀ i : Fin k, bilin (fun x y => (-1 : K) * G' i x y) =
      (-1 : MvPolynomial (Fin N ⊕ Fin N) K) * bilin (G' i) := by
    intro i
    rw [bilin_mul (-1) (G' i), map_neg, map_one]
  have hminus : ∀ i : Fin k, bilin (fun x y => (2⁻¹ : K) * (G i x y + (-1) * G' i x y)) =
      MvPolynomial.C 2⁻¹ * (bilin (G i) + (-1) * bilin (G' i)) := by
    intro i
    have e1 := bilin_mul (2⁻¹ : K) (fun x y => G i x y + (-1) * G' i x y)
    have e2 : bilin (fun x y => G i x y + (-1) * G' i x y) =
        bilin (G i) + bilin (fun x y => (-1 : K) * G' i x y) := bilin_add _ _
    rw [e2, hneg] at e1
    exact e1
  have hsplit : ∀ i : Fin k, bilin (G i) * bilin (G' i) =
      ∑ a : Fin (n + 1), (bilin (SosOdd_H (n + 1) N k G G' (a, i))) ^ 2 := by
    intro i
    have hz : SosOdd_H (n + 1) N k G G' ((0 : Fin (n + 1)), i) =
        fun x y => (2⁻¹ : K) * (G i x y + G' i x y) := by
      simp [SosOdd_H]
    have hs : ∀ a : Fin n, SosOdd_H (n + 1) N k G G' (a.succ, i) =
        fun x y => (2⁻¹ : K) * (G i x y + (-1) * G' i x y) := by
      intro a
      simp [SosOdd_H]
    rw [Fin.sum_univ_succ, hz]
    simp only [hs]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hplus i, hminus i, hn]
    exact SosOdd_key _ _ _ hh'
  refine ⟨fun j => SosOdd_H (n + 1) N k G G' (finProdFinEquiv.symm j), ?_⟩
  have hE := Equiv.sum_comp finProdFinEquiv.symm
    (fun q : Fin (n + 1) × Fin k => (bilin (SosOdd_H (n + 1) N k G G' q)) ^ 2)
  rw [hG, hE, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun i _ => hsplit i

theorem remSosSigmaOdd : RemSosSigmaOdd := by
  intro K _ p _ hp h2 N
  exact sigmaF_le (sqRep_of_prodRep_odd hp h2 (prodRep_betaF K N))

end RingCSP.LastB
