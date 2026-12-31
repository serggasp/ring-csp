module

public import RingCSP.SpecLastB
public import RingCSP.A3.SqRings

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

theorem bilin_add {K : Type} [Field K] {N : ℕ} (G G' : Fin N → Fin N → K) :
    bilin (fun x y => G x y + G' x y) = bilin G + bilin G' := by
  unfold bilin
  simp only [map_add, add_mul, Finset.sum_add_distrib]

theorem bilin_mul {K : Type} [Field K] {N : ℕ} (a : K) (G : Fin N → Fin N → K) :
    bilin (fun x y => a * G x y) = MvPolynomial.C a * bilin G := by
  unfold bilin
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_mul]
  ring

theorem SosReps_bilin_single {K : Type} [Field K] {N : ℕ} (p : Fin N × Fin N) :
    bilin (fun x y : Fin N => if (x, y) = p then (1 : K) else 0) =
      MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) := by
  rcases p with ⟨a, b⟩
  unfold bilin
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy
      simp [hy]
    · intro h
      exact absurd (Finset.mem_univ b) h
  · intro x _ hx
    simp [hx]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem sqRep_trivial (K : Type) [Field K] (N : ℕ) : SqRep K N (N * N) := by
  refine ⟨fun k x y => if (x, y) = finProdFinEquiv.symm k then 1 else 0, ?_⟩
  have h1 : ∀ k : Fin (N * N),
      bilin (fun x y : Fin N => if (x, y) = finProdFinEquiv.symm k then (1 : K) else 0) ^ 2 =
        (MvPolynomial.X (Sum.inl (finProdFinEquiv.symm k).1) *
          MvPolynomial.X (Sum.inr (finProdFinEquiv.symm k).2)) ^ 2 := by
    intro k
    rw [SosReps_bilin_single]
  simp only [h1]
  rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun p : Fin N × Fin N => (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2)) ^ 2),
    Fintype.sum_prod_type]
  unfold sqNorms
  rw [Finset.sum_mul_sum]
  simp only [mul_pow]

theorem prodRep_of_sqRep {K : Type} [Field K] {N k : ℕ} (h : SqRep K N k) : ProdRep K N k := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, G, ?_⟩
  rw [hG]
  simp only [sq]

theorem sigmaF_le {K : Type} [Field K] {N k : ℕ} (h : SqRep K N k) : sigmaF K N ≤ k := by
  unfold sigmaF
  exact Nat.sInf_le h

theorem betaF_le {K : Type} [Field K] {N k : ℕ} (h : ProdRep K N k) : betaF K N ≤ k := by
  unfold betaF
  exact Nat.sInf_le h

theorem sqRep_sigmaF (K : Type) [Field K] (N : ℕ) : SqRep K N (sigmaF K N) := by
  unfold sigmaF
  exact Nat.sInf_mem (s := {k | SqRep K N k}) ⟨N * N, sqRep_trivial K N⟩

theorem prodRep_betaF (K : Type) [Field K] (N : ℕ) : ProdRep K N (betaF K N) := by
  unfold betaF
  exact Nat.sInf_mem (s := {k | ProdRep K N k}) ⟨N * N, prodRep_of_sqRep (sqRep_trivial K N)⟩

theorem remSosBeta : RemSosBeta := by
  intro N r F F' hF K _
  exact betaF_le ⟨fun i x y => ((F i x y : ℤ) : K), fun i x y => ((F' i x y : ℤ) : K),
    RingCSP.A3.sos_all_rings N r F F' hF K⟩

theorem sosAttained : SosAttained := fun K _ N => ⟨sqRep_sigmaF K N, prodRep_betaF K N⟩

end RingCSP.LastB
