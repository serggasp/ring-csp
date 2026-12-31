module

public import RingCSP.SpecSpaceLogW

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpaceLogW

/-- Splitting off the first digit: `kronIdx (s+1) D e = e 0 + (D+1) * kronIdx s D (tail e)`. -/
theorem Kron_idx_succ (s D : ℕ) (e : Fin (s + 1) → ℕ) :
    kronIdx (s + 1) D e = e 0 + (D + 1) * kronIdx s D (fun i => e i.succ) := by
  unfold kronIdx
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The digits in `{0, …, D}` determine the index. -/
theorem Kron_idx_inj : ∀ (s D : ℕ) (e m : Fin s → ℕ), (∀ i, e i ≤ D) → (∀ i, m i ≤ D) →
    kronIdx s D e = kronIdx s D m → e = m
  | 0, _, e, m, _, _, _ => funext fun i => i.elim0
  | s + 1, D, e, m, he, hm, h => by
    rw [Kron_idx_succ, Kron_idx_succ] at h
    have h0 : e 0 = m 0 := by
      have h1 := congrArg (· % (D + 1)) h
      simp only [Nat.add_mul_mod_self_left] at h1
      rw [Nat.mod_eq_of_lt (by have := he 0; omega), Nat.mod_eq_of_lt (by have := hm 0; omega)] at h1
      exact h1
    rw [h0] at h
    have h2 := Nat.add_left_cancel h
    have h3 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos D) h2
    have ht := Kron_idx_inj s D (fun i => e i.succ) (fun i => m i.succ)
      (fun i => he i.succ) (fun i => hm i.succ) h3
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h0
    · exact congrFun ht j

/-- The index is below `(D+1)^s` when every digit is at most `D`. -/
theorem Kron_idx_lt : ∀ (s D : ℕ) (e : Fin s → ℕ), (∀ i, e i ≤ D) → kronIdx s D e < (D + 1) ^ s
  | 0, _, _, _ => by simp [kronIdx]
  | s + 1, D, e, he => by
    rw [Kron_idx_succ, pow_succ']
    have hA := Kron_idx_lt s D (fun i => e i.succ) (fun i => he i.succ)
    have h0 := he 0
    calc e 0 + (D + 1) * kronIdx s D (fun i => e i.succ)
        ≤ D + (D + 1) * kronIdx s D (fun i => e i.succ) := by omega
      _ < (D + 1) * kronIdx s D (fun i => e i.succ) + (D + 1) := by omega
      _ = (D + 1) * (kronIdx s D (fun i => e i.succ) + 1) := by ring
      _ ≤ (D + 1) * (D + 1) ^ s := Nat.mul_le_mul_left _ hA

/-- The monomial `X^(kronIdx d)` written as a product of powers of `X`. -/
theorem Kron_prod (s D : ℕ) (d : Fin s → ℕ) :
    ∏ i : Fin s, ((Polynomial.X : Polynomial ℤ) ^ ((D + 1) ^ (i : ℕ))) ^ (d i) =
      Polynomial.X ^ kronIdx s D d := by
  unfold kronIdx
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- **M6.** The Kronecker substitution. -/
theorem kronSubst : KronSubst := by
  intro s D P hP
  have hbox : ∀ d ∈ P.support, ∀ i, d i ≤ D := fun d hd i =>
    (MvPolynomial.monomial_le_degreeOf i hd).trans (hP i)
  have hexp : kronPoly s D P =
      ∑ d ∈ P.support, Polynomial.C (P.coeff d) * Polynomial.X ^ (kronIdx s D d) := by
    unfold kronPoly
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    apply Finset.sum_congr rfl
    intro d _
    rw [Kron_prod]
    simp
  have hpos : 0 < (D + 1) ^ s := pow_pos (Nat.succ_pos D) s
  refine ⟨?_, ?_⟩
  · rw [hexp]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _
      (n := (D + 1) ^ s - 1) fun d hd => ?_) (by omega)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (by have := Kron_idx_lt s D d (hbox d hd); omega)
  · intro e he
    refine ⟨Kron_idx_lt s D e he, ?_⟩
    rw [hexp, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    have hcongr : ∀ d ∈ P.support,
        (if kronIdx s D e = kronIdx s D d then P.coeff d else 0) =
          (if Finsupp.equivFunOnFinite.symm e = d then P.coeff d else 0) := by
      intro d hd
      have hiff : kronIdx s D e = kronIdx s D d ↔ Finsupp.equivFunOnFinite.symm e = d := by
        constructor
        · intro h
          apply DFunLike.coe_injective
          rw [Finsupp.coe_equivFunOnFinite_symm]
          exact Kron_idx_inj s D e d he (hbox d hd) h
        · intro h
          subst h
          rfl
      simp only [hiff]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (by simpa [MvPolynomial.mem_support_iff] using h : P.coeff _ = 0).symm

end RingCSP.SpaceLogW
