module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcD5Lex

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

/-- A matrix that becomes unitriangular after a column permutation `π`, for the order given by an
injective key. -/
theorem det_eq_one_or_neg_one_of_unitri {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℚ) (key : ι → List ℕ) (hkey : Function.Injective key) (π : ι → ι)
    (hπ : Function.Injective π) (h1 : ∀ i, M i (π i) = 1)
    (h2 : ∀ i j, M i j ≠ 0 → key j ≤ key (π i)) : M.det = 1 ∨ M.det = -1 := by
  let σ : Equiv.Perm ι := Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ)
  have hdet := Matrix.det_permute' σ M
  let _ : LinearOrder ι := LinearOrder.lift' (key ∘ π) (hkey.comp hπ)
  have hN : (M.submatrix id σ).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [σ, h1]
    · intro i j hij
      by_contra hne
      have := h2 i (π j) hne
      have hlt : key (π i) < key (π j) := hij
      exact absurd this (not_le.mpr hlt)
  rw [hN] at hdet
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs] at hdet
  · left; simpa using hdet.symm
  · right; simp at hdet; linarith

theorem gram_det (E : ℕ) : (gram E).det = 1 ∨ (gram E).det = -1 := by
  refine det_eq_one_or_neg_one_of_unitri (gram E) psort ?_ Nat.Partition.conjugate ?_
    (gram_conj E) (gram_lex E)
  · intro μ ν h
    apply Nat.Partition.ext
    rw [← Multiset.sort_eq μ.parts (· ≥ ·), ← Multiset.sort_eq ν.parts (· ≥ ·)]
    exact congrArg _ h
  · intro μ ν h
    rw [← Nat.Partition.conjugate_conjugate μ, ← Nat.Partition.conjugate_conjugate ν, h]

end RingCSP.Rcsp.Pc
