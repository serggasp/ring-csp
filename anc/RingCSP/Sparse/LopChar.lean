module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {μ : ℕ}
  (b : Module.Basis (Fin μ) (ZMod 2) F)

theorem LopChar_add_left (ξ ξ' η : F) : ip b (ξ + ξ') η = ip b ξ η + ip b ξ' η := by
  unfold ip
  simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]

theorem LopChar_add_right (ξ η η' : F) : ip b ξ (η + η') = ip b ξ η + ip b ξ η' := by
  unfold ip
  simp only [map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

theorem LopChar_sum_left (S : Finset ℕ) (f : ℕ → F) (η : F) :
    ∑ v ∈ S, ip b (f v) η = ip b (∑ v ∈ S, f v) η := by
  induction S using Finset.induction_on with
  | empty => simp [ip]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LopChar_add_left, ih]

theorem LopChar_chi_add (z z' : ZMod 2) : chi (z + z') = chi z * chi z' := by
  have hc : ∀ z z' : ZMod 2, chi (z + z') = chi z * chi z' := by decide
  exact hc z z'

theorem LopChar_chi_sum (S : Finset ℕ) (f : ℕ → ZMod 2) :
    chi (∑ v ∈ S, f v) = ∏ v ∈ S, chi (f v) := by
  induction S using Finset.induction_on with
  | empty => simp [chi]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, LopChar_chi_add, ih]

theorem LopChar_orth (ξ : F) :
    ∑ η : F, chi (ip b ξ η) = if ξ = 0 then (Fintype.card F : ℤ) else 0 := by
  have hc1 : chi 1 = -1 := by unfold chi; decide
  by_cases hξ : ξ = 0
  · subst hξ
    simp [ip, chi]
  · rw [if_neg hξ]
    -- pick a coordinate where ξ is nonzero
    have hsome : ∃ i, b.repr ξ i ≠ 0 := by
      by_contra h
      push_neg at h
      apply hξ
      exact b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => h i)
    obtain ⟨i, hi⟩ := hsome
    have hone : b.repr ξ i = 1 := by
      have h01 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact h01 _ hi
    have h1 : ip b ξ (b i) = 1 := by
      simp [ip, Module.Basis.repr_self, Finsupp.single_apply, hone]
    have key : ∀ η, chi (ip b ξ (η + b i)) = -chi (ip b ξ η) := by
      intro η
      rw [LopChar_add_right, h1, LopChar_chi_add, hc1]
      ring
    have hS : ∑ η : F, chi (ip b ξ η) = -∑ η : F, chi (ip b ξ η) := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ η : F, chi (ip b ξ η)
          = ∑ η : F, chi (ip b ξ (η + b i)) :=
            (Fintype.sum_equiv (Equiv.addRight (b i)) (fun η => chi (ip b ξ (η + b i)))
              (fun η => chi (ip b ξ η)) (fun _ => rfl)).symm
        _ = ∑ η : F, -chi (ip b ξ η) := Finset.sum_congr rfl fun η _ => key η
    linarith

end RingCSP.Sparse
