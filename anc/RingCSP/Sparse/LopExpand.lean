module

public import RingCSP.Sparse.LopChar

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {μ : ℕ}
  (b : Module.Basis (Fin μ) (ZMod 2) F)

theorem LopExpand_factor (τ z : ZMod 2) :
    1 + chi τ * chi z = if z = τ then (2 : ℤ) else 0 := by
  have h : ∀ τ z : ZMod 2, 1 + chi τ * chi z = if z = τ then (2 : ℤ) else 0 := by decide
  exact h τ z

theorem LopExpand_prod (T : Finset ℕ) (τ : ℕ → ZMod 2) (ξ η : F) :
    ∏ v ∈ T, (1 + chi (τ v) * chi (ip b (ξ ^ v) η)) =
      if ∀ v ∈ T, ip b (ξ ^ v) η = τ v then (2 : ℤ) ^ T.card else 0 := by
  simp only [LopExpand_factor]
  by_cases h : ∀ v ∈ T, ip b (ξ ^ v) η = τ v
  · rw [if_pos h, Finset.prod_congr rfl (fun v hv => if_pos (h v hv)), Finset.prod_const]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨v, hv, hne⟩ := h
    exact Finset.prod_eq_zero hv (if_neg hne)

theorem LopExpand_sum (T : Finset ℕ) (τ : ℕ → ZMod 2) :
    ∑ ξ : F, ∑ η : F, ∏ v ∈ T, (1 + chi (τ v) * chi (ip b (ξ ^ v) η)) =
      ∑ S ∈ T.powerset, chi (∑ v ∈ S, τ v) *
        ∑ ξ : F, ∑ η : F, chi (∑ v ∈ S, ip b (ξ ^ v) η) := by
  have hexp : ∀ ξ η : F, ∏ v ∈ T, (1 + chi (τ v) * chi (ip b (ξ ^ v) η)) =
      ∑ S ∈ T.powerset, chi (∑ v ∈ S, τ v) * chi (∑ v ∈ S, ip b (ξ ^ v) η) := by
    intro ξ η
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.prod_mul_distrib, ← LopChar_chi_sum S τ, ← LopChar_chi_sum S (fun v => ip b (ξ ^ v) η)]
  simp only [hexp, Finset.mul_sum]
  calc ∑ ξ : F, ∑ η : F, ∑ S ∈ T.powerset, chi (∑ v ∈ S, τ v) * chi (∑ v ∈ S, ip b (ξ ^ v) η)
      = ∑ ξ : F, ∑ S ∈ T.powerset, ∑ η : F, chi (∑ v ∈ S, τ v) * chi (∑ v ∈ S, ip b (ξ ^ v) η) :=
        Finset.sum_congr rfl fun ξ _ => Finset.sum_comm
    _ = ∑ S ∈ T.powerset, ∑ ξ : F, ∑ η : F, chi (∑ v ∈ S, τ v) * chi (∑ v ∈ S, ip b (ξ ^ v) η) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun S _ => by
        rw [Finset.sum_comm]

end RingCSP.Sparse
