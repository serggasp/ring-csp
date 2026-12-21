module

public import RingCSP.A3.A3Defs
public import RingCSP.Rcsp.PcA2Sum

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open RingCSP.Rcsp RingCSP.Rcsp.Pc

theorem sum_quadForm (lam : ℕ) :
    ∑ θ ∈ Finset.range (4 * hch lam + 1), quadForm lam (Apc lam θ) = sqNorms ℤ (2 ^ lam) := by
  have hswap : ∀ (F : ℕ → Fin (2 ^ lam) → Fin (2 ^ lam) → Fin (2 ^ lam) → Fin (2 ^ lam) →
      MvPolynomial (Fin (2 ^ lam) ⊕ Fin (2 ^ lam)) ℤ),
      ∑ θ ∈ Finset.range (4 * hch lam + 1), ∑ x, ∑ y, ∑ u, ∑ v, F θ x y u v =
        ∑ x, ∑ y, ∑ u, ∑ v, ∑ θ ∈ Finset.range (4 * hch lam + 1), F θ x y u v := by
    intro F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
  unfold quadForm
  rw [hswap]
  simp_rw [← Finset.sum_mul, ← map_sum]
  simp_rw [Apc_sum lam _ _ _ _ (Fin.is_lt _) (Fin.is_lt _) (Fin.is_lt _) (Fin.is_lt _)]
  unfold sqNorms
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
  · simp; ring
  · intro v _ hv
    simp [Fin.val_eq_val, Ne.symm hv]
  · simp
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [Fin.val_eq_val, Ne.symm hu]
  · simp

end RingCSP.A3
