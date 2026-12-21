module

public import RingCSP.Sparse.LopChar

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {μ : ℕ}
  (b : Module.Basis (Fin μ) (ZMod 2) F)

theorem LopES_empty :
    ∑ ξ : F, ∑ η : F, chi (∑ v ∈ (∅ : Finset ℕ), ip b (ξ ^ v) η) = (Fintype.card F : ℤ) ^ 2 := by
  simp [ip, chi, sq]

theorem LopES_bound (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 N) (hne : S.Nonempty) :
    0 ≤ ∑ ξ : F, ∑ η : F, chi (∑ v ∈ S, ip b (ξ ^ v) η) ∧
      ∑ ξ : F, ∑ η : F, chi (∑ v ∈ S, ip b (ξ ^ v) η) ≤ (N : ℤ) * Fintype.card F := by
  classical
  -- the polynomial `p = ∑_{v ∈ S} X^v`
  set p : Polynomial F := ∑ v ∈ S, Polynomial.X ^ v with hp_def
  have hp_ne : p ≠ 0 := by
    intro h0
    have hc : p.coeff (S.max' hne) = 1 := by
      have hmap := map_sum (Polynomial.lcoeff F (S.max' hne)) (fun v : ℕ => (Polynomial.X : Polynomial F) ^ v) S
      rw [hp_def]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow] at hmap
      rw [hmap]
      simp [S.max'_mem hne]
    rw [h0] at hc
    simp at hc
  have hp_deg : p.natDegree ≤ N := by
    rw [hp_def]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro v hv
    rw [Polynomial.natDegree_X_pow]
    have := hS hv
    rw [Finset.mem_Icc] at this
    exact this.2
  have heval : ∀ ξ : F, p.eval ξ = ∑ v ∈ S, ξ ^ v := by
    intro ξ
    rw [hp_def, ← Polynomial.coe_evalRingHom, map_sum]
    simp
  -- the inner sums
  have hinner : ∀ ξ : F, ∑ η : F, chi (∑ v ∈ S, ip b (ξ ^ v) η) =
      if (∑ v ∈ S, ξ ^ v) = 0 then (Fintype.card F : ℤ) else 0 := by
    intro ξ
    simp only [LopChar_sum_left]
    exact LopChar_orth b _
  -- the zero set of `p` has at most `N` elements
  set Z : Finset F := Finset.univ.filter fun ξ : F => (∑ v ∈ S, ξ ^ v) = 0 with hZ_def
  have hZ_sub : Z ⊆ p.roots.toFinset := by
    intro ξ hξ
    rw [hZ_def, Finset.mem_filter] at hξ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
    show p.eval ξ = 0
    rw [heval]
    exact hξ.2
  have hZ_card : Z.card ≤ N := by
    have h1 := Finset.card_le_card hZ_sub
    have h2 := Multiset.toFinset_card_le p.roots
    have h3 := Polynomial.card_roots' p
    omega
  -- the sum equals `|Z| · |F|`
  have hsum : ∑ ξ : F, ∑ η : F, chi (∑ v ∈ S, ip b (ξ ^ v) η) =
      (Z.card : ℤ) * (Fintype.card F : ℤ) := by
    simp only [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hZ_cast : (Z.card : ℤ) ≤ (N : ℤ) := by exact_mod_cast hZ_card
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right hZ_cast (Nat.cast_nonneg _)

end RingCSP.Sparse
