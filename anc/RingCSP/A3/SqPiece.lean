module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.SqExact

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open RingCSP.Rcsp RingCSP.Rcsp.Pc

open MvPolynomial in
private theorem sqPiece_gen {N k : ℕ} (c : Fin N → Fin N → Fin N → Fin N → ℤ) (P Q : Fin k → Fin N → Fin N → ℤ)
    (hA : ∀ x y u v, c x y u v = ∑ i, P i x y * Q i u v) :
    (∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ v : Fin N,
      C (c x y u v) * X (Sum.inl x) * X (Sum.inr y) * X (Sum.inl u) * X (Sum.inr v) :
        MvPolynomial (Fin N ⊕ Fin N) ℤ) =
      ∑ i, bilin (P i) * bilin (Q i) := by
  have e : ∀ x y u v, (C (c x y u v) * X (Sum.inl x) * X (Sum.inr y) * X (Sum.inl u) * X (Sum.inr v) :
        MvPolynomial (Fin N ⊕ Fin N) ℤ) = ∑ i, (C (P i x y) * X (Sum.inl x) * X (Sum.inr y)) *
          (C (Q i u v) * X (Sum.inl u) * X (Sum.inr v)) := by
    intro x y u v
    rw [hA, map_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]; ring
  simp only [e, bilin, Finset.sum_mul_sum]
  set t : Fin k → Fin N → Fin N → Fin N → Fin N → MvPolynomial (Fin N ⊕ Fin N) ℤ :=
    fun i x y u v => C (P i x y) * X (Sum.inl x) * X (Sum.inr y) *
      (C (Q i u v) * X (Sum.inl u) * X (Sum.inr v)) with ht
  calc ∑ x, ∑ y, ∑ u, ∑ v, ∑ i, t i x y u v
      = ∑ x, ∑ y, ∑ u, ∑ i, ∑ v, t i x y u v := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ i, ∑ u, ∑ v, t i x y u v := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ x, ∑ i, ∑ y, ∑ u, ∑ v, t i x y u v := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ y, ∑ u, ∑ v, t i x y u v := Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ u, ∑ y, ∑ v, t i x y u v := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm

private theorem sqPiece_fin_sum {k K : ℕ} (hk : k = K) (f : ℕ → ℤ) :
    ∑ i : Fin k, f i = ∑ ℓ ∈ Finset.range K, f ℓ := by
  subst hk; exact Fin.sum_univ_eq_sum_range f k

open MvPolynomial in
theorem piece_forms (lam θ : ℕ) :
    ∃ F F' : Fin (kPc lam θ) → Fin (2 ^ lam) → Fin (2 ^ lam) → ℤ,
      quadForm lam (Apc lam θ) = ∑ i, bilin (F i) * bilin (F' i) := by
  by_cases hrc : Fintype.card (RowIdx (hch lam) (sθ lam θ)) ≤
      Fintype.card (ColIdx (hch lam) (sθ lam θ))
  · have hk : kPc lam θ = Fintype.card (RowIdx (hch lam) (sθ lam θ)) := min_eq_left hrc
    refine ⟨fun i x y => frP lam θ x y i, fun i a b => hrP lam θ b a i, ?_⟩
    rw [← sqPiece_gen (fun x y a b => Apc lam θ x y b a)]
    · unfold quadForm
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      ring
    · intro x y a b
      rw [Apc_row_exact lam θ x y b a x.2 y.2 b.2 a.2, ← sqPiece_fin_sum hk]
  · have hk : kPc lam θ = Fintype.card (ColIdx (hch lam) (sθ lam θ)) :=
      min_eq_right (le_of_not_ge hrc)
    refine ⟨fun i x u => fcP lam θ x u i, fun i v y => hcP lam θ y v i, ?_⟩
    rw [← sqPiece_gen (fun x u v y => Apc lam θ x y u v)]
    · unfold quadForm
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    · intro x u v y
      rw [Apc_col_exact lam θ x y u v x.2 y.2 u.2 v.2, ← sqPiece_fin_sum hk]

end RingCSP.A3
