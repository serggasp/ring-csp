module

public import RingCSP.SpecA3

@[expose] public section

namespace RingCSP.SumSq2

open RingCSPSpecA3

/-- The substitution `X_x ↦ X_x` for `x < N` and `X_x ↦ 0` for `x ≥ N` (and likewise for `Y`). -/
private noncomputable def Restrict_g (N M : ℕ) :
    Fin M ⊕ Fin M → MvPolynomial (Fin N ⊕ Fin N) ℤ
  | Sum.inl x => if h : (x : ℕ) < N then MvPolynomial.X (Sum.inl ⟨x, h⟩) else 0
  | Sum.inr y => if h : (y : ℕ) < N then MvPolynomial.X (Sum.inr ⟨y, h⟩) else 0

/-- Sums over `Fin M` whose terms vanish for indices `≥ N` reduce to sums over `Fin N`. -/
private lemma Restrict_sum {M N : ℕ} (hNM : N ≤ M) {R : Type} [AddCommMonoid R]
    (f : Fin M → R) (hf : ∀ x : Fin M, N ≤ (x : ℕ) → f x = 0) :
    ∑ x : Fin M, f x = ∑ x : Fin N, f (Fin.castLE hNM x) := by
  have hmap : ∑ x : Fin N, f (Fin.castLE hNM x)
      = ∑ x ∈ (Finset.univ : Finset (Fin N)).map (Fin.castLEEmb hNM), f x := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply hf
  by_contra hlt
  apply hx
  exact Finset.mem_map.2 ⟨⟨x, not_le.1 hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma Restrict_g_castLE_inl {M N : ℕ} (hNM : N ≤ M) (x : Fin N) :
    Restrict_g N M (Sum.inl (Fin.castLE hNM x)) = MvPolynomial.X (Sum.inl x) := by
  simp [Restrict_g]

private lemma Restrict_g_castLE_inr {M N : ℕ} (hNM : N ≤ M) (x : Fin N) :
    Restrict_g N M (Sum.inr (Fin.castLE hNM x)) = MvPolynomial.X (Sum.inr x) := by
  simp [Restrict_g]

private lemma Restrict_g_inl_zero {M N : ℕ} (x : Fin M) (hx : N ≤ (x : ℕ)) :
    Restrict_g N M (Sum.inl x) = 0 := by
  simp [Restrict_g, not_lt.2 hx]

private lemma Restrict_g_inr_zero {M N : ℕ} (y : Fin M) (hy : N ≤ (y : ℕ)) :
    Restrict_g N M (Sum.inr y) = 0 := by
  simp [Restrict_g, not_lt.2 hy]

/-- Setting `X_x = Y_y = 0` for `x, y ≥ N` in an identity with `M ≥ N` variables of each kind. -/
theorem sos_restrict {M N r : ℕ} (hNM : N ≤ M) (F F' : Fin r → Fin M → Fin M → ℤ)
    (h : SosIdentity M r F F') :
    SosIdentity N r (fun i x y => F i (Fin.castLE hNM x) (Fin.castLE hNM y))
      (fun i x y => F' i (Fin.castLE hNM x) (Fin.castLE hNM y)) := by
  classical
  unfold SosIdentity at h ⊢
  -- The image of `sqNorms` under the substitution.
  have hsq : MvPolynomial.aeval (Restrict_g N M) (sqNorms ℤ M) = sqNorms ℤ N := by
    unfold sqNorms
    simp only [map_mul, map_sum, map_pow, MvPolynomial.aeval_X]
    have hx : ∀ x : Fin M, N ≤ (x : ℕ) → Restrict_g N M (Sum.inl x) ^ 2 = 0 :=
      fun x hx => by rw [Restrict_g_inl_zero x hx]; ring
    have hy : ∀ y : Fin M, N ≤ (y : ℕ) → Restrict_g N M (Sum.inr y) ^ 2 = 0 :=
      fun y hy => by rw [Restrict_g_inr_zero y hy]; ring
    rw [Restrict_sum hNM (fun x => Restrict_g N M (Sum.inl x) ^ 2) hx,
      Restrict_sum hNM (fun y => Restrict_g N M (Sum.inr y) ^ 2) hy]
    simp only [Restrict_g_castLE_inl, Restrict_g_castLE_inr]
  -- The image of a bilinear form.
  have hbil : ∀ G : Fin M → Fin M → ℤ,
      MvPolynomial.aeval (Restrict_g N M) (bilin G)
        = bilin (fun x y : Fin N => G (Fin.castLE hNM x) (Fin.castLE hNM y)) := by
    intro G
    unfold bilin
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    rw [Restrict_sum hNM _ (fun x hx => by
      rw [Restrict_g_inl_zero x hx]
      simp only [zero_mul, Finset.sum_const_zero, mul_zero])]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Restrict_sum hNM _ (fun y hy => by
      rw [Restrict_g_inr_zero y hy]
      simp only [mul_zero])]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Restrict_g_castLE_inl, Restrict_g_castLE_inr]
    simp
  have hh := congrArg (MvPolynomial.aeval (Restrict_g N M)) h
  rw [map_sum, hsq] at hh
  simp only [map_mul, hbil] at hh
  exact hh

end RingCSP.SumSq2
