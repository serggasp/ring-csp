module

public import RingCSP.Group2.G2Defs

@[expose] public section

namespace RingCSP.Group2

variable {σ : Type}

private lemma genfunL1_l1_eq_sum_of_subset (P : MvPolynomial σ ℤ) (T : Finset (σ →₀ ℕ))
    (hT : P.support ⊆ T) : l1 P = ∑ e ∈ T, |P.coeff e| := by
  unfold l1
  apply Finset.sum_subset hT
  intro x _ hx
  rw [MvPolynomial.notMem_support_iff.mp hx, abs_zero]

theorem l1_nonneg (P : MvPolynomial σ ℤ) : 0 ≤ l1 P := by
  unfold l1
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem abs_coeff_le_l1 (P : MvPolynomial σ ℤ) (e : σ →₀ ℕ) : |P.coeff e| ≤ l1 P := by
  by_cases h : e ∈ P.support
  · unfold l1
    exact Finset.single_le_sum (f := fun x => |P.coeff x|) (fun x _ => abs_nonneg _) h
  · rw [MvPolynomial.notMem_support_iff.mp h, abs_zero]
    exact l1_nonneg P

theorem l1_zero : l1 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [l1]

theorem l1_one : l1 (1 : MvPolynomial σ ℤ) = 1 := by
  simp [l1]

theorem l1_monomial_le (e : σ →₀ ℕ) (a : ℤ) : l1 (MvPolynomial.monomial e a) ≤ |a| := by
  classical
  rw [genfunL1_l1_eq_sum_of_subset _ {e} MvPolynomial.support_monomial_subset, Finset.sum_singleton]
  rw [MvPolynomial.coeff_monomial, if_pos rfl]

theorem l1_add_le (P Q : MvPolynomial σ ℤ) : l1 (P + Q) ≤ l1 P + l1 Q := by
  classical
  rw [genfunL1_l1_eq_sum_of_subset (P + Q) (P.support ∪ Q.support) MvPolynomial.support_add,
    genfunL1_l1_eq_sum_of_subset P (P.support ∪ Q.support) (fun x hx => Finset.mem_union_left _ hx),
    genfunL1_l1_eq_sum_of_subset Q (P.support ∪ Q.support) (fun x hx => Finset.mem_union_right _ hx),
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  rw [MvPolynomial.coeff_add]
  exact abs_add_le _ _

theorem l1_sum_le {ι : Type} (T : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1 (∑ i ∈ T, f i) ≤ ∑ i ∈ T, l1 (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := l1_add_le (f a) (∑ i ∈ s, f i)
    linarith

theorem l1_mul_le (P Q : MvPolynomial σ ℤ) : l1 (P * Q) ≤ l1 P * l1 Q := by
  classical
  have key : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    calc P * Q = (∑ a ∈ P.support, MvPolynomial.monomial a (P.coeff a)) *
          (∑ b ∈ Q.support, MvPolynomial.monomial b (Q.coeff b)) := by
          rw [← MvPolynomial.as_sum, ← MvPolynomial.as_sum]
      _ = _ := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [MvPolynomial.monomial_mul_monomial]
  calc l1 (P * Q) = l1 (∑ a ∈ P.support, ∑ b ∈ Q.support,
        MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b)) := by rw [key]
    _ ≤ ∑ a ∈ P.support, l1 (∑ b ∈ Q.support,
        MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b)) := l1_sum_le _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support,
        l1 (MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b)) :=
          Finset.sum_le_sum fun a _ => l1_sum_le _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, |P.coeff a| * |Q.coeff b| :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            (l1_monomial_le _ _).trans (le_of_eq (abs_mul _ _))
    _ = l1 P * l1 Q := by
          unfold l1
          rw [Finset.sum_mul_sum]

theorem l1_prod_le {ι : Type} (T : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1 (∏ i ∈ T, f i) ≤ ∏ i ∈ T, l1 (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [l1_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (l1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (l1_nonneg _))

/-- A polynomial of degree at most `W` in each of `s` indeterminates with coefficients of
absolute value at most `2^W` has `ℓ¹` norm at most `(W+1)^s 2^W`. -/
theorem l1_le_of_bounded {s W : ℕ} (P : MvPolynomial (Fin s) ℤ) (hdeg : ∀ i, P.degreeOf i ≤ W)
    (hc : ∀ e, |P.coeff e| ≤ 2 ^ W) : l1 P ≤ (W + 1) ^ s * 2 ^ W := by
  classical
  set S' : Finset (Fin s →₀ ℕ) :=
    (Finset.univ : Finset (Fin s → Fin (W + 1))).image
      (fun g => Finsupp.equivFunOnFinite.symm (fun i => (g i : ℕ))) with hS'_def
  have hsub : P.support ⊆ S' := by
    intro e he
    have hg : ∀ i, e i < W + 1 := fun i =>
      Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf i he).trans (hdeg i))
    rw [hS'_def, Finset.mem_image]
    refine ⟨fun i => ⟨e i, hg i⟩, Finset.mem_univ _, ?_⟩
    ext i
    simp
  have hcard : (S'.card : ℤ) ≤ ((W : ℤ) + 1) ^ s := by
    have h1 : S'.card ≤ (W + 1) ^ s := by
      calc S'.card ≤ (Finset.univ : Finset (Fin s → Fin (W + 1))).card := Finset.card_image_le
        _ = (W + 1) ^ s := by simp
    exact_mod_cast h1
  calc l1 P = ∑ e ∈ S', |P.coeff e| := genfunL1_l1_eq_sum_of_subset P S' hsub
    _ ≤ S'.card • (2 : ℤ) ^ W := Finset.sum_le_card_nsmul _ _ _ (fun e _ => hc e)
    _ = (S'.card : ℤ) * 2 ^ W := nsmul_eq_mul _ _
    _ ≤ ((W : ℤ) + 1) ^ s * 2 ^ W := mul_le_mul_of_nonneg_right hcard (by positivity)

end RingCSP.Group2
