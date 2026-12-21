module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcN1Homog

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma PcB1Tri_monoOf_cons (a : ℕ) (s : Multiset ℕ) :
    monoOf (a ::ₘ s) = Finsupp.single (a - 1) 1 + monoOf s := by
  unfold monoOf
  rw [← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton, Multiset.toFinsupp_add,
    Multiset.toFinsupp_singleton]

private lemma PcB1Tri_degree_monoOf (s : Multiset ℕ) :
    Finsupp.degree (monoOf s) = Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp [monoOf]
  | cons a s ih =>
    rw [PcB1Tri_monoOf_cons, map_add, Finsupp.degree_single, ih, Multiset.card_cons, add_comm]

private lemma PcB1Tri_degree_one (x : ℕ →₀ ℕ) (h : Finsupp.degree x = 1) :
    ∃ i, x = Finsupp.single i 1 := by
  have hx : x ≠ 0 := by
    rintro rfl; simp at h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx (Finsupp.ext hc)
  have hle : x i ≤ 1 := h ▸ Finsupp.le_degree i x
  have hxi : x i = 1 := by omega
  have hsl : Finsupp.single i 1 ≤ x := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [hxi]
    · simp [Ne.symm hj]
  refine ⟨i, ?_⟩
  have hsplit : x = Finsupp.single i 1 + (x - Finsupp.single i 1) :=
    (add_tsub_cancel_of_le hsl).symm
  have hd : Finsupp.degree (x - Finsupp.single i 1) = 0 := by
    have := congrArg Finsupp.degree hsplit
    rw [map_add, Finsupp.degree_single, h] at this
    omega
  rw [Finsupp.degree_eq_zero_iff] at hd
  rw [hsplit, hd, add_zero]

private lemma PcB1Tri_eN_supp (a : ℕ) (ha : 1 ≤ a) (x : ℕ →₀ ℕ) (h : (eN a).coeff x ≠ 0) :
    x = Finsupp.single (a - 1) 1 ∨ 1 < Finsupp.degree x := by
  have hw : mwt x = a := (mem_VE_iff a (eN a)).mp (eN_mem_VE a) x (mem_support_iff.mpr h)
  have hx : x ≠ 0 := by
    rintro rfl; simp [mwt] at hw; omega
  have hd : Finsupp.degree x ≠ 0 := by
    rw [Ne, Finsupp.degree_eq_zero_iff]; exact hx
  by_cases h1 : Finsupp.degree x = 1
  · left
    obtain ⟨i, rfl⟩ := PcB1Tri_degree_one x h1
    simp [mwt, Finsupp.weight_single, wt] at hw
    rw [← hw]; simp
  · right; omega

private lemma PcB1Tri_eN_diag (a : ℕ) (ha : 1 ≤ a) :
    (eN a).coeff (Finsupp.single (a - 1) 1) = (-1 : ℚ) ^ (a - 1) / (a : ℚ) := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  rw [eN_succ, coeff_smul, coeff_sum]
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_eq_single (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))]
  · simp only [coeff_smul, Nat.sub_self, eN_zero, mul_one, t, Nat.add_sub_cancel, coeff_X,
      smul_eq_mul]
    push_cast
    field_simp
  · intro k _ hk
    have hkn : (k : ℕ) ≠ n := fun h => hk (Fin.ext h)
    rw [coeff_smul, t, Nat.add_sub_cancel, coeff_X_mul']
    simp [hkn]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma PcB1Tri_main (s : Multiset ℕ) (hs : PosParts s) :
    (∀ m, (eM s).coeff m ≠ 0 → m = monoOf s ∨ Multiset.card s < Finsupp.degree m) ∧
      (eM s).coeff (monoOf s) = (s.map fun p : ℕ => (-1 : ℚ) ^ (p - 1) / (p : ℚ)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨fun m hm => ?_, ?_⟩
    · left
      simp only [eM, Multiset.map_zero, Multiset.prod_zero] at hm
      rw [coeff_one] at hm
      simp only [monoOf, Multiset.map_zero, Multiset.toFinsupp_zero]
      by_contra hc
      exact hm (by simp [Ne.symm hc])
    · simp [eM, monoOf]
  | cons a s ih =>
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
    have hs' : PosParts s := fun p hp => hs p (Multiset.mem_cons_of_mem hp)
    obtain ⟨ih1, ih2⟩ := ih hs'
    have heM : eM (a ::ₘ s) = eN a * eM s := by
      rw [eM, Multiset.map_cons, Multiset.prod_cons]; rfl
    have hdm := PcB1Tri_degree_monoOf s
    -- key: a nonzero pair is either the diagonal one, or has too large degree
    have key : ∀ x : (ℕ →₀ ℕ) × (ℕ →₀ ℕ), (eN a).coeff x.1 ≠ 0 → (eM s).coeff x.2 ≠ 0 →
        x = (Finsupp.single (a - 1) 1, monoOf s) ∨
          Multiset.card s + 1 < Finsupp.degree (x.1 + x.2) := by
      intro x h1 h2
      rw [map_add]
      rcases PcB1Tri_eN_supp a ha x.1 h1 with e1 | e1 <;> rcases ih1 x.2 h2 with e2 | e2
      · left; exact Prod.ext e1 e2
      · right; rw [e1, Finsupp.degree_single]; omega
      · right; rw [e2, hdm]; omega
      · right; omega
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [heM, coeff_mul] at hm
      obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rcases key x (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne) with e | e
      · left; rw [← hx, e, PcB1Tri_monoOf_cons]
      · right; rw [← hx, Multiset.card_cons]; exact e
    · rw [heM, coeff_mul, Finset.sum_eq_single (Finsupp.single (a - 1) 1, monoOf s)]
      · rw [ih2, PcB1Tri_eN_diag a ha, Multiset.map_cons, Multiset.prod_cons]
      · intro x hx hxne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        by_contra hne
        rcases key x (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne) with e | e
        · exact hxne e
        · rw [hx, PcB1Tri_monoOf_cons, map_add, Finsupp.degree_single, hdm] at e; omega
      · intro h
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (PcB1Tri_monoOf_cons a s).symm) h

theorem coeff_eP_diag {E : ℕ} (ν : Nat.Partition E) :
    (eP ν).coeff (monoOf ν.parts) = (ν.parts.map fun p : ℕ => (-1 : ℚ) ^ (p - 1) / (p : ℚ)).prod := by
  exact (PcB1Tri_main ν.parts fun p hp => ν.parts_pos hp).2

/-- Every other monomial of `e_ν` has more factors (`Finsupp.degree m` = number of factors). -/
theorem coeff_eP_support {E : ℕ} (ν : Nat.Partition E) (m : ℕ →₀ ℕ)
    (hm : (eP ν).coeff m ≠ 0) : m = monoOf ν.parts ∨ ν.parts.card < Finsupp.degree m := by
  exact (PcB1Tri_main ν.parts fun p hp => ν.parts_pos hp).1 m hm

end RingCSP.Rcsp.Pc
