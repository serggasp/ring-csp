module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcN2Newton
public import RingCSP.Rcsp.PcN3Lam

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma pcN3b_sign_mem (p : Submodule ℤ V) (k : ℕ) {x : V} (hx : x ∈ p) :
    ((-1 : ℚ) ^ k) • x ∈ p := by
  rcases neg_one_pow_eq_or ℚ k with h | h
  · rw [h, one_smul]; exact hx
  · rw [h, neg_one_smul]; exact Submodule.neg_mem _ hx

private lemma pcN3b_nat_mem (p : Submodule ℤ V) {x : V} (hx : x ∈ p) (c : ℕ) :
    (c : ℚ) • x ∈ p := by
  have h : ((c : ℤ) : ℚ) • x = (c : ℤ) • x := Int.cast_smul_eq_zsmul ℚ (c : ℤ) x
  have h2 : (c : ℚ) = ((c : ℤ) : ℚ) := (Int.cast_natCast c).symm
  rw [h2, h]
  exact Submodule.smul_mem _ _ hx

/-- `h_{m+1} = -∑_{k ≤ m} (-1)^{k+1} e_{k+1} h_{m-k}` (from `newton_eh`). -/
private lemma pcN3b_hN_eq_sum (m : ℕ) :
    hN (m + 1) = -∑ k ∈ Finset.range (m + 1),
      ((-1 : ℚ) ^ (k + 1)) • (eN (k + 1) * hN (m - k)) := by
  have h := newton_eh (m + 1) (by omega)
  rw [Finset.sum_range_succ'] at h
  simp only [pow_zero, one_smul, eN_zero, one_mul, Nat.sub_zero, Nat.add_sub_add_right] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h

theorem hN_mem_Lam (n : ℕ) : hN n ∈ Lam := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero => rw [hN_zero]; exact one_mem_Lam
  | succ m =>
    rw [pcN3b_hN_eq_sum m]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    exact pcN3b_sign_mem _ _ (Lam_mul (eN_mem_Lam _) (ih (m - k) (by omega)))

theorem hM_mem_Lam (s : Multiset ℕ) : hM s ∈ Lam := by
  induction s using Multiset.induction_on with
  | empty => have h : hM 0 = 1 := by simp [hM]
             rw [h]; exact one_mem_Lam
  | cons a s ih =>
    have h : hM (a ::ₘ s) = hN a * hM s := by simp [hM]
    rw [h]
    exact Lam_mul (hN_mem_Lam a) ih

theorem t_mem_Lam (k : ℕ) (hk : 1 ≤ k) : t k ∈ Lam := by
  revert hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have key : ∑ k ∈ Finset.range (m + 1), t (k + 1) * hN (m - k) = ((m : ℚ) + 1) • hN (m + 1) := by
    have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
    rw [hN_succ, smul_smul, mul_inv_cancel₀ hne, one_smul,
      Fin.sum_univ_eq_sum_range (fun k => t (k + 1) * hN (m - k))]
  rw [Finset.sum_range_succ, Nat.sub_self, hN_zero, mul_one] at key
  have ht : t (m + 1) = ((m : ℚ) + 1) • hN (m + 1) -
      ∑ i ∈ Finset.range m, t (i + 1) * hN (m - i) := by
    rw [← key]; abel
  have hc : ((m : ℚ) + 1) • hN (m + 1) ∈ Lam := by
    have := pcN3b_nat_mem Lam (hN_mem_Lam (m + 1)) (m + 1)
    push_cast at this
    exact this
  rw [ht]
  refine Submodule.sub_mem _ hc (Submodule.sum_mem _ fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  exact Lam_mul (ih (i + 1) (by omega) (by omega)) (hN_mem_Lam _)

private lemma pcN3b_M_mul {f g : V} (hf : f ∈ Submodule.span ℤ (Set.range hM))
    (hg : g ∈ Submodule.span ℤ (Set.range hM)) : f * g ∈ Submodule.span ℤ (Set.range hM) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s', rfl⟩ := hy
      have h : hM s * hM s' = hM (s + s') := by
        simp [hM, Multiset.map_add, Multiset.prod_add]
      rw [h]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul n y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ n hy
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul n x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ n hx

private lemma pcN3b_hN_mem_span (n : ℕ) : hN n ∈ Submodule.span ℤ (Set.range hM) := by
  apply Submodule.subset_span
  exact ⟨{n}, by simp [hM]⟩

private lemma pcN3b_one_mem_span : (1 : V) ∈ Submodule.span ℤ (Set.range hM) := by
  have h : (1 : V) = hM 0 := by simp [hM]
  rw [h]
  exact Submodule.subset_span ⟨0, rfl⟩

private lemma pcN3b_eN_mem_span (n : ℕ) : eN n ∈ Submodule.span ℤ (Set.range hM) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero => rw [eN_zero]; exact pcN3b_one_mem_span
  | succ m =>
    have h := newton_eh (m + 1) (by omega)
    rw [Finset.sum_range_succ] at h
    simp only [Nat.sub_self, hN_zero, mul_one] at h
    have hS : ∑ k ∈ Finset.range (m + 1), ((-1 : ℚ) ^ k) • (eN k * hN (m + 1 - k)) ∈
        Submodule.span ℤ (Set.range hM) :=
      Submodule.sum_mem _ fun k hk => pcN3b_sign_mem _ _
        (pcN3b_M_mul (ih k (by have := Finset.mem_range.mp hk; omega)) (pcN3b_hN_mem_span _))
    have h3 := (neg_eq_iff_add_eq_zero.mpr h).symm
    have h4 : eN (m + 1) = (-1 : ℚ) ^ (m + 1) •
        -(∑ k ∈ Finset.range (m + 1), ((-1 : ℚ) ^ k) • (eN k * hN (m + 1 - k))) := by
      rw [← h3, smul_smul, ← mul_pow]
      norm_num
    rw [h4]
    exact pcN3b_sign_mem _ _ (Submodule.neg_mem _ hS)

private lemma pcN3b_eM_mem_span (s : Multiset ℕ) : eM s ∈ Submodule.span ℤ (Set.range hM) := by
  induction s using Multiset.induction_on with
  | empty =>
    have h : eM 0 = 1 := by simp [eM]
    rw [h]; exact pcN3b_one_mem_span
  | cons a s ih =>
    have h : eM (a ::ₘ s) = eN a * eM s := by simp [eM]
    rw [h]
    exact pcN3b_M_mul (pcN3b_eN_mem_span a) ih

theorem Lam_eq_span_hM : Lam = Submodule.span ℤ (Set.range hM) := by
  apply le_antisymm
  · unfold Lam
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact pcN3b_eM_mem_span s
  · rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact hM_mem_Lam s

end RingCSP.Rcsp.Pc
