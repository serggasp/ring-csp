module

public import RingCSP.Rcsp.OneBit

@[expose] public section

namespace RingCSP.Rcsp.Cross

/-- Splitting a product over `S` and its complement into one product with a case split. -/
private lemma prod_ite_split {lam : ℕ} (S : Finset (Fin lam)) (a b : Fin lam → ℤ) :
    (∏ i ∈ S, a i) * ∏ i ∈ Sᶜ, b i = ∏ i, if i ∈ S then a i else b i := by
  have h1 : (Finset.univ.filter fun i => i ∈ S) = S := by ext; simp
  have h2 : (Finset.univ.filter fun i => ¬ (i ∈ S)) = Sᶜ := by ext; simp
  rw [Finset.prod_ite, h1, h2]

/-- Pointwise form of the one-bit expansion: the `ω`-sum over CL-words for one term. -/
private lemma term_eq_sum_ite {lam : ℕ} (S : Finset (Fin lam)) (x y u v : Word lam) :
    term S x y u v = ∑ ω : Fin lam → CL,
      if (∀ i, ω i ≠ CL.e → i ∈ S) then
        ∏ i, ((ω i).val (x i) (u i) * (if i ∈ S then (ω i).partner (y i) (v i) else eta (y i) (v i)))
      else 0 := by
  have hpt : ∀ i, (∑ c : CL, if (c ≠ CL.e → i ∈ S) then
      (c.val (x i) (u i) * (if i ∈ S then c.partner (y i) (v i) else eta (y i) (v i))) else 0)
      = if i ∈ S then D1 (x i) (y i) (u i) (v i) else D0 (x i) (y i) (u i) (v i) := by
    intro i
    by_cases hi : i ∈ S
    · rw [if_pos hi, D1_col]
      exact Finset.sum_congr rfl fun c _ => by rw [if_pos (fun _ => hi), if_pos hi]
    · rw [if_neg hi]
      rw [Fintype.sum_eq_single CL.e]
      · rw [if_pos (fun h => absurd rfl h), if_neg hi]; rfl
      · intro c hc; rw [if_neg (fun h' => hi (h' hc))]
  calc term S x y u v
      = ∏ i, (if i ∈ S then D1 (x i) (y i) (u i) (v i) else D0 (x i) (y i) (u i) (v i)) := by
        unfold term; exact prod_ite_split S _ _
    _ = ∏ i, ∑ c : CL, (if (c ≠ CL.e → i ∈ S) then
          (c.val (x i) (u i) * (if i ∈ S then c.partner (y i) (v i) else eta (y i) (v i))) else 0) :=
        Finset.prod_congr rfl fun i _ => (hpt i).symm
    _ = ∑ ω : Fin lam → CL, ∏ i, (if (ω i ≠ CL.e → i ∈ S) then
          ((ω i).val (x i) (u i) * (if i ∈ S then (ω i).partner (y i) (v i) else eta (y i) (v i)))
          else 0) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : ∀ i, ω i ≠ CL.e → i ∈ S
        · rw [if_pos h]; exact Finset.prod_congr rfl fun i _ => if_pos (h i)
        · rw [if_neg h]
          push_neg at h
          obtain ⟨i, hi1, hi2⟩ := h
          exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (fun h' => absurd (h' hi1) hi2))

/-- If all non-`e` letters of `ω` lie in `S` with `2|S| < λ`, then `ω ∈ Λ_col`. -/
private lemma mem_Lcol_of {lam : ℕ} (ω : Fin lam → CL) (S : Finset (Fin lam))
    (h : (∀ i, ω i ≠ CL.e → i ∈ S) ∧ 2 * S.card < lam) : ω ∈ Lcol lam := by
  unfold Lcol
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsub : (Finset.univ.filter fun i => ω i ≠ CL.e) ⊆ S := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact h.1 i hi
  have := Finset.card_le_card hsub
  have := h.2
  omega

theorem Tcol_eq_sum {lam : ℕ} (x y u v : Word lam) :
    Tcol x y u v = ∑ ω ∈ Lcol lam, tauCol ω x u * betaCol ω y v := by
  have hL : Tcol x y u v = ∑ S : Finset (Fin lam), ∑ ω : Fin lam → CL,
      if ((∀ i, ω i ≠ CL.e → i ∈ S) ∧ 2 * S.card < lam) then
        ∏ i, ((ω i).val (x i) (u i) * (if i ∈ S then (ω i).partner (y i) (v i) else eta (y i) (v i)))
      else 0 := by
    unfold Tcol
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with h
    · rw [term_eq_sum_ite]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [h, and_true]
    · simp [h]
  have step1 : ∀ ω ∈ Lcol lam, tauCol ω x u * betaCol ω y v = ∑ S : Finset (Fin lam),
      if ((∀ i, ω i ≠ CL.e → i ∈ S) ∧ 2 * S.card < lam) then
        ∏ i, ((ω i).val (x i) (u i) * (if i ∈ S then (ω i).partner (y i) (v i) else eta (y i) (v i)))
      else 0 := by
    intro ω _
    unfold betaCol
    rw [tauCol, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with h
    · rw [prod_ite_split S (fun i => (ω i).partner (y i) (v i)) (fun i => eta (y i) (v i)),
        Finset.prod_mul_distrib]
    · rfl
  have hR : ∑ ω ∈ Lcol lam, tauCol ω x u * betaCol ω y v = ∑ S : Finset (Fin lam),
      ∑ ω : Fin lam → CL,
      if ((∀ i, ω i ≠ CL.e → i ∈ S) ∧ 2 * S.card < lam) then
        ∏ i, ((ω i).val (x i) (u i) * (if i ∈ S then (ω i).partner (y i) (v i) else eta (y i) (v i)))
      else 0 := by
    rw [Finset.sum_congr rfl step1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    exact Finset.sum_subset (Finset.subset_univ _)
      fun ω _ hω => if_neg (fun hc => hω (mem_Lcol_of ω S hc))
  rw [hL, hR]

end RingCSP.Rcsp.Cross
