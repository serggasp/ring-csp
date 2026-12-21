module

public import RingCSP.Cont.PMDefs

@[expose] public section

namespace RingCSP.Cont.Pack

theorem mem_monos (n p : ℕ) (μ : List ℕ) : μ ∈ monos n p ↔ μ.length = n ∧ μ.sum = p := by
  induction n generalizing p μ with
  | zero =>
    unfold monos
    split_ifs with h
    · subst h; simp [List.length_eq_zero_iff]
      intro h; simp [h]
    · simp only [List.not_mem_nil, false_iff, not_and, List.length_eq_zero_iff]
      rintro rfl; simpa [eq_comm] using h
  | succ n ih =>
    unfold monos
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, ih]
    constructor
    · rintro ⟨a, ha, l, ⟨hl1, hl2⟩, rfl⟩
      simp; omega
    · intro ⟨h1, h2⟩
      match μ, h1 with
      | a :: l, h1 =>
        simp at h1 h2
        exact ⟨a, by omega, l, ⟨h1, by omega⟩, rfl⟩

theorem monos_nodup (n p : ℕ) : (monos n p).Nodup := by
  induction n generalizing p with
  | zero => unfold monos; split_ifs <;> simp
  | succ n ih =>
    unfold monos
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (ih _).map (fun x y h => by simpa using h), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro a b _ _ hab
    simp only [List.disjoint_left, List.mem_map]
    rintro _ ⟨x, _, rfl⟩ ⟨y, _, hy⟩
    simp at hy; exact hab hy.1.symm

private theorem monos_len_succ (n p : ℕ) :
    (monos (n + 1) (p + 1)).length = (monos n (p + 1)).length + (monos (n + 1) p).length := by
  conv_lhs => unfold monos
  conv_rhs => arg 2; arg 1; unfold monos
  rw [List.range_succ_eq_map, List.flatMap_cons, List.length_append, List.flatMap_map]
  simp only [List.length_map, Nat.sub_zero, List.length_flatMap]
  congr 1
  congr 1
  apply List.map_congr_left
  intro a ha
  congr 2
  omega

private theorem monos_zero (n : ℕ) : monos n 0 = [List.replicate n 0] := by
  induction n with
  | zero => simp [monos]
  | succ n ih => rw [monos]; simp [ih, List.replicate_succ]

theorem monos_length (q p : ℕ) : (monos (q + 1) p).length = (p + q).choose q := by
  induction q generalizing p with
  | zero =>
    induction p with
    | zero => simp [monos_zero]
    | succ p ihp => rw [monos_len_succ, ihp]; simp [monos]
  | succ q ih =>
    induction p with
    | zero => simp [monos_zero]
    | succ p ihp =>
      rw [monos_len_succ, ih, ihp]
      rw [show p + 1 + (q + 1) = (p + q + 1) + 1 by omega, Nat.choose_succ_succ]
      rw [show p + (q + 1) = p + q + 1 by omega, show p + 1 + q = p + q + 1 by omega]

private theorem list_sum_range {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private theorem expF_apply (n : ℕ) (μ : List ℕ) (i : Fin n) : expF n μ i = μ.getD i 0 := rfl

private theorem expF_sub (n : ℕ) (μ : List ℕ) (j : ℕ) (hj : j < n) (h : μ.getD j 0 ≠ 0) :
    expF n μ - Finsupp.single ⟨j, hj⟩ 1 = expF n (μ.set j (μ.getD j 0 - 1)) := by
  have hjl : j < μ.length := by
    by_contra hc; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : μ.length ≤ j)] at h
  ext i
  simp only [Finsupp.tsub_apply, expF_apply, Finsupp.single_apply]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hi : (i : ℕ) = j
  · have : (⟨j, hj⟩ : Fin n) = i := Fin.ext hi.symm
    simp [this, hi, hjl]
  · have : (⟨j, hj⟩ : Fin n) ≠ i := fun h => hi (by rw [← h])
    simp [this, Ne.symm hi]

/-- The linear form `Σ_j a^j z_j`. -/
private noncomputable abbrev linF (P q a : ℕ) : MvPolynomial (Fin (q + 1)) (ZMod P) :=
  ∑ j : Fin (q + 1), MvPolynomial.C ((a : ZMod P) ^ (j : ℕ)) * MvPolynomial.X j

private theorem mulLin_eq (P q s a : ℕ) [NeZero P] (f : MvPolynomial (Fin (q + 1)) (ZMod P))
    (v : List ℕ) (hv : v = (monos (q + 1) s).map fun μ => (f.coeff (expF (q + 1) μ)).val) :
    mulLin P (q + 1) s v (linCoeffs P q a) =
      (monos (q + 1) (s + 1)).map fun μ => ((linF P q a * f).coeff (expF (q + 1) μ)).val := by
  unfold mulLin
  apply List.map_congr_left
  intro μ hμ
  rw [← ZMod.val_natCast]
  congr 1
  rw [Finset.sum_mul, MvPolynomial.coeff_sum, Nat.cast_list_sum, List.map_map, list_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul']
  simp only [Function.comp_apply, Finsupp.mem_support_iff, expF_apply]
  by_cases h1 : μ.getD j 0 = 0
  · rw [List.getD_eq_getElem?_getD] at h1; simp [h1]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h1), Nat.cast_mul]
  congr 1
  · simp [linCoeffs, List.getD_eq_getElem?_getD, j.isLt]
  · rw [expF_sub _ _ _ j.isLt h1]
    have hmem : μ.set j (μ.getD j 0 - 1) ∈ monos (q + 1) s := by
      rw [mem_monos] at hμ ⊢
      have hj : (j : ℕ) < μ.length := by rw [hμ.1]; exact j.isLt
      refine ⟨by rw [List.length_set, hμ.1], ?_⟩
      have h2 := List.sum_set μ j (μ.getD j 0 - 1)
      have h3 : μ.sum = (μ.take j).sum + μ.getD j 0 + (μ.drop (j+1)).sum := by
        rw [List.getD_eq_getElem _ _ hj]
        conv_lhs => rw [← List.take_append_drop j μ]
        rw [List.sum_append, List.drop_eq_getElem_cons hj, List.sum_cons]; ring
      rw [h2]; simp only [hj, ↓reduceIte]; omega
    rw [hv, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf hmem]
    simp

private theorem fold_len (P q : ℕ) (U : List ℕ) (s : ℕ) (v : List ℕ)
    (hv : v.length = (monos (q + 1) s).length) :
    (U.foldl (fun (st : ℕ × List ℕ) a => (st.1 + 1, mulLin P (q + 1) st.1 st.2 (linCoeffs P q a)))
      (s, v)).1 = s + U.length ∧
    (U.foldl (fun (st : ℕ × List ℕ) a => (st.1 + 1, mulLin P (q + 1) st.1 st.2 (linCoeffs P q a)))
      (s, v)).2.length = (monos (q + 1) (s + U.length)).length := by
  induction U generalizing s v with
  | nil => simpa using hv
  | cons a U ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (s + 1) (mulLin P (q + 1) s v (linCoeffs P q a)) (by simp [mulLin])
    rw [show s + (U.length + 1) = s + 1 + U.length by omega]
    exact this

theorem phiVec_length (P q : ℕ) (U : List ℕ) : (phiVec P q U).length = (U.length + q).choose q := by
  unfold phiVec
  rw [(fold_len P q U 0 [1 % P] (by simp [monos_zero])).2, Nat.zero_add, monos_length]

private theorem fold_eq (P q : ℕ) [NeZero P] (U : List ℕ) (s : ℕ) (v : List ℕ)
    (f : MvPolynomial (Fin (q + 1)) (ZMod P))
    (hv : v = (monos (q + 1) s).map fun μ => (f.coeff (expF (q + 1) μ)).val) :
    (U.foldl (fun (st : ℕ × List ℕ) a => (st.1 + 1, mulLin P (q + 1) st.1 st.2 (linCoeffs P q a)))
      (s, v)).2 = (monos (q + 1) (s + U.length)).map fun μ =>
        ((f * (U.map (linF P q)).prod).coeff (expF (q + 1) μ)).val := by
  induction U generalizing s v f with
  | nil => simpa using hv
  | cons a U ih =>
    simp only [List.foldl_cons, List.length_cons, List.map_cons, List.prod_cons]
    rw [ih (s + 1) _ (linF P q a * f) (mulLin_eq P q s a f v hv),
      show s + (U.length + 1) = s + 1 + U.length by omega]
    congr 2; ext μ; rw [mul_left_comm, mul_assoc]

theorem phiVec_eq (P q : ℕ) [NeZero P] (U : List ℕ) (hU : U.Nodup) :
    phiVec P q U = (monos (q + 1) U.length).map fun μ =>
      ((phi P q U.toFinset).coeff (expF (q + 1) μ)).val := by
  unfold phiVec
  rw [fold_eq P q U 0 [1 % P] 1 ?_, one_mul, Nat.zero_add]
  · unfold phi
    rw [List.prod_toFinset _ hU]
  · rw [monos_zero]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [MvPolynomial.coeff_one, ite_eq_left_of_eq_true _ _ (eq_true ?_), ZMod.val_one_eq_one_mod]
    ext i; simp [expF_apply]

theorem homog_coeffs_eq_zero (P q p : ℕ) (f : MvPolynomial (Fin (q + 1)) (ZMod P))
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin (q + 1)) (ZMod P) p)
    (h0 : ∀ μ ∈ monos (q + 1) p, f.coeff (expF (q + 1) μ) = 0) : f = 0 := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hf
  rw [MvPolynomial.eq_zero_iff]
  intro m
  by_contra hm
  have hd := hf hm
  have hmem : List.ofFn (fun i => m i) ∈ monos (q + 1) p := by
    rw [mem_monos]
    refine ⟨List.length_ofFn, ?_⟩
    rw [List.sum_ofFn, ← hd]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  have he : expF (q + 1) (List.ofFn (fun i => m i)) = m := by
    ext i; simp only [expF_apply, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [Nat.lt_succ_iff.mp i.isLt]
  exact hm (he ▸ h0 _ hmem)

end RingCSP.Cont.Pack
