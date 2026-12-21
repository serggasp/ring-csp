module

public import RingCSP.Circ.MDefs
public import RingCSP.Circ.MapHom

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecHamSparse RingCSP.Unif RingCSP.Value RingCSP.Cont RingCSP.Rcsp Groundwork

/-! ### Private helpers (prefix `Z3_`) -/

theorem Z3_getD_of_len (l : List ℤ) (e : ℕ) (h : l.length ≤ e) : l.getD e 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem Z3_coeff_gen (k e : ℕ) : ∀ l : List ℤ,
    ((l.mapIdx fun i a => Polynomial.C a * Polynomial.X ^ (i + k)).sum).coeff e =
      if k ≤ e then l.getD (e - k) 0 else 0 := by
  intro l
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    simp only [List.mapIdx_cons, List.sum_cons, Polynomial.coeff_add, zero_add]
    have h3 : (l.mapIdx fun i b => Polynomial.C b * Polynomial.X ^ (i + 1 + k)) =
        (l.mapIdx fun i b => Polynomial.C b * Polynomial.X ^ (i + (k + 1))) := by
      congr 1
      funext i b
      rw [show i + 1 + k = i + (k + 1) by omega]
    rw [h3, ih (k + 1), Polynomial.coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge e k with h | h
    · have h1 : ¬ k ≤ e := by omega
      have h2 : e ≠ k := by omega
      have h3 : ¬ k + 1 ≤ e := by omega
      simp [h1, h2, h3]
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · subst h'
        simp
      · have h2 : e ≠ k := by omega
        have h3 : k + 1 ≤ e := h'
        have h4 : e - k = (e - (k + 1)) + 1 := by omega
        simp [h2, h3, h4, List.getD_cons_succ, h]

theorem Z3_coeff_polyOf (l : List ℤ) (e : ℕ) : (polyOf l).coeff e = l.getD e 0 := by
  have h := Z3_coeff_gen 0 e l
  simp only [Nat.zero_le, if_true, Nat.sub_zero, add_zero] at h
  unfold polyOf
  exact h

theorem Z3_padTo_getD (d e : ℕ) (l : List ℤ) :
    (padTo d l).getD e 0 = if e < d then l.getD e 0 else 0 := by
  unfold padTo
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_append,
    List.getElem?_replicate]
  split_ifs <;> simp_all

theorem Z3_polyOf_padTo (d : ℕ) (l : List ℤ) (hl : l.length ≤ d) :
    polyOf (padTo d l) = polyOf l := by
  ext e
  rw [Z3_coeff_polyOf, Z3_coeff_polyOf, Z3_padTo_getD]
  split_ifs with h
  · rfl
  · symm
    exact Z3_getD_of_len l e (by omega)

theorem Z3_padTo_length (d : ℕ) (l : List ℤ) : (padTo d l).length = d := by
  unfold padTo
  simp only [List.length_take, List.length_append, List.length_replicate]
  omega

theorem Z3_getD_map_range (n : ℕ) (f : ℕ → ℤ) (e : ℕ) :
    ((List.range n).map f).getD e 0 = if e < n then f e else 0 := by
  by_cases h : e < n
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, h]

theorem Z3_getD_append_single (l : List ℤ) (a : ℤ) (e : ℕ) :
    (l ++ [a]).getD e 0 = if e < l.length then l.getD e 0 else if e = l.length then a else 0 := by
  by_cases h1 : e < l.length
  · rw [if_pos h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left h1]
  · rw [if_neg h1]
    by_cases h2 : e = l.length
    · subst h2
      rw [if_pos rfl, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
      simp
    · rw [if_neg h2, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, e - l.length = k + 1 := ⟨e - l.length - 1, by omega⟩
      rw [hk]
      simp

theorem Z3_redStep_length (d : ℕ) (red l : List ℤ) :
    (redStep d red l).length = l.length - 1 := by
  simp [redStep, List.length_dropLast]

theorem Z3_redPoly_length (d : ℕ) (red : List ℤ) : ∀ (f : ℕ) (l : List ℤ),
    (redPoly d red f l).length = d := by
  intro f
  induction f with
  | zero => intro l; simp only [redPoly, Z3_padTo_length]
  | succ f ih =>
    intro l
    simp only [redPoly]
    split_ifs
    · exact Z3_padTo_length d l
    · exact ih _

theorem Z3_redOf_length (φ : Polynomial ℤ) : (redOf φ).length = φ.natDegree := by
  simp [redOf]

theorem Z3_redOf_sub (φ : Polynomial ℤ) (hφ : φ.Monic) :
    polyOf (redOf φ) - Polynomial.X ^ φ.natDegree = -φ := by
  ext e
  rw [Polynomial.coeff_sub, Z3_coeff_polyOf, Polynomial.coeff_neg, Polynomial.coeff_X_pow]
  unfold redOf
  rw [Z3_getD_map_range]
  by_cases h : e < φ.natDegree
  · have h' : e ≠ φ.natDegree := by omega
    simp [h, h']
  · by_cases h' : e = φ.natDegree
    · subst h'
      simp [hφ.coeff_natDegree]
    · have h'' : φ.natDegree < e := by omega
      simp [h, h', Polynomial.coeff_eq_zero_of_natDegree_lt h'']

theorem Z3_phiHom_self (φ : Polynomial ℤ) : phiHom φ φ = 0 := by
  simp [phiHom, AdjoinRoot.mk_self]

theorem Z3_step_diff (d : ℕ) (red : List ℤ) (hred : red.length = d) (l' : List ℤ) (a : ℤ)
    (hl : d ≤ l'.length) :
    polyOf (redStep d red (l' ++ [a])) =
      polyOf (l' ++ [a]) +
        Polynomial.C a * Polynomial.X ^ (l'.length - d) * (polyOf red - Polynomial.X ^ d) := by
  have hs : redStep d red (l' ++ [a]) = (List.range l'.length).map fun e =>
      l'.getD e 0 + (if l'.length - d ≤ e then a * red.getD (e - (l'.length - d)) 0 else 0) := by
    simp [redStep]
  have hz : ∀ j, d ≤ j → (red[j]?).getD 0 = 0 := fun j hj => by
    simp [List.getElem?_eq_none (show red.length ≤ j by omega)]
  ext e
  rw [hs, Z3_coeff_polyOf, Polynomial.coeff_add, Z3_coeff_polyOf, Z3_getD_map_range,
    mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Z3_coeff_polyOf, Z3_getD_append_single]
  rcases Nat.lt_or_ge e l'.length with h1 | h1
  · rcases Nat.lt_or_ge e (l'.length - d) with h2 | h2
    · have h3 : ¬ (l'.length - d ≤ e) := by omega
      simp [h1, h3]
    · have h3 : e - (l'.length - d) ≠ d := by omega
      simp [h1, h2, h3]
  · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
    · subst h2
      have h3 : l'.length - d ≤ l'.length := by omega
      have h4 : l'.length - (l'.length - d) = d := by omega
      simp [h3, h4, hz d le_rfl]
    · have h3 : ¬ e < l'.length := by omega
      have h4 : ¬ e = l'.length := by omega
      by_cases h5 : l'.length - d ≤ e
      · have h6 : d ≤ e - (l'.length - d) := by omega
        have h7 : e - (l'.length - d) ≠ d := by omega
        simp [h3, h4, h5, hz _ h6, h7]
      · simp [h3, h4, h5]

theorem Z3_phi_step (φ : Polynomial ℤ) (hφ : φ.Monic) (l : List ℤ)
    (hl : φ.natDegree < l.length) :
    phiHom φ (polyOf (redStep φ.natDegree (redOf φ) l)) = phiHom φ (polyOf l) := by
  obtain ⟨l', a, rfl⟩ : ∃ l' a, l = l' ++ [a] := by
    rcases List.eq_nil_or_concat l with h | ⟨l', a, h⟩
    · subst h; simp at hl
    · exact ⟨l', a, by simpa [List.concat_eq_append] using h⟩
  have hl' : φ.natDegree ≤ l'.length := by
    simp only [List.length_append, List.length_singleton] at hl
    omega
  rw [Z3_step_diff _ _ (Z3_redOf_length φ) l' a hl', Z3_redOf_sub φ hφ, map_add, mul_neg,
    map_neg, map_mul, Z3_phiHom_self, mul_zero, neg_zero, add_zero]

theorem Z3_redPoly_phi (φ : Polynomial ℤ) (hφ : φ.Monic) : ∀ (f : ℕ) (l : List ℤ),
    l.length ≤ f + φ.natDegree →
      phiHom φ (polyOf (redPoly φ.natDegree (redOf φ) f l)) = phiHom φ (polyOf l) := by
  intro f
  induction f with
  | zero =>
    intro l hl
    simp only [redPoly]
    rw [Z3_polyOf_padTo _ _ (by omega)]
  | succ f ih =>
    intro l hl
    simp only [redPoly]
    split_ifs with h
    · rw [Z3_polyOf_padTo _ _ h]
    · rw [ih (redStep φ.natDegree (redOf φ) l) (by rw [Z3_redStep_length]; omega),
        Z3_phi_step φ hφ l (by omega)]

/-! ### The statements of the unit -/

theorem polyOf_convZ (a b : List ℤ) : polyOf (convZ a b) = polyOf a * polyOf b := by
  have hc : ∀ e : ℕ, (convZ a b).getD e 0 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, a.getD p.1 0 * b.getD p.2 0 := by
    intro e
    have key : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, a.getD p.1 0 * b.getD p.2 0 =
        ∑ k ∈ Finset.range (e + 1), a.getD k 0 * b.getD (e - k) 0 :=
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.getD i 0 * b.getD j 0) e
    by_cases h : e < a.length + b.length
    · rw [key, List.getD_eq_getElem _ _ (by simp only [convZ, List.length_map, List.length_range]; omega)]
      simp only [convZ, List.getElem_map, List.getElem_range]
      simp [Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
    · rw [Z3_getD_of_len (convZ a b) e (by simp only [convZ, List.length_map, List.length_range]; omega)]
      symm
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : p.1 < a.length
      · by_cases h2 : p.2 < b.length
        · exfalso
          omega
        · rw [Z3_getD_of_len b p.2 (by omega)]
          simp
      · rw [Z3_getD_of_len a p.1 (by omega)]
        simp
  ext e
  rw [Z3_coeff_polyOf, Polynomial.coeff_mul]
  simp only [Z3_coeff_polyOf]
  exact hc e

theorem redPolyF_length (d : ℕ) (red l : List ℤ) : (redPolyF d red l).length = d := by
  unfold redPolyF
  exact Z3_redPoly_length d red _ l

theorem mulRed_length (d : ℕ) (red a b : List ℤ) : (mulRed d red a b).length = d := by
  unfold mulRed
  exact redPolyF_length d red _

theorem phiHom_redPolyF (φ : Polynomial ℤ) (hφ : φ.Monic) (hd : 1 ≤ φ.natDegree) (l : List ℤ) :
    phiHom φ (polyOf (redPolyF φ.natDegree (redOf φ) l)) = phiHom φ (polyOf l) := by
  unfold redPolyF
  exact Z3_redPoly_phi φ hφ _ l (by omega)

theorem phiHom_mulRed (φ : Polynomial ℤ) (hφ : φ.Monic) (hd : 1 ≤ φ.natDegree) (a b : List ℤ) :
    phiHom φ (polyOf (mulRed φ.natDegree (redOf φ) a b)) =
      phiHom φ (polyOf a) * phiHom φ (polyOf b) := by
  unfold mulRed
  rw [phiHom_redPolyF φ hφ hd, polyOf_convZ, map_mul]

end RingCSP.Circ
