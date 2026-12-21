module

public import RingCSP.Costs.CostDefs
public import RingCSP.Group2.GenfunL1

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

private lemma ZBound_degreeOf_listSum {s : ℕ} (L : List (MvPolynomial (Fin s) ℤ)) (i : Fin s)
    (d : ℕ) (h : ∀ P ∈ L, P.degreeOf i ≤ d) : L.sum.degreeOf i ≤ d := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.sum_cons]
    exact (MvPolynomial.degreeOf_add_le _ _ _).trans
      (max_le (h a (by simp)) (ih fun P hP => h P (by simp [hP])))

private lemma ZBound_val_props (s : ℕ) (I : PInst) (hI : I.WellFormed s) (c : PConstr)
    (hc : c ∈ I.C) (φ : ℕ → Bool) :
    (∀ tm ∈ c.val φ, ∀ e ∈ tm.1, e ≤ I.W) ∧ ∀ e, |((c.val φ).poly s).coeff e| ≤ 2 ^ I.W := by
  obtain ⟨-, -, -, ht⟩ := hI.2 c hc
  unfold PConstr.val
  rw [List.getD_eq_getElem?_getD]
  cases hget : c.table[Nat.ofDigits 2 (c.scope.map fun x => if φ x then 1 else 0)]? with
  | none =>
    refine ⟨by simp, fun e => ?_⟩
    simp [PVal.poly]
  | some p =>
    have hp := ht p (List.mem_of_getElem? hget)
    exact ⟨fun tm htm e he => (hp.1 tm htm).2 e he, hp.2⟩

private lemma ZBound_poly_degreeOf (s W : ℕ) (p : PVal) (hp : ∀ tm ∈ p, ∀ e ∈ tm.1, e ≤ W)
    (i : Fin s) : (p.poly s).degreeOf i ≤ W := by
  unfold PVal.poly
  apply ZBound_degreeOf_listSum
  intro P hP
  rw [List.mem_map] at hP
  obtain ⟨tm, htm, rfl⟩ := hP
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  have hm' := MvPolynomial.support_monomial_subset hm
  rw [Finset.mem_singleton] at hm'
  subst hm'
  change tm.1.getD (i : ℕ) 0 ≤ W
  rw [List.getD_eq_getElem?_getD]
  cases hg : tm.1[(i : ℕ)]? with
  | none => simp
  | some x => exact hp tm htm x (List.mem_of_getElem? hg)

private lemma ZBound_prod_degreeOf (s : ℕ) (I : PInst) (hI : I.WellFormed s) (φ : ℕ → Bool)
    (i : Fin s) (L : List PConstr) (hL : ∀ c ∈ L, c ∈ I.C) :
    ((L.map fun c : PConstr => (c.val φ).poly s).prod).degreeOf i ≤ L.length * I.W := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have h1 := ZBound_poly_degreeOf s I.W _ (ZBound_val_props s I hI a (hL a (by simp)) φ).1 i
    have h2 := ih fun c hc => hL c (by simp [hc])
    nlinarith

private lemma ZBound_prod_l1 (s : ℕ) (I : PInst) (hI : I.WellFormed s) (φ : ℕ → Bool)
    (L : List PConstr) (hL : ∀ c ∈ L, c ∈ I.C) :
    Group2.l1 ((L.map fun c : PConstr => (c.val φ).poly s).prod) ≤ (((I.W : ℤ) + 1) ^ s * 2 ^ I.W) ^ L.length := by
  induction L with
  | nil => simp [Group2.l1_one]
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have hv := ZBound_val_props s I hI a (hL a (by simp)) φ
    have h1 := Group2.l1_le_of_bounded ((a.val φ).poly s)
      (ZBound_poly_degreeOf s I.W _ hv.1) hv.2
    have h2 := ih fun c hc => hL c (by simp [hc])
    refine (Group2.l1_mul_le _ _).trans ?_
    exact mul_le_mul h1 h2 (Group2.l1_nonneg _) (by positivity)

theorem Z_degreeOf_le (s : ℕ) (I : PInst) (hI : I.WellFormed s) (i : Fin s) :
    (I.Z s).degreeOf i ≤ I.deg := by
  classical
  unfold PInst.Z PInst.deg
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  obtain ⟨φ, -, hφ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  split_ifs at hφ with hs
  · have h := ZBound_prod_degreeOf s I hI (asgnN I.n φ) i I.C (fun c hc => hc)
    rw [MvPolynomial.degreeOf_le_iff] at h
    exact h m hφ
  · simp at hφ

theorem Z_coeff_le (s : ℕ) (I : PInst) (hI : I.WellFormed s) (e : Fin s →₀ ℕ) :
    |(I.Z s).coeff e| ≤ 2 ^ I.n * ((I.W + 1) ^ s * 2 ^ I.W) ^ I.C.length := by
  classical
  refine (Group2.abs_coeff_le_l1 _ e).trans ?_
  unfold PInst.Z
  refine (Group2.l1_sum_le _ _).trans ?_
  have hcard : ((Finset.univ : Finset (Fin I.n → Bool)).card : ℤ) = 2 ^ I.n := by
    simp
  rw [← hcard, ← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro φ _
  split_ifs
  · exact ZBound_prod_l1 s I hI (asgnN I.n φ) I.C (fun c hc => hc)
  · rw [Group2.l1_zero]; positivity

end RingCSP.Costs
