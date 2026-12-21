module

public import RingCSP.Costs.CostDefs

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

open MvPolynomial in
private lemma LinSem_expV_zero (s : ℕ) : expV s (List.replicate s 0) = 0 := by
  ext j
  simp [expV, List.getD_eq_getElem?_getD]

open MvPolynomial in
private lemma LinSem_poly_single (s : ℕ) (l : List ℕ) :
    PVal.poly s [(l, 1)] = monomial (expV s l) 1 := by
  simp [PVal.poly]

private noncomputable def LinSem_e (s : ℕ) (I : LInst) (φ : ℕ → Bool) (i : ℕ) : Fin s →₀ ℕ :=
  if φ i then expV s (colL s I.a i) else 0

open MvPolynomial in
private lemma LinSem_val (s : ℕ) (I : LInst) (φ : ℕ → Bool) (i : ℕ) :
    (PConstr.val ⟨[i], [[(List.replicate s 0, 1)], [(colL s I.a i, 1)]]⟩ φ).poly s =
      monomial (LinSem_e s I φ i) 1 := by
  unfold LinSem_e
  cases h : φ i <;> simp [PConstr.val, h, LinSem_poly_single, LinSem_expV_zero]

open MvPolynomial in
private lemma LinSem_prod (s : ℕ) (I : LInst) (φ : ℕ → Bool) :
    ((toPInst s I).C.map fun c => (c.val φ).poly s).prod =
      monomial (∑ i ∈ Finset.range I.n, LinSem_e s I φ i) 1 := by
  rw [monomial_sum_one, ← List.toFinset_range, List.prod_toFinset _ (List.nodup_range)]
  simp only [toPInst, linCons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact LinSem_val s I φ i

open MvPolynomial Classical in
private lemma LinSem_Z (s : ℕ) (I : LInst) :
    (toPInst s I).Z s = ∑ φ : Fin I.n → Bool, if SatF I.F (asgnN I.n φ) then
      monomial (∑ i ∈ Finset.range I.n, LinSem_e s I (asgnN I.n φ) i) 1 else 0 := by
  unfold PInst.Z
  simp only [LinSem_prod]
  congr 1

private lemma LinSem_e_eq (s : ℕ) (I : LInst) (φ : Fin I.n → Bool) (v : Fin s → ℕ) :
    (∑ i ∈ Finset.range I.n, LinSem_e s I (asgnN I.n φ) i) = Finsupp.equivFunOnFinite.symm v ↔
      ∀ j, ∑ i, I.coef s j i * (if φ i then 1 else 0) = v j := by
  have key : ∀ j : Fin s, (∑ i ∈ Finset.range I.n, LinSem_e s I (asgnN I.n φ) i) j =
      ∑ i, I.coef s j i * (if φ i then 1 else 0) := by
    intro j
    rw [Finsupp.finsetSum_apply, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : asgnN I.n φ i = φ i := by simp [asgnN]
    unfold LinSem_e
    rw [hi]
    cases φ i <;> simp [expV, colL, LInst.coef, List.getD_eq_getElem?_getD]
  rw [Finsupp.ext_iff]
  simp [key]

private lemma LinSem_coeff (s : ℕ) (I : LInst) (r : ℕ) :
    ((toPInst s I).Z s).coeff (boxExp s (I.n * I.W) r) =
      (numV I.n s I.F (I.coef s) (boxVec s (I.n * I.W) r) : ℤ) := by
  classical
  rw [LinSem_Z, MvPolynomial.coeff_sum]
  unfold numV boxExp
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have h3 := LinSem_e_eq s I φ (boxVec s (I.n * I.W) r)
  by_cases h1 : SatF I.F (asgnN I.n φ) <;>
    by_cases h2 : ∀ j, ∑ i, I.coef s j i * (if φ i then 1 else 0) = boxVec s (I.n * I.W) r j
  · rw [ite_eq_left h1, MvPolynomial.coeff_monomial, ite_eq_left (h3.2 h2), ite_eq_left ⟨h1, h2⟩]
    simp
  · rw [ite_eq_left h1, MvPolynomial.coeff_monomial, ite_eq_right (mt h3.1 h2), ite_eq_right (fun h => h2 h.2)]
    simp
  · simp [h1]
  · simp [h1]

theorem outNats_toPInst (s : ℕ) (I : LInst) (hI : I.WellFormed s) :
    (toPInst s I).outNats s = (I.outNats s).flatMap fun N => [0, N] := by
  have hdeg : (toPInst s I).deg = I.n * I.W := by simp [PInst.deg, toPInst, linCons]
  unfold PInst.outNats LInst.outNats
  rw [List.flatMap_map, hdeg]
  refine List.flatMap_congr fun r _ => ?_
  rw [LinSem_coeff]
  simp

end RingCSP.Costs
