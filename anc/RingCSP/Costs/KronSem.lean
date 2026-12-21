module

public import RingCSP.Costs.CostDefs

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

private lemma KronSem_getD_le {W : ℕ} {l : List ℕ} (h : ∀ e ∈ l, e ≤ W) (i : ℕ) :
    l.getD i 0 ≤ W := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? hx)

private lemma KronSem_eval_monomial (s β D W : ℕ) (l : List ℕ) (z : ℤ) (h : ∀ e ∈ l, e ≤ W) :
    MvPolynomial.eval (kpt s β D) (MvPolynomial.monomial (expV s l) z) =
      z * 2 ^ (β * kidx s D W l) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  congr 1
  simp only [expV, Finsupp.coe_equivFunOnFinite_symm, kpt, kidx, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  congr 1
  have hl : ∀ f : ℕ → ℕ, ((List.range s).map f).sum = ∑ i : Fin s, f i := by
    intro f
    rw [Fin.sum_univ_eq_sum_range]
    rfl
  rw [hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [min_eq_left (KronSem_getD_le h i)]
  ring

private lemma KronSem_eval_poly (s β D W : ℕ) (p : PVal)
    (h : ∀ tm ∈ p, ∀ e ∈ tm.1, e ≤ W) :
    MvPolynomial.eval (kpt s β D) (p.poly s) = kronInt s β D W p := by
  induction p with
  | nil => simp [PVal.poly, kronInt]
  | cons tm p ih =>
    have h' : ∀ tm ∈ p, ∀ e ∈ tm.1, e ≤ W := fun t ht => h t (List.mem_cons_of_mem _ ht)
    have := ih h'
    simp only [PVal.poly, kronInt, List.map_cons, List.sum_cons, map_add] at this ⊢
    rw [this, KronSem_eval_monomial s β D W tm.1 tm.2 (h tm List.mem_cons_self)]

private lemma KronSem_val (s β : ℕ) (I : PInst) (hI : I.WellFormed s) (c : PConstr)
    (hc : c ∈ I.C) (φ : ℕ → Bool) :
    MvPolynomial.eval (kpt s β I.deg) ((c.val φ).poly s) =
      (WConstr.mk c.scope (c.table.map (kronInt s β I.deg I.W))).val φ := by
  have hT := (hI.2 c hc).2.2.2
  simp only [PConstr.val, WConstr.val, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hx : c.table[Nat.ofDigits 2 (c.scope.map fun x => if φ x then 1 else 0)]? with
  | none => simp [PVal.poly]
  | some p =>
    simp only [Option.getD_some, Option.map_some]
    exact KronSem_eval_poly s β I.deg I.W p
      (fun tm htm => ((hT p (List.mem_of_getElem? hx)).1 tm htm).2)

theorem kronI_Z (s β : ℕ) (I : PInst) (hI : I.WellFormed s) :
    (kronI s β I).Z = MvPolynomial.eval (kpt s β I.deg) (I.Z s) := by
  classical
  simp only [WInst.Z, PInst.Z, map_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [apply_ite (MvPolynomial.eval (kpt s β I.deg)), map_zero, map_list_prod, List.map_map]
  by_cases hS : SatF I.F (asgnN I.n φ)
  · rw [ite_eq_left hS, ite_eq_left (show (kronI s β I).Sat ((kronI s β I).asgn φ) from hS)]
    simp only [kronI, List.map_map]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    exact (KronSem_val s β I hI c hc _).symm
  · rw [ite_eq_right hS, ite_eq_right (show ¬ (kronI s β I).Sat ((kronI s β I).asgn φ) from hS)]

end RingCSP.Costs
