module

public import RingCSP.Rcsp.OracleBasic

@[expose] public section

namespace RingCSP.Rcsp

variable {O : Type}

theorem cost_sum {ι : Type} (s : Finset ι) (a : ι → OVal O) (T : ℕ)
    (h : ∀ i ∈ s, OCost (a i) T) : OCost (OVal.sum s a) (s.card * (T + 1) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, zero_mul, zero_add]
    refine OCost.congr cost_zero ?_
    intro R _ env
    simp [OVal.sum, OVal.zero]
  | insert x s hx ih =>
    have hx0 : OCost (a x) T := h x (Finset.mem_insert_self x s)
    have hs : ∀ i ∈ s, OCost (a i) T := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h2 := OCost.add hx0 (ih hs)
    rw [Finset.card_insert_of_notMem hx]
    refine OCost.congr (OCost.mono h2 (le_of_eq (by ring))) ?_
    intro R _ env
    simp [OVal.sum, OVal.add, Finset.sum_insert hx]

theorem cost_prod {ι : Type} (s : Finset ι) (a : ι → OVal O) (T : ℕ)
    (h : ∀ i ∈ s, OCost (a i) T) : OCost (OVal.prod s a) (s.card * (T + 1) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, zero_mul, zero_add]
    refine OCost.congr cost_one ?_
    intro R _ env
    simp [OVal.prod, OVal.one]
  | insert x s hx ih =>
    have hx0 : OCost (a x) T := h x (Finset.mem_insert_self x s)
    have hs : ∀ i ∈ s, OCost (a i) T := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h2 := OCost.mul hx0 (ih hs)
    rw [Finset.card_insert_of_notMem hx]
    refine OCost.congr (OCost.mono h2 (le_of_eq (by ring))) ?_
    intro R _ env
    simp [OVal.prod, OVal.mul, Finset.prod_insert hx]

end RingCSP.Rcsp
