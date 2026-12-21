module

public import RingCSP.TspRand.RDefs

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

theorem choose_mul_choose_le (a b i j : ℕ) : a.choose i * b.choose j ≤ (a + b).choose (i + j) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _) (a := (i, j)) (HasAntidiagonal.mem_antidiagonal.mpr rfl)

theorem prod_choose_le (l : List (ℕ × ℕ)) :
    (l.map fun x => x.1.choose x.2).prod ≤
      ((l.map Prod.fst).sum).choose ((l.map Prod.snd).sum) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    calc x.1.choose x.2 * (l.map fun x => x.1.choose x.2).prod
        ≤ x.1.choose x.2 * ((l.map Prod.fst).sum).choose ((l.map Prod.snd).sum) :=
          Nat.mul_le_mul le_rfl ih
      _ ≤ _ := choose_mul_choose_le _ _ _ _

end RingCSP.TspRand
