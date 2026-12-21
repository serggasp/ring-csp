module

public import RingCSP.Sparse2.LDefs

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem LGfPoly_lowdeg (fl : List Bool) :
    (∑ i : Fin fl.length, (if fl[i] then 1 else 0 : Polynomial (ZMod 2)) * Polynomial.X ^ (i : ℕ)).degree
      < (fl.length : WithBot ℕ) := by
  have h : ∀ i : Fin fl.length,
      (if fl[i] then 1 else 0 : Polynomial (ZMod 2)) =
        Polynomial.C (if fl[i] then 1 else 0 : ZMod 2) := by
    intro i
    split_ifs <;> simp
  calc _ = (∑ i : Fin fl.length,
        Polynomial.C (if fl[i] then 1 else 0 : ZMod 2) * Polynomial.X ^ (i : ℕ)).degree := by
          congr 1
          exact Finset.sum_congr rfl fun i _ => by rw [h i]
    _ < _ := Polynomial.degree_sum_fin_lt (fun i : Fin fl.length => if fl[i] then (1 : ZMod 2) else 0)

theorem LGfPoly_monic (fl : List Bool) : (polyOf fl).Monic := by
  unfold polyOf
  exact Polynomial.monic_X_pow_add (LGfPoly_lowdeg fl)

theorem LGfPoly_natDegree (fl : List Bool) : (polyOf fl).natDegree = fl.length := by
  unfold polyOf
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt
    (by rw [Polynomial.degree_X_pow]; exact LGfPoly_lowdeg fl), Polynomial.natDegree_X_pow]

theorem LGfPoly_basis (fl : List Bool) :
    ∃ b : Module.Basis (Fin fl.length) (ZMod 2) (AdjoinRoot (polyOf fl)),
      ∀ x : List Bool, x.length = fl.length → ∀ i : Fin fl.length,
        b.repr (gfToF fl x) i = if x.getD i false then 1 else 0 := by
  classical
  let pb := AdjoinRoot.powerBasis' (LGfPoly_monic fl)
  let e : Fin pb.dim ≃ Fin fl.length := finCongr (LGfPoly_natDegree fl)
  refine ⟨pb.basis.reindex e, fun x hx i => ?_⟩
  have hx' : ∀ j : Fin x.length, (j : ℕ) < fl.length := fun j => by have := j.2; omega
  let ι : Fin x.length → Fin fl.length := fun j => ⟨j, hx' j⟩
  have hv : ∀ j : Fin x.length, ((e.symm (ι j) : Fin pb.dim) : ℕ) = j := by
    intro j
    have h1 : ((e (e.symm (ι j)) : Fin fl.length) : ℕ) = j := by
      rw [e.apply_symm_apply]
    exact h1
  have hgen : ∀ j : Fin x.length, pb.gen ^ (j : ℕ) = (pb.basis.reindex e) (ι j) := by
    intro j
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, hv j]
  have hsum : gfToF fl x = ∑ j : Fin x.length, if x[j] then (pb.basis.reindex e) (ι j) else 0 := by
    unfold gfToF
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hgen j]
    split_ifs <;> simp only [one_mul, zero_mul] <;> rfl
  have hi : (i : ℕ) < x.length := by have := i.2; omega
  rw [hsum, map_sum]
  simp only [apply_ite (pb.basis.reindex e).repr, Module.Basis.repr_self, map_zero]
  rw [Finsupp.finsetSum_apply]
  simp only [apply_ite (fun f : Fin fl.length →₀ ZMod 2 => f i), Finsupp.zero_apply,
    Finsupp.single_apply]
  rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin x.length)]
  · simp [ι, List.getD_eq_getElem?_getD, hi]
  · intro j _ hj
    have hne : ι j ≠ i := fun h => hj (Fin.ext (by simpa [ι] using congrArg Fin.val h))
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

end RingCSP.Sparse2
