module

public import RingCSP.Group2.MpsBonds

@[expose] public section

namespace RingCSP.Group2.Mps

open RingCSPSpec RingCSPSpecGroup2

variable (M : MPSShape)

/-- Reindexing of the assignments of `S⁺`: `ψ ↦ (ψ restricted to the original variables,
interior bond values per constraint)`. -/
private def sum_qOf_equiv :
    PAssign M ≃ M.S.FullAssign × (∀ c : Fin M.S.m, Fin (M.arity c - 1) → Fin M.p) where
  toFun ψ := (fun x => ψ (.inl x), fun c b => ψ (.inr ⟨c, b⟩))
  invFun q := fun v =>
    match v with
    | .inl x => q.1 x
    | .inr b => q.2 b.1 b.2
  left_inv ψ := by
    funext v
    cases v <;> rfl
  right_inv q := Prod.ext (by funext x; rfl) (by funext c b; rfl)

theorem sum_qOf_eq (R : Type) [CommRing R] (h : M.Query → R) :
    ∑ ψ : PAssign M, ∏ k : PCon M, h (qOf M ψ k) = M.partitionFn R h := by
  have hrhs : M.partitionFn R h =
      ∑ q : M.S.FullAssign × (∀ c : Fin M.S.m, Fin (M.arity c - 1) → Fin M.p),
        ∏ c : Fin M.S.m, ∏ i : Fin (M.arity c), h (qOfB M q.1 c (q.2 c) i) := by
    unfold MPSShape.partitionFn
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun φ _ => ?_)
    simp only [constraintFn_eq_sum_bonds]
    rw [Fintype.prod_sum]
  rw [hrhs]
  refine Fintype.sum_equiv (sum_qOf_equiv M) _ _ (fun ψ => ?_)
  rw [Fintype.prod_sigma]
  rfl

end RingCSP.Group2.Mps
