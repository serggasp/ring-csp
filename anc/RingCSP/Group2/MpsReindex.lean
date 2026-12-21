module

public import RingCSP.Group2.G2MpsDefs

@[expose] public section

namespace RingCSP.Group2.Mps

open RingCSPSpec RingCSPSpecGroup2

variable (M : MPSShape)

private theorem MpsReindex_bondValB_congr (c : Fin M.S.m) (β β' : Fin (M.arity c - 1) → Fin M.p)
    (j : ℕ) (hj : j ≤ M.arity c)
    (h : ∀ h1 : 1 ≤ j ∧ j < M.arity c, β ⟨j - 1, by omega⟩ = β' ⟨j - 1, by omega⟩) :
    bondValB M c β j hj = bondValB M c β' j hj := by
  unfold bondValB
  split_ifs with h1
  · rw [h h1]
  · rfl

/-- `qOf M ψ k` depends only on the values of `ψ` on the scope of `k`. -/
theorem qOf_congr (ψ ψ' : PAssign M) (k : PCon M) (h : ∀ v ∈ pscope M k, ψ v = ψ' v) :
    qOf M ψ k = qOf M ψ' k := by
  obtain ⟨c, i⟩ := k
  have h0 : ψ (.inl ((M.ord c).get i)) = ψ' (.inl ((M.ord c).get i)) :=
    h _ (Finset.mem_insert_self _ _)
  have h1 := MpsReindex_bondValB_congr M c (fun b => ψ (.inr ⟨c, b⟩))
    (fun b => ψ' (.inr ⟨c, b⟩)) i (by have := i.2; omega) (fun hb => h _ (by
      simp only [pscope]
      refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
      simp [bondVar, hb]))
  have h2 := MpsReindex_bondValB_congr M c (fun b => ψ (.inr ⟨c, b⟩))
    (fun b => ψ' (.inr ⟨c, b⟩)) (i + 1) (by have := i.2; omega) (fun hb => h _ (by
      simp only [pscope]
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      simp [bondVar, hb]))
  simp only [qOf, qOfB]
  rw [h0, h1, h2]

theorem toQuery_liftAssign (hp : 0 < M.p) (ψ : PAssign M) (k : Fin (pm M)) :
    toQuery M hp k (fun x => liftAssign M hp ψ x) = qOf M ψ ((conEquiv M).symm k) := by
  unfold toQuery
  apply qOf_congr
  intro v hv
  simp only [getV, hv, ↓reduceDIte]
  apply Fin.ext
  simp only [Fin.val_cast, liftAssign]
  have key : ∀ w, w = v → (ψ w).val = (ψ v).val := by rintro _ rfl; rfl
  exact key _ ((varEquiv M).symm_apply_apply v)

theorem partitionFn_plusShape_eq_sum (hp : 0 < M.p) (R : Type) [CommRing R] (h : M.Query → R) :
    partitionFn (plusShape M hp) R (fP M hp R h) = ∑ ψ : PAssign M, ∏ k : PCon M, h (qOf M ψ k) := by
  unfold partitionFn
  refine (Fintype.sum_equiv (M := R) (Equiv.piCongrLeft' _ (varEquiv M))
    (fun ψ : PAssign M => ∏ k : PCon M, h (qOf M ψ k)) _ (fun ψ => ?_)).symm
  refine Fintype.prod_equiv (conEquiv M) _ _ (fun k => ?_)
  change _ = h (toQuery M hp (conEquiv M k) (fun x => liftAssign M hp ψ x))
  rw [toQuery_liftAssign, Equiv.symm_apply_apply]

end RingCSP.Group2.Mps
