module

public import RingCSP.Group2.G2MpsDefs

@[expose] public section

namespace RingCSP.Group2.Mps

open RingCSPSpec RingCSPSpecGroup2

variable (M : MPSShape)

theorem arity_pos (hS : M.S.Reduced) (c : Fin M.S.m) : 0 < M.arity c := by
  obtain ⟨x, hx⟩ := hS.2.1 c
  rw [← M.ord_scope c, List.mem_toFinset] at hx
  exact List.length_pos_of_mem hx

private theorem mpsReduced_mem_pscope (hS : M.S.Reduced) (w : PVar M) :
    ∃ k : PCon M, w ∈ pscope M k := by
  rcases w with x | ⟨c, b⟩
  · obtain ⟨c, hc⟩ := hS.2.2.2 x
    rw [← M.ord_scope c, List.mem_toFinset] at hc
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
    refine ⟨⟨c, i⟩, ?_⟩
    unfold pscope
    subst hi
    exact Finset.mem_insert_self _ _
  · have hb := b.2
    refine ⟨⟨c, ⟨b.1 + 1, by omega⟩⟩, ?_⟩
    have hbv : bondVar M c (b.1 + 1) = some (.inr ⟨c, b⟩) := by
      unfold bondVar
      rw [dif_pos ⟨by omega, by omega⟩]
      simp
    have h1 : (Sum.inr ⟨c, b⟩ : PVar M) ∈ (bondVar M c (b.1 + 1)).toFinset := by
      rw [hbv]; simp
    unfold pscope
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h1)

theorem plusShape_reduced (hp : 0 < M.p) (hp2 : 2 ≤ M.p) (hS : M.S.Reduced) :
    (plusShape M hp).Reduced := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0 < pm M
    unfold pm
    exact lt_of_lt_of_le (arity_pos M hS ⟨0, hS.1⟩)
      (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hS.1⟩ : Fin M.S.m)))
  · intro k
    show ((pscope M ((conEquiv M).symm k)).map (varEquiv M).toEmbedding).Nonempty
    exact Finset.map_nonempty.mpr (Finset.insert_nonempty _ _)
  · intro v
    show 2 ≤ pdom M ((varEquiv M).symm v)
    generalize (varEquiv M).symm v = w
    cases w with
    | inl x => exact hS.2.2.1 x
    | inr _ => exact hp2
  · intro v
    obtain ⟨k, hk⟩ := mpsReduced_mem_pscope M hS ((varEquiv M).symm v)
    refine ⟨conEquiv M k, ?_⟩
    show v ∈ (pscope M ((conEquiv M).symm (conEquiv M k))).map (varEquiv M).toEmbedding
    rw [Equiv.symm_apply_apply]
    exact Finset.mem_map_equiv.mpr hk

end RingCSP.Group2.Mps
