module

public import RingCSP.Group2.G2MpsDefs

@[expose] public section

namespace RingCSP.Group2.Mps

open RingCSPSpec RingCSPSpecGroup2

variable (M : MPSShape)

private lemma cwidth_bond_idx (c : Fin M.S.m) (j : ℕ) (v : PVar M)
    (hv : v ∈ (bondVar M c j).toFinset) :
    ∃ a : Fin (M.arity c - 1), v = .inr ⟨c, a⟩ ∧ a.1 + 1 = j := by
  unfold bondVar at hv
  split_ifs at hv with h
  · simp only [Option.mem_toFinset, Option.mem_def, Option.some.injEq] at hv
    exact ⟨⟨j - 1, by omega⟩, hv.symm, by simp only; omega⟩
  · simp at hv

private lemma cwidth_sum_bond (c : Fin M.S.m) (j : ℕ) :
    ∑ v ∈ (bondVar M c j).toFinset, Real.logb 2 (pdom M v : ℝ) =
      ((bondVar M c j).toFinset.card : ℝ) * Real.logb 2 M.p := by
  rw [Finset.sum_congr rfl (g := fun _ => Real.logb 2 (M.p : ℝ))]
  · rw [Finset.sum_const, nsmul_eq_mul]
  · intro v hv
    obtain ⟨a, rfl, -⟩ := cwidth_bond_idx M c j v hv
    rfl

theorem cwidth_plusShape (hp : 0 < M.p) (k : PCon M) :
    (plusShape M hp).cwidth (conEquiv M k) =
      M.S.width ((M.ord k.1).get k.2) +
        (((bondVar M k.1 k.2).toFinset.card + (bondVar M k.1 (k.2 + 1)).toFinset.card : ℕ) : ℝ) *
          Real.logb 2 M.p := by
  have hnot : (Sum.inl ((M.ord k.1).get k.2) : PVar M) ∉
      (bondVar M k.1 k.2).toFinset ∪ (bondVar M k.1 (k.2 + 1)).toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨a, hb, -⟩ := cwidth_bond_idx M _ _ _ h
      exact Sum.inl_ne_inr hb
    · obtain ⟨a, hb, -⟩ := cwidth_bond_idx M _ _ _ h
      exact Sum.inl_ne_inr hb
  have hdisj : Disjoint (bondVar M k.1 k.2).toFinset (bondVar M k.1 (k.2 + 1)).toFinset := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨a1, rfl, ha1⟩ := cwidth_bond_idx M _ _ _ h1
    obtain ⟨a2, he, ha2⟩ := cwidth_bond_idx M _ _ _ h2
    have heq := Sum.inr.inj he
    have hval : a1.1 = a2.1 := by
      obtain ⟨-, h⟩ := Sigma.mk.inj_iff.mp heq
      exact congrArg Fin.val (eq_of_heq h)
    omega
  unfold Shape.cwidth
  simp only [plusShape]
  rw [Finset.sum_map]
  simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, Shape.width]
  unfold pscope
  rw [Finset.sum_insert hnot, Finset.sum_union hdisj, cwidth_sum_bond M, cwidth_sum_bond M]
  rw [Nat.cast_add, add_mul]
  simp [add_comm, pdom]

end RingCSP.Group2.Mps
