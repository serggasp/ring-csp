/-
Proof of `cor:edge-multiway-cuts`, reduction form (`PaperII.Batch4.CorEdgeMultiwayCutsR`). Does
not depend on `TandonHyp`. For `n ≥ 1` the number of components of a spanning subgraph lies in
`[n]` (`k_mem`), so summing the counts of cor:all-multicuts (with `D = ∅`) over `c ∈ [n]` forgets the
condition on the number of components.
-/
import PaperII.Spec.Batch4

namespace PaperII.Batch4.EdgeMultiwayCutsProof

open PaperII.Batch1 PaperII.Batch2

/-- `1 ≤ k(G) ≤ n` for a simple graph on `Fin n`, `n ≥ 1`. -/
lemma kGraph_mem {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n) : kGraph G ∈ Finset.Icc 1 n := by
  unfold kGraph
  rw [Finset.mem_Icc]
  constructor
  · have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨0, hn⟩⟩
    exact Nat.card_pos
  · calc Nat.card G.ConnectedComponent ≤ Nat.card (Fin n) :=
          Nat.card_le_card_of_surjective _ (fun c => c.ind fun v => ⟨v, rfl⟩)
      _ = n := Nat.card_eq_fintype_card.trans (Fintype.card_fin n)

/-- Summing a count over the number of components in `[n]` forgets that condition. -/
lemma sum_k (X : MGraph) (hn : 1 ≤ X.n) (P : Finset (Fin X.G.m) → Prop) [DecidablePred P] :
    ∑ c ∈ Finset.Icc 1 X.n, (Finset.univ.filter fun F => P F ∧ X.G.k Fᶜ = c).card =
      (Finset.univ.filter P).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun F => X.G.k Fᶜ) (t := Finset.Icc 1 X.n)
    (fun F _ => kGraph_mem _ hn)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.filter_filter]

theorem corEdgeMultiwayCutsR : CorEdgeMultiwayCutsR := by
  intro X T hT h2 s h
  classical
  have hn : 1 ≤ X.n := by
    rcases T with _ | ⟨t, _⟩
    · simp at h2
    · exact Nat.one_le_iff_ne_zero.2 fun h0 => (h0 ▸ t).elim0
  unfold MGraph.mwCount MGraph.count
  rw [← sum_k X hn]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine Finset.filter_congr fun F _ => ?_
  simp only [List.not_mem_nil, false_imp_iff, implies_true, true_and]
  tauto

end PaperII.Batch4.EdgeMultiwayCutsProof
