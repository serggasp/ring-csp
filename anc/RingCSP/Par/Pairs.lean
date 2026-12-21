module

public import RingCSP.Par.ConnDefs

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

theorem mem_adjPairs {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n × Fin n) :
    p ∈ adjPairs G ↔ G.Adj p.1 p.2 := by
  classical
  unfold adjPairs
  simp [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange]
  constructor
  · rintro ⟨a, b, h, rfl⟩
    simpa using h
  · intro h
    exact ⟨p.1, p.2, by simpa using h, rfl⟩

theorem mem_closedPairs {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n × Fin n) :
    p ∈ closedPairs G ↔ p.1 = p.2 ∨ G.Adj p.1 p.2 := by
  classical
  unfold closedPairs
  simp [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange]
  constructor
  · rintro ⟨a, h | ⟨b, hb, h⟩⟩
    · subst h
      exact Or.inl rfl
    · subst h
      exact Or.inr hb
  · rintro (h | h)
    · exact ⟨p.2, Or.inl (Prod.ext h.symm rfl)⟩
    · exact ⟨p.2, Or.inr ⟨p.1, h, Prod.mk.eta⟩⟩

private theorem len_filter_finRange {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ((List.finRange n).filter fun v => decide (p v)).length = (Finset.univ.filter p).card := by
  rfl

theorem length_adjPairs {n : ℕ} (G : SimpleGraph (Fin n)) :
    (adjPairs G).length = 2 * G.edgeSet.ncard := by
  classical
  have hdeg : ∀ u : Fin n,
      (((List.finRange n).filter fun v => decide (G.Adj u v)).map fun v => (u, v)).length
        = G.degree u := by
    intro u
    rw [List.length_map, len_filter_finRange, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  unfold adjPairs
  rw [List.length_flatMap]
  simp_rw [hdeg]
  have hs : (List.map (fun a => G.degree a) (List.finRange n)).sum = ∑ u, G.degree u := rfl
  rw [hs, SimpleGraph.sum_degrees_eq_twice_card_edges, ← G.coe_edgeFinset, Set.ncard_coe_finset]

theorem length_closedPairs {n : ℕ} (G : SimpleGraph (Fin n)) :
    (closedPairs G).length = n + 2 * G.edgeSet.ncard := by
  classical
  have hdeg : ∀ v : Fin n,
      (((List.finRange n).filter fun u => decide (u = v ∨ G.Adj u v)).map fun u => (u, v)).length
        = G.degree v + 1 := by
    intro v
    rw [List.length_map, len_filter_finRange]
    have hc : (Finset.univ.filter fun u => u = v ∨ G.Adj u v)
        = insert v (G.neighborFinset v) := by
      ext u
      simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
    have hn : v ∉ G.neighborFinset v := by simp
    rw [hc, Finset.card_insert_of_notMem hn, G.card_neighborFinset_eq_degree]
  unfold closedPairs
  rw [List.length_flatMap]
  simp_rw [hdeg]
  have hs : (List.map (fun a => G.degree a + 1) (List.finRange n)).sum
      = ∑ u, (G.degree u + 1) := rfl
  rw [hs, Finset.sum_add_distrib, SimpleGraph.sum_degrees_eq_twice_card_edges,
    ← G.coe_edgeFinset, Set.ncard_coe_finset]
  simp
  omega

end RingCSP.Par
