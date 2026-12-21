module

public import RingCSP.Cont.HOrbit
public import RingCSP.Cont.WCanon
public import RingCSP.Cont.WLex

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

theorem memH_downClosed (G : Digraph) (hwf : G.WellFormed) :
    DownClosed G.arcs.length (memH G) := by
  intro S T hS hTS hmem
  classical
  unfold memH at hmem ⊢
  simp only [decide_eq_true_eq] at hmem ⊢
  rcases hmem with hS0 | ⟨k, hk⟩
  · left
    subst hS0
    exact Finset.subset_empty.mp hTS
  · by_cases hT0 : T = ∅
    · exact Or.inl hT0
    · right
      obtain ⟨MR, hT, hrep⟩ := link_sub G hwf k S T hk.1 hTS
      refine ⟨(lkX G T, lkI G T, lkY G T, MR), ?_⟩
      refine canon_sub G.arcs.length (LinkElig G) (hWt G) ?_ ?_ k _ S T hk hTS hT hrep
      · intro k' S' h
        exact h.1.1
      · intro S' T' hS' hT' h
        exact lexWt_inj _ _ _ le_rfl S' T' hS' hT' h

end RingCSP.Cont
