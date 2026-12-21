module

public import RingCSP.Steps.LinkDefs
public import RingCSP.Cont.HSize

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont

theorem FILE_arcAt_lt (G : Digraph) (i : ℕ) (hi : i < G.arcs.length) :
    arcAt G i = (G.arcs[i].1, G.arcs[i].2.1) := by
  unfold arcAt
  rw [List.getD_eq_getElem _ _ hi]

theorem FILE_arcAt_reweight (G : Digraph) (w : ℕ → ℕ) (i : ℕ) :
    arcAt (reweight G w) i = arcAt G i := by
  by_cases hi : i < G.arcs.length
  · simp [arcAt, reweight, List.getD_eq_getElem?_getD, hi]
  · simp [arcAt, reweight, List.getD_eq_getElem?_getD, hi]

theorem reweight_wf (G : Digraph) (hwf : G.WellFormed) (w : ℕ → ℕ) : (reweight G w).WellFormed := by
  obtain ⟨h1, h2⟩ := hwf
  have hmap : (reweight G w).arcs.map (fun a => (a.1, a.2.1)) =
      G.arcs.map (fun a => (a.1, a.2.1)) := by
    apply List.ext_getElem
    · simp [reweight]
    · intro i hi1 hi2
      have hi : i < G.arcs.length := by simpa [reweight] using hi1
      simp [reweight, FILE_arcAt_lt G i hi]
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [reweight, List.mem_map, List.mem_range] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨e1, e2, e3, _⟩ := h1 _ (List.getElem_mem hi)
    have hw : w i ≤ ∑ j ∈ range G.arcs.length, w j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) (mem_range.2 hi)
    simp only [reweight, FILE_arcAt_lt G i hi]
    exact ⟨e1, e2, e3, by omega⟩
  · rw [hmap]
    exact h2

theorem reweight_n (G : Digraph) (w : ℕ → ℕ) :
    (reweight G w).n = G.n ∧ (reweight G w).arcs.length = G.arcs.length := by
  simp [reweight]

theorem arcC_reweight (G : Digraph) (w : ℕ → ℕ) (i : ℕ) (hi : i < G.arcs.length) :
    arcC (reweight G w) i = w i := by
  simp [arcC, reweight, List.getD_eq_getElem?_getD, hi]

theorem FILE_lkSucc_reweight (G : Digraph) (w : ℕ → ℕ) (S : Finset ℕ) (M : Finset (ℕ × ℕ)) :
    lkSucc (reweight G w) S M = lkSucc G S M := by
  funext v
  unfold lkSucc
  simp only [FILE_arcAt_reweight]

theorem linkElig_reweight (G : Digraph) (w : ℕ → ℕ) (k : HClass) (S : Finset ℕ) :
    LinkElig (reweight G w) k S ↔ LinkElig G k S := by
  have hlen : (reweight G w).arcs.length = G.arcs.length := (reweight_n G w).2
  simp only [LinkElig, IsLinkage, lkX, lkI, lkY, IsPM, Compat, vertsOf, tailsOf, headsOf,
    FILE_lkSucc_reweight, hlen, FILE_arcAt_reweight]

theorem linkElig_card (G : Digraph) (hwf : G.WellFormed) (k : HClass) (S S' : Finset ℕ)
    (hS : LinkElig G k S) (hS' : LinkElig G k S') : S.card = S'.card := by
  -- for a linkage, the tails of its arcs are distinct, so `|T| = |X| + |I|`
  have key : ∀ T : Finset ℕ, IsLinkage G T → T.card = (lkX G T).card + (lkI G T).card := by
    intro T hT
    have hinj : Set.InjOn (fun i => (arcAt G i).1) (T : Set ℕ) :=
      fun i hi j hj h => hT.2.1 i hi j hj h
    have h1 : (tailsOf G T).card = T.card := Finset.card_image_of_injOn hinj
    have h2 : lkX G T ∪ lkI G T = tailsOf G T := Finset.sdiff_union_inter _ _
    have h3 : Disjoint (lkX G T) (lkI G T) := by
      unfold lkX lkI
      exact disjoint_sdiff_inter _ _
    rw [← h1, ← h2, Finset.card_union_of_disjoint h3]
  rw [key S hS.1, key S' hS'.1, hS.2.1, hS.2.2.1, hS'.2.1, hS'.2.2.1]

theorem linkElig_subset (G : Digraph) (k : HClass) (S : Finset ℕ) (hS : LinkElig G k S) :
    S ⊆ range G.arcs.length :=
  hS.1.1

end RingCSP.Steps
