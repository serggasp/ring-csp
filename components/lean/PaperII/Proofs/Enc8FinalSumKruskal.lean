/-
Paper II, Appendix A, Part G, `enc:final-sum` (support): `enc:kruskal` for a general copy graph
`CopyData` (as `Enc7Kruskal.skip` and `tree_unique` for Part F): a spanning tree containing the
copy edges passes all its tree tests exactly if it is the Kruskal tree `T*`.
-/
import PaperII.Proofs.Enc8RecIdKruskal

set_option linter.deprecated false

namespace PaperII.Batch8

namespace G

namespace Enc8RecId

open Finset PaperII.Batch7.Proofs

open Classical

variable {G : CopyData} (𝔣 : G.Fields)

/-- The skip property: an edge not in `T*` has its ends joined by edges of `T*` of higher
priority. -/
lemma skip (e : Fin G.M1) (he : e ∉ CopyData.Tstar 𝔣) :
    (G.gr (CopyData.above 𝔣 (CopyData.Tstar 𝔣) e)).Reachable (G.ends e).1 (G.ends e).2 := by
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem (sorted_mem 𝔣 e)
  have hT : CopyData.Tstar 𝔣 = l2.foldl (kstep G) (kstep G (l1.foldl (kstep G) ∅) e) := by
    rw [Tstar_eq, hl, List.foldl_append, List.foldl_cons]
  set K1 := l1.foldl (kstep G) ∅
  have hr : (G.gr K1).Reachable (G.ends e).1 (G.ends e).2 := by
    by_contra hr
    apply he
    rw [hT]
    apply fold_mono
    unfold kstep; rw [if_neg hr]; exact Finset.mem_insert_self _ _
  have hK1T : K1 ⊆ CopyData.Tstar 𝔣 := by
    rw [hT]; refine le_trans ?_ (fold_mono _ _)
    unfold kstep; rw [if_pos hr]
  have hnd := sorted_nodup 𝔣
  have hpw := sorted_pw 𝔣
  rw [hl] at hnd hpw
  have hK1 : K1 ⊆ CopyData.above 𝔣 (CopyData.Tstar 𝔣) e := by
    intro f hf
    have hfl : f ∈ l1 := by
      have := fold_sub l1 ∅ hf; simpa using this
    simp only [CopyData.above, Finset.mem_filter]
    refine ⟨hK1T hf, ?_⟩
    have h1 := List.pairwise_append.1 hpw
    have hle : CopyData.prioN 𝔣 e ≤ CopyData.prioN 𝔣 f := h1.2.2 f hfl e (List.mem_cons_self)
    have hne : f ≠ e := by
      intro h; subst h
      exact (List.nodup_append.1 hnd).2.2 f hfl f List.mem_cons_self rfl
    exact lt_of_le_of_ne hle (fun h => hne (prioN_inj 𝔣 h).symm)
  exact reach_mono hK1 hr

lemma reach_of_adj_reach' {V : Type*} {A B : SimpleGraph V} (h : ∀ a c, A.Adj a c → B.Reachable a c)
    {u v : V} (hr : A.Reachable u v) : B.Reachable u v := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- A spanning tree containing the copy edges that passes all its tree tests is `T*`. -/
lemma tree_unique (hI : ∀ p ∈ G.items, p.1 ≠ p.2) (hn : 0 < G.n) (T : Finset (Fin G.M1))
    (hT : T ∈ CopyData.STC G)
    (H : ∀ e ∉ T, (G.gr (CopyData.above 𝔣 T e)).Reachable (G.ends e).1 (G.ends e).2) :
    T = CopyData.Tstar 𝔣 := by
  simp only [CopyData.STC, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  have hsub : CopyData.Tstar 𝔣 ⊆ T := by
    intro f hf
    by_contra hfT
    have hr : (G.gr (CopyData.above 𝔣 (CopyData.Tstar 𝔣) f)).Reachable (G.ends f).1 (G.ends f).2 := by
      refine reach_of_adj_reach' (fun a c hac => ?_) (H f hfT)
      rw [gr_adj'] at hac
      obtain ⟨_, g, hg, he⟩ := hac
      simp only [CopyData.above, Finset.mem_filter] at hg
      have hgr : (G.gr (CopyData.above 𝔣 (CopyData.Tstar 𝔣) f)).Reachable (G.ends g).1 (G.ends g).2 := by
        by_cases hgT : g ∈ CopyData.Tstar 𝔣
        · exact (adj_ends (by simp [CopyData.above, hgT, hg.2])).reachable
        · refine reach_mono ?_ (skip 𝔣 g hgT)
          intro e he
          simp only [CopyData.above, Finset.mem_filter] at he ⊢
          exact ⟨he.1, lt_trans hg.2 he.2⟩
      rcases he with he | he
      · rw [he] at hgr; exact hgr
      · rw [he] at hgr; exact hgr.symm
    have hac := (Inv_Tstar 𝔣).2.2
    have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hac (adj_ends hf)
    rw [SimpleGraph.isBridge_iff] at hb
    apply hb
    refine hr.mono ?_
    intro a c hac
    rw [gr_adj'] at hac
    obtain ⟨hne, g, hg, he⟩ := hac
    simp only [CopyData.above, Finset.mem_filter] at hg
    rw [SimpleGraph.deleteEdges_adj, gr_adj']
    refine ⟨⟨hne, g, hg.1, he⟩, ?_⟩
    have hgf : g ≠ f := fun h => by subst h; exact lt_irrefl _ hg.2
    intro hmem
    rw [Set.mem_singleton_iff] at hmem
    apply hgf
    apply Enc8CopyGraph.CG.ends_inj hI
    simp only
    rcases he with he | he
    · rw [he, hmem]
    · rw [he]; simp only; rw [Sym2.eq_swap, hmem]
  have h1 := card_of_tree hI _ (Tstar_tree 𝔣 hn)
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- **enc:kruskal** for a general copy graph: for `T ∈ STC`, all tree tests pass iff `T = T*`. -/
theorem tests_iff (hI : ∀ p ∈ G.items, p.1 ≠ p.2) (hn : 0 < G.n) (T : Finset (Fin G.M1))
    (hT : T ∈ CopyData.STC G) :
    (∀ e ∉ T, (G.gr (CopyData.above 𝔣 T e)).Reachable (G.ends e).1 (G.ends e).2) ↔
      T = CopyData.Tstar 𝔣 := by
  constructor
  · exact tree_unique 𝔣 hI hn T hT
  · rintro rfl e he
    exact skip 𝔣 e he

end Enc8RecId

end G

end PaperII.Batch8
