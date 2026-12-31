/-
Proof of `cor:steiner-forest-edges`, reduction form (`PaperII.Batch3.CorSteinerForestEdgesR`).
Does not depend on `TandonHyp`.

A set `U` of vertices of the subdivision `G'` connecting the pairs of the proof contains `V(G)`, so
it is `V(G) ∪ A` (`UA A`) for the set `A` of edge vertices in it; its cost is `κ(A)`, and the
components of `G'[V(G) ∪ A]` restricted to `V(G)` are those of `(V(G), A)` (the maps `F`, `G` of
`ComponentsCspProof.Subdiv`).
-/
import PaperII.Proofs.ConnCommon

namespace PaperII.Batch3.SteinerEdgesProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3.ConnCommon
open PaperII.Batch2.ComponentsCspProof

variable {n : ℕ} (G : Multigraph n) (κ : Fin G.m → ℕ)

/-- `V(G) ∪ A`. -/
def UA (A : Finset (Fin G.m)) : Finset (Fin (n + G.m)) :=
  Finset.univ.image (Fin.castAdd G.m) ∪ A.image (Fin.natAdd n)

lemma mem_UA (A : Finset (Fin G.m)) (a : Fin (n + G.m)) :
    a ∈ UA G A ↔ a ∈ Subdiv.selU G.edges A := by
  unfold UA Subdiv.selU
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  show _ ↔ (a : ℕ) < n ∨ ∃ e ∈ A, (a : ℕ) = n + e
  constructor
  · rintro (⟨v, rfl⟩ | ⟨e, he, rfl⟩)
    · left; simp
    · right; exact ⟨e, he, by simp⟩
  · rintro (h | ⟨e, he, h⟩)
    · left; exact ⟨⟨a, h⟩, Fin.ext (by simp)⟩
    · right; exact ⟨e, he, Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩

lemma coe_UA (A : Finset (Fin G.m)) : (UA G A : Set (Fin (n + G.m))) = Subdiv.selU G.edges A := by
  ext a; exact mem_UA G A a

lemma natAdd_mem_UA (A : Finset (Fin G.m)) (e : Fin G.m) : Fin.natAdd n e ∈ UA G A ↔ e ∈ A := by
  unfold UA
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨v, hv⟩ | ⟨e', he', h⟩)
    · have := congrArg Fin.val hv; simp at this; omega
    · rwa [← (Fin.natAdd_inj n).1 h]
  · intro h; exact Or.inr ⟨e, h, rfl⟩

lemma castAdd_mem_UA (A : Finset (Fin G.m)) (v : Fin n) : Fin.castAdd G.m v ∈ UA G A := by
  unfold UA; simp

lemma cost_UA (A : Finset (Fin G.m)) :
    costOf (SteinerEdges.subdiv G κ).κ (UA G A) = costOf κ A := by
  let f : Fin (n + G.m) → ℕ := fun a =>
    if h : (a : ℕ) < n then 0 else κ ⟨a - n, by have := a.isLt; omega⟩
  have hf : costOf (SteinerEdges.subdiv G κ).κ (UA G A) = ∑ a ∈ UA G A, f a := rfl
  rw [hf]
  unfold costOf UA
  rw [Finset.sum_union]
  · rw [Finset.sum_image (fun a _ b _ h => (Fin.castAdd_inj).1 h),
      Finset.sum_image (fun a _ b _ h => (Fin.natAdd_inj n).1 h)]
    have h1 : ∀ v : Fin n, f (Fin.castAdd G.m v) = 0 := by
      intro v; simp [f]
    have h2 : ∀ e : Fin G.m, f (Fin.natAdd n e) = κ e := by
      intro e
      simp only [f, Fin.val_natAdd]
      rw [dif_neg (by omega)]
      congr 1; ext; simp
    simp [h1, h2]
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨v, rfl⟩ := ha
    obtain ⟨e, -, he⟩ := hb
    have := congrArg Fin.val he; simp at this; omega

/-- Reachability in an induced subgraph is invariant under equality of the vertex sets. -/
lemma reach_congr {V : Type} (H : SimpleGraph V) {s t : Set V} (hst : s = t) (u v : V)
    (hu : u ∈ s) (hv : v ∈ s) :
    (H.induce s).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ↔ (H.induce t).Reachable ⟨u, hst ▸ hu⟩ ⟨v, hst ▸ hv⟩ := by
  subst hst; rfl

/-- Original vertices `u, v` are joined in the induced subdivision iff they are joined in
`(V, A)`. -/
lemma reach_subdiv (A : Finset (Fin G.m)) (u v : Fin n) :
    (Subdiv.HH G.edges A).Reachable (Subdiv.vtx G.edges A u) (Subdiv.vtx G.edges A v) ↔
      (G.spanning A).Reachable u v := by
  constructor
  · intro h
    have h1 := congrArg (Subdiv.G G.edges A) (SimpleGraph.ConnectedComponent.sound h)
    have e1 : ∀ w, Subdiv.G G.edges A ((Subdiv.HH G.edges A).connectedComponentMk
        (Subdiv.vtx G.edges A w)) = (Subdiv.KK G.edges A).connectedComponentMk w := by
      intro w
      have := Subdiv.G_F G.edges A ((Subdiv.KK G.edges A).connectedComponentMk w)
      simpa [Subdiv.F] using this
    rw [e1, e1] at h1
    exact SimpleGraph.ConnectedComponent.exact h1
  · intro h
    have h1 := congrArg (Subdiv.F G.edges A) (SimpleGraph.ConnectedComponent.sound h)
    simp only [Subdiv.F, SimpleGraph.ConnectedComponent.lift_mk] at h1
    exact SimpleGraph.ConnectedComponent.exact h1

lemma connects_UA (D : List (Fin n × Fin n)) (A : Finset (Fin G.m)) :
    Steiner.Connects (SteinerEdges.subdiv G κ) (SteinerEdges.pairs G D) (UA G A) ↔
      ∀ p ∈ D, (G.spanning A).Reachable p.1 p.2 := by
  constructor
  · intro h p hp
    have hm : (Fin.castAdd G.m p.1, Fin.castAdd G.m p.2) ∈ SteinerEdges.pairs G D :=
      List.mem_append_left _ (List.mem_map_of_mem (f := fun p : Fin n × Fin n =>
        (Fin.castAdd G.m p.1, Fin.castAdd G.m p.2)) hp)
    obtain ⟨h1, h2, hr⟩ := h _ hm
    rw [← reach_subdiv]
    exact (reach_congr _ (coe_UA G A) _ _ h1 h2).1 hr
  · intro h q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      refine ⟨castAdd_mem_UA G A _, castAdd_mem_UA G A _, ?_⟩
      refine (reach_congr _ (coe_UA G A) _ _ _ _).2 ?_
      exact (reach_subdiv G A p.1 p.2).2 (h p hp)
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hq
      exact ⟨castAdd_mem_UA G A _, castAdd_mem_UA G A _, SimpleGraph.Reachable.refl _⟩

lemma m_subdiv : (SteinerEdges.subdiv G κ).m ≤ 2 * G.m := by
  classical
  let E := G.edges
  let f : Fin E.length × Bool → Sym2 (Fin (n + E.length)) := fun p =>
    s(Fin.castAdd _ (if p.2 then (E.get p.1).1 else (E.get p.1).2), ⟨n + p.1, by omega⟩)
  have hsub : (Subdiv.subdiv E).edgeSet ⊆ ↑(Finset.univ.image f) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet, Subdiv.subdiv, SimpleGraph.fromRel_adj] at he
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      have key : ∀ x y : Fin (n + E.length), (∃ e : Fin E.length,
          (y : ℕ) = n + e ∧ (((E.get e).1 : ℕ) = x ∨ ((E.get e).2 : ℕ) = x)) →
          ∃ p, f p = s(x, y) := by
        rintro x y ⟨e, hy, hx | hx⟩
        · exact ⟨(e, true), by simp only [f, if_true]; congr 1 <;> ext <;> simp at hx ⊢ <;> omega⟩
        · exact ⟨(e, false), by simp only [f, Bool.false_eq_true, if_false]; congr 1 <;> ext <;>
            simp at hx ⊢ <;> omega⟩
      rcases he.2 with h | h
      · exact key a b h
      · obtain ⟨p, hp⟩ := key b a h
        exact ⟨p, hp.trans Sym2.eq_swap⟩
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := (Finset.card_image_le (s := Finset.univ) (f := f))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h2
  have : (SteinerEdges.subdiv G κ).m = (Subdiv.subdiv E).edgeSet.ncard :=
    length_edgeList (SteinerEdges.subdiv G κ).G
  have hm : G.m = E.length := rfl
  omega

end PaperII.Batch3.SteinerEdgesProof

namespace PaperII.Batch3

open SteinerEdgesProof ConnCommon in
theorem corSteinerForestEdgesR : CorSteinerForestEdgesR := by
  classical
  intro C n G κ D hκ
  refine ⟨fun h => ?_, rfl, m_subdiv G κ, fun a => ?_⟩
  · unfold SteinerEdges.count Steiner.count
    refine Finset.card_bij (fun A _ => UA G A) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, (connects_UA G κ D A).2 hA.2⟩
      rw [cost_UA]; exact hA.1
    · intro A _ B _ hAB
      ext e
      rw [← natAdd_mem_UA G A e, ← natAdd_mem_UA G B e, hAB]
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
      set A : Finset (Fin G.m) := Finset.univ.filter fun e => Fin.natAdd n e ∈ U
      have hUA : UA G A = U := by
        ext a
        by_cases ha : (a : ℕ) < n
        · have hv : a = Fin.castAdd G.m ⟨a, ha⟩ := Fin.ext rfl
          refine ⟨fun _ => ?_, fun _ => hv ▸ castAdd_mem_UA G A _⟩
          have hm : (a, a) ∈ SteinerEdges.pairs G D := by
            rw [hv]
            exact List.mem_append_right _ (List.mem_map_of_mem (f := fun v : Fin n =>
              (Fin.castAdd G.m v, Fin.castAdd G.m v)) (List.mem_finRange _))
          exact (hU.2 _ hm).1
        · have hv : a = Fin.natAdd n ⟨a - n, by have := a.isLt; omega⟩ :=
            Fin.ext (by simp only [Fin.val_natAdd]; omega)
          rw [hv, natAdd_mem_UA, Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
      refine ⟨A, ?_, hUA⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hUA] at hU
      exact ⟨by rw [← cost_UA G κ]; exact hU.1, (connects_UA G κ D A).1 hU.2⟩
  · show (if h : (a : ℕ) < n then 0 else κ ⟨a - n, _⟩) ≤ (n + G.m) ^ C
    split_ifs
    · exact Nat.zero_le _
    · exact (hκ _).trans (Nat.pow_le_pow_left (by omega) C)

end PaperII.Batch3

#print axioms PaperII.Batch3.corSteinerForestEdgesR
