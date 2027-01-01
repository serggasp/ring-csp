import PaperII.Spec.Batch6

/-! `enc:bijection` (Part G), vertex part: **transport of the exposure and assembly notions along an
order embedding** `e : Fin m ↪o Fin n` (used for the embedding of `Γ(𝔟,𝔯)` into `V^pot(𝔟)`). For a
graph `G` on `Fin m` and its image `G.map e` on `Fin n`: restrictions, reachability, components,
masses (for frames agreeing on the image), centroids, least centroids, subtrees, `IsTreeOn`,
decomposition nodes and frontiers correspond. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG.Tr

open Finset PaperII.Batch6 PaperII.Batch6.Expo

open Classical

variable {m n : ℕ} (e : Fin m ↪o Fin n)

/-- The image of a graph. -/
abbrev gm (G : SimpleGraph (Fin m)) : SimpleGraph (Fin n) := G.map e.toEmbedding

/-- The image of a vertex set. -/
abbrev sm (S : Finset (Fin m)) : Finset (Fin n) := S.map e.toEmbedding

variable {e}

lemma mem_sm {S : Finset (Fin m)} {a : Fin m} : e a ∈ sm e S ↔ a ∈ S := by
  simp [sm]

lemma mem_sm' {S : Finset (Fin m)} {z : Fin n} : z ∈ sm e S ↔ ∃ a ∈ S, e a = z := by
  simp [sm]

lemma gm_adj {G : SimpleGraph (Fin m)} {a c : Fin m} : (gm e G).Adj (e a) (e c) ↔ G.Adj a c := by
  simp only [gm, SimpleGraph.map_adj]
  constructor
  · rintro ⟨a', c', h, ha, hc⟩
    have ha' : a' = a := e.injective ha
    have hc' : c' = c := e.injective hc
    subst ha' hc'; exact h
  · intro h; exact ⟨a, c, h, rfl, rfl⟩

lemma gm_adj_range {G : SimpleGraph (Fin m)} {u v : Fin n} (h : (gm e G).Adj u v) :
    ∃ a c, G.Adj a c ∧ e a = u ∧ e c = v := by
  rw [gm, SimpleGraph.map_adj] at h
  simpa using h

lemma restr_gm (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) :
    restr (gm e G) (sm e S) = gm e (restr G S) := by
  ext u v
  constructor
  · intro h
    rw [restr, SimpleGraph.fromRel_adj] at h
    obtain ⟨huv, h | h⟩ := h
    · obtain ⟨⟨a, c, hac, rfl, rfl⟩, ha, hc⟩ := And.intro (gm_adj_range h.1) h.2
      refine gm_adj.2 ?_
      rw [restr, SimpleGraph.fromRel_adj]
      exact ⟨hac.ne, Or.inl ⟨hac, mem_sm.1 ha, mem_sm.1 hc⟩⟩
    · obtain ⟨⟨a, c, hac, rfl, rfl⟩, ha, hc⟩ := And.intro (gm_adj_range h.1) h.2
      refine gm_adj.2 ?_
      rw [restr, SimpleGraph.fromRel_adj]
      exact ⟨hac.ne.symm, Or.inr ⟨hac, mem_sm.1 ha, mem_sm.1 hc⟩⟩
  · intro h
    obtain ⟨a, c, hac, rfl, rfl⟩ := gm_adj_range h
    rw [restr, SimpleGraph.fromRel_adj] at hac
    rw [restr, SimpleGraph.fromRel_adj]
    refine ⟨fun h' => hac.1 (e.injective h'), ?_⟩
    rcases hac.2 with h | h
    · exact Or.inl ⟨gm_adj.2 h.1, mem_sm.2 h.2.1, mem_sm.2 h.2.2⟩
    · exact Or.inr ⟨gm_adj.2 h.1, mem_sm.2 h.2.1, mem_sm.2 h.2.2⟩

/-- A walk of the image graph from an image vertex stays in the image and lifts. -/
lemma reach_gm_lift {G : SimpleGraph (Fin m)} {u v : Fin n} (p : (gm e G).Walk u v) :
    ∀ a, e a = u → ∃ c, e c = v ∧ G.Reachable a c := by
  induction p with
  | nil => intro a ha; exact ⟨a, ha, SimpleGraph.Reachable.refl a⟩
  | cons h _ ih =>
    intro a ha
    subst ha
    obtain ⟨a', c', hac, ha', hc'⟩ := gm_adj_range h
    have := e.injective ha'; subst this
    obtain ⟨c, hc, hr⟩ := ih c' hc'
    exact ⟨c, hc, (SimpleGraph.Adj.reachable hac).trans hr⟩

lemma reach_gm {G : SimpleGraph (Fin m)} {a c : Fin m} :
    (gm e G).Reachable (e a) (e c) ↔ G.Reachable a c := by
  constructor
  · rintro ⟨p⟩
    obtain ⟨c', hc', hr⟩ := reach_gm_lift p a rfl
    have := e.injective hc'; subst this; exact hr
  · rintro ⟨p⟩
    exact ⟨p.map (SimpleGraph.Embedding.map e.toEmbedding G).toHom⟩

lemma reach_gm_range {G : SimpleGraph (Fin m)} {a : Fin m} {v : Fin n}
    (h : (gm e G).Reachable (e a) v) : ∃ c, e c = v := by
  obtain ⟨p⟩ := h
  obtain ⟨c, hc, -⟩ := reach_gm_lift p a rfl
  exact ⟨c, hc⟩

lemma comp_sm (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) (y : Fin m) :
    comp (gm e G) (sm e S) (e y) = sm e (comp G S y) := by
  have key : ∀ a c, (restr (gm e G) (sm e S)).Reachable (e a) (e c) ↔ (restr G S).Reachable a c := by
    intro a c; rw [restr_gm]; exact reach_gm
  unfold comp
  by_cases hy : y ∈ S
  · rw [if_pos (mem_sm.2 hy), if_pos hy]
    ext z
    simp only [Finset.mem_filter, mem_sm']
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hr⟩
      exact ⟨a, ⟨ha, (key y a).1 hr⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha.1, rfl⟩, (key y a).2 ha.2⟩
  · rw [if_neg (fun h => hy (mem_sm.1 h)), if_neg hy]; rfl

lemma erase_sm (S : Finset (Fin m)) (c : Fin m) : (sm e S).erase (e c) = sm e (S.erase c) := by
  ext z
  simp only [mem_erase, mem_sm']
  constructor
  · rintro ⟨hz, a, ha, rfl⟩
    exact ⟨a, ⟨fun h => hz (congrArg e h), ha⟩, rfl⟩
  · rintro ⟨a, ⟨hac, ha⟩, rfl⟩
    exact ⟨fun h => hac (e.injective h), a, ha, rfl⟩

lemma sm_inj {S S' : Finset (Fin m)} : sm e S = sm e S' ↔ S = S' :=
  Finset.map_inj

lemma sm_singleton (a : Fin m) : sm e {a} = {e a} := by simp [sm]

lemma card_sm (S : Finset (Fin m)) : (sm e S).card = S.card := Finset.card_map _

/-- Frames agreeing in masses along `e`. -/
def MassAg (F : Frame m) (F' : Frame n) : Prop := ∀ a, F'.mass (e a) = F.mass a

lemma massOf_sm {F : Frame m} {F' : Frame n} (h : MassAg (e := e) F F') (S : Finset (Fin m)) :
    F'.massOf (sm e S) = F.massOf S := by
  unfold Frame.massOf
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => h a

variable {F : Frame m} {F' : Frame n} {G : SimpleGraph (Fin m)}

lemma isCentroid_sm (h : MassAg (e := e) F F') (S : Finset (Fin m)) (c : Fin m) :
    IsCentroid F' (gm e G) (sm e S) (e c) ↔ IsCentroid F G S c := by
  unfold IsCentroid
  rw [mem_sm, erase_sm, massOf_sm h]
  constructor
  · rintro ⟨hc, H⟩
    refine ⟨hc, fun y hy => ?_⟩
    have := H (e y) (mem_sm.2 hy)
    rwa [comp_sm, massOf_sm h] at this
  · rintro ⟨hc, H⟩
    refine ⟨hc, fun z hz => ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_sm'.1 hz
    rw [comp_sm, massOf_sm h]
    exact H a ha

lemma isCentroid_sm_range {S : Finset (Fin m)} {z : Fin n}
    (hz : IsCentroid F' (gm e G) (sm e S) z) : ∃ c ∈ S, e c = z :=
  mem_sm'.1 hz.1

lemma isLC_sm (h : MassAg (e := e) F F') (S : Finset (Fin m)) (c : Fin m) :
    IsLC F' (gm e G) (sm e S) (e c) ↔ IsLC F G S c := by
  unfold IsLC
  rw [isCentroid_sm h]
  constructor
  · rintro ⟨hc, H⟩
    exact ⟨hc, fun c' hc' => e.le_iff_le.1 (H _ ((isCentroid_sm h S c').2 hc'))⟩
  · rintro ⟨hc, H⟩
    refine ⟨hc, fun z hz => ?_⟩
    obtain ⟨a, -, rfl⟩ := isCentroid_sm_range hz
    exact e.le_iff_le.2 (H a ((isCentroid_sm h S a).1 hz))

lemma isLC_sm_range {S : Finset (Fin m)} {z : Fin n}
    (hz : IsLC F' (gm e G) (sm e S) z) : ∃ c ∈ S, e c = z :=
  isCentroid_sm_range hz.1

lemma isSubtree_sm (S : Finset (Fin m)) : IsSubtree (gm e G) (sm e S) ↔ IsSubtree G S := by
  unfold IsSubtree
  rw [restr_gm]
  constructor
  · rintro ⟨⟨z, hz⟩, H⟩
    obtain ⟨a, ha, -⟩ := mem_sm'.1 hz
    exact ⟨⟨a, ha⟩, fun u hu v hv => reach_gm.1 (H _ (mem_sm.2 hu) _ (mem_sm.2 hv))⟩
  · rintro ⟨⟨a, ha⟩, H⟩
    refine ⟨⟨e a, mem_sm.2 ha⟩, fun u hu v hv => ?_⟩
    obtain ⟨a', ha', rfl⟩ := mem_sm'.1 hu
    obtain ⟨c', hc', rfl⟩ := mem_sm'.1 hv
    exact reach_gm.2 (H _ ha' _ hc')

lemma edges_card_sm (S : Finset (Fin m)) :
    ((sm e S ×ˢ sm e S).filter fun p => p.1 < p.2 ∧ (gm e G).Adj p.1 p.2).card =
      ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2).card := by
  symm
  refine Finset.card_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨mem_sm.2 hp.1.1, mem_sm.2 hp.1.2⟩, e.lt_iff_lt.2 hp.2.1, gm_adj.2 hp.2.2⟩
  · intro p _ p' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.injective h.1) (e.injective h.2)
  · intro q hq
    simp only [mem_filter, mem_product] at hq
    obtain ⟨a, ha, h1⟩ := mem_sm'.1 hq.1.1
    obtain ⟨c, hc, h2⟩ := mem_sm'.1 hq.1.2
    refine ⟨(a, c), ?_, ?_⟩
    · simp only [mem_filter, mem_product]
      rw [← h1, ← h2] at hq
      exact ⟨⟨ha, hc⟩, e.lt_iff_lt.1 hq.2.1, gm_adj.1 hq.2.2⟩
    · simp [h1, h2]

lemma isTreeOn_sm (S : Finset (Fin m)) : Asm.IsTreeOn (gm e G) (sm e S) ↔ Asm.IsTreeOn G S := by
  unfold Asm.IsTreeOn
  rw [isSubtree_sm, card_sm]
  have h := edges_card_sm (e := e) (G := G) S
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
  · convert h2 using 2; convert h.symm
  · convert h2 using 2; convert h

/-- Decomposition nodes correspond. -/
lemma decNode_sm (h : MassAg (e := e) F F') (S : Finset (Fin m)) {Y : Finset (Fin m)} {d : ℕ}
    (hY : Asm.DecNode F G S Y d) : Asm.DecNode F' (gm e G) (sm e S) (sm e Y) d := by
  induction hY with
  | root => exact Asm.DecNode.root
  | leaf _ h2 hlc ih =>
    rw [sm_singleton]
    exact Asm.DecNode.leaf ih (by rwa [card_sm]) ((isLC_sm h _ _).2 hlc)
  | sub _ h2 hlc hy ih =>
    rw [← comp_sm, ← erase_sm]
    exact Asm.DecNode.sub ih (by rwa [card_sm]) ((isLC_sm h _ _).2 hlc) (by rw [erase_sm]; exact mem_sm.2 hy)

lemma decNode_sm_inv (h : MassAg (e := e) F F') (S : Finset (Fin m)) {Z : Finset (Fin n)} {d : ℕ}
    (hZ : Asm.DecNode F' (gm e G) (sm e S) Z d) : ∃ Y, Z = sm e Y ∧ Asm.DecNode F G S Y d := by
  induction hZ with
  | root => exact ⟨S, rfl, Asm.DecNode.root⟩
  | leaf _ h2 hlc ih =>
    obtain ⟨Y, rfl, hY⟩ := ih
    obtain ⟨c, -, rfl⟩ := isLC_sm_range hlc
    refine ⟨{c}, (sm_singleton c).symm, Asm.DecNode.leaf hY (by rwa [card_sm] at h2) ((isLC_sm h _ _).1 hlc)⟩
  | sub _ h2 hlc hy ih =>
    obtain ⟨Y, rfl, hY⟩ := ih
    obtain ⟨c, -, rfl⟩ := isLC_sm_range hlc
    rw [erase_sm] at hy
    obtain ⟨y, hy', rfl⟩ := mem_sm'.1 hy
    refine ⟨comp G (Y.erase c) y, by rw [erase_sm, comp_sm], Asm.DecNode.sub hY (by rwa [card_sm] at h2)
      ((isLC_sm h _ _).1 hlc) hy'⟩

lemma decNode_sm_iff (h : MassAg (e := e) F F') (S Y : Finset (Fin m)) (d : ℕ) :
    Asm.DecNode F' (gm e G) (sm e S) (sm e Y) d ↔ Asm.DecNode F G S Y d := by
  refine ⟨fun hZ => ?_, decNode_sm h S⟩
  obtain ⟨Y', hY', hd⟩ := decNode_sm_inv h S hZ
  rw [sm_inj] at hY'
  rw [hY']; exact hd

/-- The frontier of the image is the image of the frontier. -/
lemma fr_sm (h : MassAg (e := e) F F') (S : Finset (Fin m)) (l0 : ℕ) :
    Asm.Fr F' (gm e G) l0 (sm e S) = (fun Y => sm e Y) '' Asm.Fr F G l0 S := by
  ext Z
  simp only [Asm.Fr, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro (hZ | ⟨d, hd, hZ, hc⟩)
    · obtain ⟨Y, rfl, hY⟩ := decNode_sm_inv h S hZ
      exact ⟨Y, Or.inl hY, rfl⟩
    · obtain ⟨Y, rfl, hY⟩ := decNode_sm_inv h S hZ
      exact ⟨Y, Or.inr ⟨d, hd, hY, by rwa [card_sm] at hc⟩, rfl⟩
  · rintro ⟨Y, (hY | ⟨d, hd, hY, hc⟩), rfl⟩
    · exact Or.inl (decNode_sm h S hY)
    · exact Or.inr ⟨d, hd, decNode_sm h S hY, by rwa [card_sm]⟩

end PaperII.Batch8.G.BijG.Tr

#print axioms PaperII.Batch8.G.BijG.Tr.fr_sm
#print axioms PaperII.Batch8.G.BijG.Tr.isTreeOn_sm
