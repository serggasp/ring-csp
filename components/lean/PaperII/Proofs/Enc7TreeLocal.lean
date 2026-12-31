import PaperII.Proofs.Enc7TreeRec
import PaperII.Proofs.Enc6AsmTree

/-! Locality (towards `enc:tree-part`): the local computations of the checks (C6), (C7) on a set
`S` depend only on the graph restricted to `S` and on the masses, priorities and pins inside `S`;
and the fields, edges and priorities read from true records agree with those of `(𝔣, T)` near
`S`. -/

namespace PaperII.Batch7.Proofs.TreePart

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch6.Expo PaperII.Batch6.Asm PaperII.Batch6.CentroidsProof

open Classical

section General

variable {n : ℕ}

lemma restr_restr (G : SimpleGraph (Fin n)) {S X : Finset (Fin n)} (h : X ⊆ S) :
    restr (restr G S) X = restr G X := by
  ext u v
  simp only [restr_adj]
  constructor
  · rintro ⟨⟨a, -, -⟩, b, c⟩; exact ⟨a, b, c⟩
  · rintro ⟨a, b, c⟩; exact ⟨⟨a, h b, h c⟩, b, c⟩

lemma restr_congr_sub {G G' : SimpleGraph (Fin n)} {S X : Finset (Fin n)}
    (h : restr G S = restr G' S) (hX : X ⊆ S) : restr G X = restr G' X := by
  rw [← restr_restr G hX, h, restr_restr G' hX]

lemma comp_congr {G G' : SimpleGraph (Fin n)} {S X : Finset (Fin n)}
    (h : restr G S = restr G' S) (hX : X ⊆ S) (y : Fin n) : comp G X y = comp G' X y := by
  unfold comp; rw [restr_congr_sub h hX]

lemma massOf_congr {F F' : Frame n} (hm : F.mass = F'.mass) (X : Finset (Fin n)) :
    F.massOf X = F'.massOf X := by
  unfold Frame.massOf; rw [hm]

lemma isCentroid_congr {F F' : Frame n} {T T' : SimpleGraph (Fin n)} {S X : Finset (Fin n)}
    (hm : F.mass = F'.mass) (h : restr T S = restr T' S) (hX : X ⊆ S) (c : Fin n) :
    IsCentroid F T X c ↔ IsCentroid F' T' X c := by
  unfold IsCentroid
  simp only [massOf_congr hm]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨a, fun y hy => ?_⟩
    rw [← comp_congr h ((Finset.erase_subset _ _).trans hX)]
    exact b y hy
  · rintro ⟨a, b⟩
    refine ⟨a, fun y hy => ?_⟩
    rw [comp_congr h ((Finset.erase_subset _ _).trans hX)]
    exact b y hy

lemma isLC_congr {F F' : Frame n} {T T' : SimpleGraph (Fin n)} {S X : Finset (Fin n)}
    (hm : F.mass = F'.mass) (h : restr T S = restr T' S) (hX : X ⊆ S) (c : Fin n) :
    IsLC F T X c ↔ IsLC F' T' X c := by
  unfold IsLC
  simp only [isCentroid_congr hm h hX]

lemma decNode_congr {F F' : Frame n} {T T' : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hm : F.mass = F'.mass) (h : restr T S = restr T' S) {Y : Finset (Fin n)} {d : ℕ} :
    DecNode F T S Y d → DecNode F' T' S Y d := by
  intro hd
  induction hd with
  | root => exact DecNode.root
  | leaf hd h2 hc ih =>
    exact DecNode.leaf ih h2 ((isLC_congr hm h (AsmTree.dec_sub hd) _).1 hc)
  | sub hd h2 hc hy ih =>
    rw [comp_congr h ((Finset.erase_subset _ _).trans (AsmTree.dec_sub hd))]
    exact DecNode.sub ih h2 ((isLC_congr hm h (AsmTree.dec_sub hd) _).1 hc) hy

lemma fr_congr {F F' : Frame n} {T T' : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hm : F.mass = F'.mass) (h : restr T S = restr T' S) (ℓ0 : ℕ) :
    Fr F T ℓ0 S = Fr F' T' ℓ0 S := by
  ext Y
  unfold Fr
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro (a | ⟨d, hd, a, b⟩)
    · exact Or.inl (decNode_congr hm h a)
    · exact Or.inr ⟨d, hd, decNode_congr hm h a, b⟩
  · rintro (a | ⟨d, hd, a, b⟩)
    · exact Or.inl (decNode_congr hm.symm h.symm a)
    · exact Or.inr ⟨d, hd, decNode_congr hm.symm h.symm a, b⟩

lemma reach_congr {T T' : SimpleGraph (Fin n)} {S : Finset (Fin n)} (h : restr T S = restr T' S)
    (a b : Fin n) : (restr T S).Reachable a b ↔ (restr T' S).Reachable a b := by rw [h]

lemma isTreeOn_congr {T T' : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (h : restr T S = restr T' S) : IsTreeOn T S ↔ IsTreeOn T' S := by
  have hadj : ∀ p ∈ S ×ˢ S, (T.Adj p.1 p.2 ↔ T'.Adj p.1 p.2) := by
    intro p hp
    rw [Finset.mem_product] at hp
    have := congrArg (fun G => G.Adj p.1 p.2) h
    simp only [restr_adj, hp.1, hp.2, and_true, eq_iff_iff] at this
    exact this
  unfold IsTreeOn IsSubtree
  rw [h, Finset.filter_congr (fun p hp => by rw [hadj p hp])]

/-- Two graphs agreeing inside `S`, with frames agreeing on the priorities of the edges inside
`S`, have the same subgraphs above a cutoff inside `S`. -/
lemma restr_above_congr {F F' : Frame n} {G G' : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (h : restr G S = restr G' S)
    (hp : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → F.prio s(u, v) = F'.prio s(u, v)) (θ : Cutoff) :
    restr (Expo.above F G θ) S = restr (Expo.above F' G' θ) S := by
  have hadj : ∀ u ∈ S, ∀ v ∈ S, (G.Adj u v ↔ G'.Adj u v) := by
    intro u hu v hv
    have := congrArg (fun G => G.Adj u v) h
    simp only [restr_adj, hu, hv, and_true, eq_iff_iff] at this
    exact this
  ext u v
  simp only [restr_adj, Expo.above, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨⟨hne, ⟨a, b⟩ | ⟨a, b⟩⟩, hu, hv⟩
    · exact ⟨⟨hne, Or.inl ⟨(hadj u hu v hv).1 a, hp u hu v hv a ▸ b⟩⟩, hu, hv⟩
    · exact ⟨⟨hne, Or.inr ⟨(hadj v hv u hu).1 a, hp v hv u hu a ▸ b⟩⟩, hu, hv⟩
  · rintro ⟨⟨hne, ⟨a, b⟩ | ⟨a, b⟩⟩, hu, hv⟩
    · refine ⟨⟨hne, Or.inl ⟨(hadj u hu v hv).2 a, ?_⟩⟩, hu, hv⟩
      rw [hp u hu v hv ((hadj u hu v hv).2 a)]; exact b
    · refine ⟨⟨hne, Or.inr ⟨(hadj v hv u hu).2 a, ?_⟩⟩, hu, hv⟩
      rw [hp v hv u hu ((hadj v hv u hu).2 a)]; exact b

lemma status_congr {F F' : Frame n} {X : Finset (Fin n)} (hp : ∀ v ∈ X, F.pins v = F'.pins v)
    (j : ℕ) : status F X j = status F' X j := by
  unfold status
  congr 2
  · apply propext; exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, hp v hv ▸ h⟩,
      fun ⟨v, hv, h⟩ => ⟨v, hv, (hp v hv).symm ▸ h⟩⟩
  · apply propext; exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, hp v hv ▸ h⟩,
      fun ⟨v, hv, h⟩ => ⟨v, hv, (hp v hv).symm ▸ h⟩⟩

end General

section PartF

variable {x : RedInput} {C : ℕ}

/-- Fields agree near `S`: on the items whose item edge has an end in `S`, and on the anchors in
`S`. -/
def FAgree (S : Finset (Fin (nV x))) (𝔣 𝔣' : Fields x C) : Prop :=
  (∀ i, Near S (itemE i) → 𝔣.j i = 𝔣'.j i ∧ 𝔣.b i = 𝔣'.b i) ∧
  (∀ v, anchor x v ∈ S → 𝔣.bdm v = 𝔣'.bdm v ∧ 𝔣.bdp v = 𝔣'.bdp v)

lemma gr_adj_iff (T : Finset (Fin (M1 x))) (u v : Fin (nV x)) :
    (gr x T).Adj u v ↔ u ≠ v ∧ ∃ e ∈ T, ends x e = (u, v) ∨ ends x e = (v, u) := by
  unfold gr
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, ⟨e, he, h1⟩ | ⟨e, he, h1⟩⟩
    · exact ⟨h, e, he, Or.inl h1⟩
    · exact ⟨h, e, he, Or.inr h1⟩
  · rintro ⟨h, e, he, h1 | h1⟩
    · exact ⟨h, Or.inl ⟨e, he, h1⟩⟩
    · exact ⟨h, Or.inr ⟨e, he, h1⟩⟩

lemma restr_gr_congr {T T' : Finset (Fin (M1 x))} {S : Finset (Fin (nV x))}
    (h : ∀ e, (ends x e).1 ∈ S → (ends x e).2 ∈ S → (e ∈ T ↔ e ∈ T')) :
    restr (gr x T) S = restr (gr x T') S := by
  ext u v
  simp only [restr_adj, gr_adj_iff]
  constructor
  · rintro ⟨⟨hne, e, he, h1⟩, hu, hv⟩
    refine ⟨⟨hne, e, ?_, h1⟩, hu, hv⟩
    have := h e
    rcases h1 with h1 | h1 <;> rw [h1] at this <;> simp only at this
    · exact (this hu hv).1 he
    · exact (this hv hu).1 he
  · rintro ⟨⟨hne, e, he, h1⟩, hu, hv⟩
    refine ⟨⟨hne, e, ?_, h1⟩, hu, hv⟩
    have := h e
    rcases h1 with h1 | h1 <;> rw [h1] at this <;> simp only at this
    · exact (this hu hv).2 he
    · exact (this hv hu).2 he

lemma eid_ends (e : Fin (M1 x)) : eid x s((ends x e).1, (ends x e).2) = some e := by
  unfold eid
  have hex : ∃ e', s((ends x e').1, (ends x e').2) = s((ends x e).1, (ends x e).2) := ⟨e, rfl⟩
  rw [dif_pos hex]
  exact congrArg some (ends_inj x hex.choose_spec)

lemma item_of_itemOf (e : Fin (M1 x)) (h : 2 * nI x ≤ e ∧ (e : ℕ) < 3 * nI x) :
    itemE (itemOf x e h) = e := by
  unfold itemE itemOf; ext; simp; omega

lemma weight_congr {𝔣 𝔣' : Fields x C} {e : Fin (M1 x)}
    (h : ∀ i, itemE i = e → 𝔣.j i = 𝔣'.j i) : weight 𝔣 e = weight 𝔣' e := by
  unfold weight
  split_ifs with h1 h2
  · rfl
  · rw [h _ (item_of_itemOf e ⟨by omega, h2⟩)]
  · rfl

lemma prio_congr {S : Finset (Fin (nV x))} {𝔣 𝔣' : Fields x C} (hA : FAgree S 𝔣 𝔣')
    {e : Fin (M1 x)} (hn : Near S e) : prio 𝔣 e = prio 𝔣' e := by
  unfold prio
  rw [weight_congr (fun i hi => (hA.1 i (hi ▸ hn)).1)]

lemma frame_prio_congr {S : Finset (Fin (nV x))} {𝔣 𝔣' : Fields x C} (hA : FAgree S 𝔣 𝔣')
    {u v : Fin (nV x)} (huv : (Γ x).Adj u v) (hu : u ∈ S ∨ v ∈ S) :
    (frame 𝔣).prio s(u, v) = (frame 𝔣').prio s(u, v) := by
  obtain ⟨-, e, he⟩ := (Γ_adj x u v).1 huv
  have hz : s(u, v) = s((ends x e).1, (ends x e).2) := by
    rcases he with he | he <;> rw [he]; exact Sym2.eq_swap
  have hn : Near S e := by
    unfold Near; rcases he with he | he <;> rw [he] <;> simp only <;> tauto
  simp only [frame, hz, eid_ends, Option.map_some, Option.getD_some]
  exact prio_congr hA hn

lemma port_of_ge (y : Fin (nV x)) (h : ¬ (y : ℕ) < n x) :
    ∃ i : Fin (nI x), (i : ℕ) = (y - n x) / 2 ∧ ∃ s, port x i s = y := by
  have := y.2
  have := nV_eq x
  refine ⟨⟨(y - n x) / 2, by omega⟩, rfl, decide ((y - n x) % 2 = 1), ?_⟩
  ext
  simp only [port]
  split_ifs with hs <;> simp at hs <;> omega

lemma pins_congr {S : Finset (Fin (nV x))} {𝔣 𝔣' : Fields x C} (hA : FAgree S 𝔣 𝔣')
    {y : Fin (nV x)} (hy : y ∈ S) : (frame 𝔣).pins y = (frame 𝔣').pins y := by
  simp only [frame]
  unfold pins
  by_cases h : (y : ℕ) < n x
  · rw [dif_pos h, dif_pos h]
    have ha : anchor x ⟨y, h⟩ = y := by ext; simp [anchor]
    obtain ⟨b1, b2⟩ := hA.2 ⟨y, h⟩ (by rw [ha]; exact hy)
    simp only [b1, b2]
  · rw [dif_neg h, dif_neg h]
    obtain ⟨i, hi, s, hs⟩ := port_of_ge y h
    have hn : Near S (itemE i) := by
      unfold Near
      rw [(ends_itemE i).1, (ends_itemE i).2]
      cases s
      · left; rw [hs]; exact hy
      · right; rw [hs]; exact hy
    obtain ⟨j1, j2⟩ := hA.1 i hn
    have hi' : (⟨(y - n x) / 2, by have := y.2; have := nV_eq x; omega⟩ : Fin (nI x)) = i :=
      Fin.ext hi.symm
    simp only [hi', j1, j2]

/-- The fields and the tree read from true records agree with `(𝔣, T)` inside `S`. -/
lemma view_true_agree {pr : Fin (nV x) → Prim x C} (hpr : ∀ v, PrimShape v (pr v))
    (S : Finset (Fin (nV x))) (recs : Fin (nV x) → List Bool)
    (hrecs : ∀ y ∈ S, recs y = trueRec pr y) :
    ∃ vw, view (C := C) S recs = some vw ∧ FAgree S vw.1 (primData pr).1 ∧
      restr (gr x vw.2.1) S = restr (gr x (primData pr).2.1) S ∧
      (∀ e, Near S e → (e ∈ vw.2.1 ↔ e ∈ (primData pr).2.1)) ∧
      (∀ e, vw.2.2 e = if ¬ IsCopy x e ∧ Near S e then (pr (ends x e).1).own.code else none) := by
  obtain ⟨vw, h0, h1, -, h3, h4, h5⟩ := view_true (C := C) hpr S recs hrecs
  exact ⟨vw, h0, ⟨h4, h5⟩, restr_gr_congr (fun e a _ => h1 e (Or.inl a)), h1, h3⟩

end PartF

end PaperII.Batch7.Proofs.TreePart
