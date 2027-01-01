import PaperII.Proofs.Enc8BijGMainV07

/-! `enc:bijection` (Part G), vertex part: **the bounded format along an order embedding.** The
conditions of `BoundedFmtG` make sense on any `Fin n` (`BFmt`); they are invariant under `cmap` and
under the normal form `normC`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG.Tr

open Finset PaperII.Batch6 PaperII.Batch6.Expo

open Classical

noncomputable section

/-- The conditions of `BoundedFmtG` on `Fin n`, for `B_e` and a mass bound `mt`. -/
def BFmt {n : ℕ} (Be mt : ℕ) (X : Expo.Cand n) : Prop :=
  X.hosts.card * Be ≤ 8 * mt + Be ∧
  X.cuts.card + 1 = X.hosts.card ∧
  (∀ cr ∈ X.cuts, cr.u < cr.v) ∧
  (∀ cr ∈ X.comps, cr.host ∈ X.hosts ∧ cr.u < cr.v) ∧
  (∀ cr ∈ X.comps, ∀ cr' ∈ X.comps, cr.host = cr'.host → cr.u = cr'.u → cr.v = cr'.v → cr = cr') ∧
  ∀ h ∈ X.hosts,
    let Tm := termsAtN X h
    let E := X.comps.filter fun cr => cr.host = h
    let V := Tm ∪ E.image Expo.CompRec.u ∪ E.image Expo.CompRec.v
    (Tm = ∅ → E = ∅) ∧
    (Tm.Nonempty → Asm.IsTreeOn (SimpleGraph.fromRel fun a c => ∃ cr ∈ E, cr.u = a ∧ cr.v = c) V ∧
      V.card ≤ 2 * Tm.card - 1)

lemma boundedFmtG_iff {x : PaperII.Batch5.Enc.RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}
    (X : Expo.Cand (nPV x C b)) : BoundedFmtG X ↔ BFmt (params x).Be (mTot (keyData x C) (params x)) X :=
  Iff.rfl

variable {m n : ℕ} {e : Fin m ↪o Fin n} (X : Expo.Cand m)

lemma termsAtN_cmap (h : Fin m) : termsAtN (cmap e X) (e h) = sm e (termsAtN X h) := by
  ext z
  simp only [termsAtN, mem_union, mem_image, mem_filter, mem_cuts_cmap, mem_sm']
  constructor
  · rintro (⟨c, ⟨⟨c', hc', rfl⟩, hh⟩, rfl⟩ | ⟨c, ⟨⟨c', hc', rfl⟩, hh⟩, rfl⟩)
    · exact ⟨c'.u, Or.inl ⟨c', ⟨hc', e.injective hh⟩, rfl⟩, rfl⟩
    · exact ⟨c'.v, Or.inr ⟨c', ⟨hc', e.injective hh⟩, rfl⟩, rfl⟩
  · rintro ⟨a, (⟨c', ⟨hc', hh⟩, rfl⟩ | ⟨c', ⟨hc', hh⟩, rfl⟩), rfl⟩
    · exact Or.inl ⟨_, ⟨⟨c', hc', rfl⟩, by simp [cutMap, hh]⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨⟨c', hc', rfl⟩, by simp [cutMap, hh]⟩, rfl⟩

lemma compsAt_cmap (h : Fin m) :
    (cmap e X).comps.filter (fun cr => cr.host = e h) =
      (X.comps.filter fun cr => cr.host = h).map ⟨compMap e, compMap_inj e⟩ := by
  ext c
  simp only [mem_filter, mem_map, mem_comps_cmap, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨c', hc', rfl⟩, hh⟩
    exact ⟨c', ⟨hc', e.injective hh⟩, rfl⟩
  · rintro ⟨c', ⟨hc', hh⟩, rfl⟩
    exact ⟨⟨c', hc', rfl⟩, by simp [compMap, hh]⟩

lemma compGraph_cmap (E : Finset (Expo.CompRec m)) :
    (SimpleGraph.fromRel fun a c => ∃ cr ∈ E.map ⟨compMap e, compMap_inj e⟩, cr.u = a ∧ cr.v = c) =
      gm e (SimpleGraph.fromRel fun a c => ∃ cr ∈ E, cr.u = a ∧ cr.v = c) := by
  ext u v
  simp only [SimpleGraph.fromRel_adj, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨huv, (⟨c, ⟨c', hc', rfl⟩, rfl, rfl⟩ | ⟨c, ⟨c', hc', rfl⟩, rfl, rfl⟩)⟩
    · refine gm_adj.2 ?_
      simp only [SimpleGraph.fromRel_adj]
      exact ⟨fun h => huv (by simp [compMap, h]), Or.inl ⟨c', hc', rfl, rfl⟩⟩
    · refine gm_adj.2 ?_
      simp only [SimpleGraph.fromRel_adj]
      exact ⟨fun h => huv (by simp [compMap, h]), Or.inr ⟨c', hc', rfl, rfl⟩⟩
  · intro h
    obtain ⟨a, c, hac, rfl, rfl⟩ := gm_adj_range h
    simp only [SimpleGraph.fromRel_adj] at hac
    refine ⟨fun h' => hac.1 (e.injective h'), ?_⟩
    rcases hac.2 with ⟨c', hc', h1, h2⟩ | ⟨c', hc', h1, h2⟩
    · exact Or.inl ⟨compMap e c', ⟨c', hc', rfl⟩, by simp [compMap, h1], by simp [compMap, h2]⟩
    · exact Or.inr ⟨compMap e c', ⟨c', hc', rfl⟩, by simp [compMap, h1], by simp [compMap, h2]⟩

lemma image_u_map (E : Finset (Expo.CompRec m)) :
    (E.map ⟨compMap e, compMap_inj e⟩).image CompRec.u = sm e (E.image CompRec.u) := by
  ext z; simp [compMap, mem_sm']

lemma image_v_map (E : Finset (Expo.CompRec m)) :
    (E.map ⟨compMap e, compMap_inj e⟩).image CompRec.v = sm e (E.image CompRec.v) := by
  ext z; simp [compMap, mem_sm']

lemma union_sm (A B : Finset (Fin m)) : sm e A ∪ sm e B = sm e (A ∪ B) := by
  rw [sm, sm, sm, Finset.map_union]

/-- **The bounded format is invariant under `cmap`.** -/
theorem bfmt_cmap (Be mt : ℕ) : BFmt Be mt (cmap e X) ↔ BFmt Be mt X := by
  unfold BFmt
  rw [cmap_hosts, card_sm, card_cuts_cmap]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · constructor
    · intro H c hc
      exact e.lt_iff_lt.1 (H (cutMap e c) ((mem_cuts_cmap X).2 ⟨c, hc, rfl⟩))
    · intro H c hc
      obtain ⟨c', hc', rfl⟩ := (mem_cuts_cmap X).1 hc
      exact e.lt_iff_lt.2 (H c' hc')
  · constructor
    · intro H c hc
      have := H (compMap e c) ((mem_comps_cmap X).2 ⟨c, hc, rfl⟩)
      exact ⟨mem_sm.1 this.1, e.lt_iff_lt.1 this.2⟩
    · intro H c hc
      obtain ⟨c', hc', rfl⟩ := (mem_comps_cmap X).1 hc
      exact ⟨mem_sm.2 (H c' hc').1, e.lt_iff_lt.2 (H c' hc').2⟩
  · constructor
    · intro H c hc c' hc' h1 h2 h3
      exact compMap_inj e (H _ ((mem_comps_cmap X).2 ⟨c, hc, rfl⟩) _ ((mem_comps_cmap X).2 ⟨c', hc', rfl⟩)
        (by simp [compMap, h1]) (by simp [compMap, h2]) (by simp [compMap, h3]))
    · intro H c hc c' hc' h1 h2 h3
      obtain ⟨d, hd, rfl⟩ := (mem_comps_cmap X).1 hc
      obtain ⟨d', hd', rfl⟩ := (mem_comps_cmap X).1 hc'
      simp only [compMap, EmbeddingLike.apply_eq_iff_eq] at h1 h2 h3
      rw [H d hd d' hd' h1 h2 h3]
  · have key : ∀ h : Fin m,
        ((termsAtN (cmap e X) (e h) = ∅ → (cmap e X).comps.filter (fun cr => cr.host = e h) = ∅) ↔
          (termsAtN X h = ∅ → X.comps.filter (fun cr => cr.host = h) = ∅)) ∧
        (((termsAtN (cmap e X) (e h)).Nonempty →
          Asm.IsTreeOn (SimpleGraph.fromRel fun a c =>
            ∃ cr ∈ (cmap e X).comps.filter (fun cr => cr.host = e h), cr.u = a ∧ cr.v = c)
            (termsAtN (cmap e X) (e h) ∪ ((cmap e X).comps.filter (fun cr => cr.host = e h)).image CompRec.u ∪
              ((cmap e X).comps.filter (fun cr => cr.host = e h)).image CompRec.v) ∧
          (termsAtN (cmap e X) (e h) ∪ ((cmap e X).comps.filter (fun cr => cr.host = e h)).image CompRec.u ∪
              ((cmap e X).comps.filter (fun cr => cr.host = e h)).image CompRec.v).card ≤
            2 * (termsAtN (cmap e X) (e h)).card - 1) ↔
        ((termsAtN X h).Nonempty →
          Asm.IsTreeOn (SimpleGraph.fromRel fun a c =>
            ∃ cr ∈ X.comps.filter (fun cr => cr.host = h), cr.u = a ∧ cr.v = c)
            (termsAtN X h ∪ (X.comps.filter (fun cr => cr.host = h)).image CompRec.u ∪
              (X.comps.filter (fun cr => cr.host = h)).image CompRec.v) ∧
          (termsAtN X h ∪ (X.comps.filter (fun cr => cr.host = h)).image CompRec.u ∪
              (X.comps.filter (fun cr => cr.host = h)).image CompRec.v).card ≤
            2 * (termsAtN X h).card - 1)) := by
      intro h
      rw [termsAtN_cmap, compsAt_cmap, compGraph_cmap, image_u_map, image_v_map, union_sm, union_sm,
        isTreeOn_sm, card_sm, card_sm]
      refine ⟨?_, ?_⟩
      · constructor
        · intro H h0
          have := H (by rw [h0]; rfl)
          rwa [Finset.map_eq_empty] at this
        · intro H h0
          rw [H (by rwa [sm, Finset.map_eq_empty] at h0)]; rfl
      · constructor
        · intro H hne; exact H (by rw [sm, Finset.map_nonempty]; exact hne)
        · intro H hne; exact H (by rwa [sm, Finset.map_nonempty] at hne)
    constructor
    · intro H h hh
      have := H (e h) (mem_sm.2 hh)
      exact ⟨(key h).1.1 this.1, (key h).2.1 this.2⟩
    · intro H z hz
      obtain ⟨h, hh, rfl⟩ := mem_sm'.1 hz
      have := H h hh
      exact ⟨(key h).1.2 this.1, (key h).2.2 this.2⟩

/-- The bounded format is invariant under the normal form. -/
lemma bfmt_normC (Be mt D : ℕ) (Y : Expo.Cand n) : BFmt Be mt (Batch7.PF.normC D Y) ↔ BFmt Be mt Y := Iff.rfl

end

end PaperII.Batch8.G.BijG.Tr

#print axioms PaperII.Batch8.G.BijG.Tr.bfmt_cmap
