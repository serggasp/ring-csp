import PaperII.Proofs.Enc8BijGMainV08
import PaperII.Proofs.Enc7BijTreeAll

/-! `enc:bijection` (Part G), vertex part: **the exterior data of a frame is of bounded format**
(`BFmt`), on any `Fin n`, for a frame meeting `Frame.Hyp`, `B_e ≥ 1` and total mass at most `mt`.
This is the argument of Part F (`boundedFmt_xof`, `treeAll`) without the normal form. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PaperII.Batch8.G.BijG.Tr

open Finset PaperII.Batch6 PaperII.Batch6.Expo PaperII.Batch6.ExpoBase PaperII.Batch6.ExpoSteiner
open PaperII.Batch7.Proofs.Bij

open Classical

noncomputable section

variable {n : ℕ} {F : Frame n} {G : SimpleGraph (Fin n)} {Be D : ℕ}

lemma h0_of_hyp (hF : F.Hyp G D) : H0 F G := ⟨hF.1, hF.2.2.1⟩

lemma mem_comps_ext (hh : H0 F G) {cr : Expo.CompRec n} :
    cr ∈ (extData F G Be D).comps ↔ ∃ u v ℓ, u < v ∧
      CompEdge F G Be (pieceOf F G Be u) u v ℓ ∧
      cr = ⟨hostOf F G Be u, u, v, ℓ⟩ := by
  simp only [extData, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨huv, ℓ, hℓ⟩, rfl⟩
    exact ⟨u, v, ℓ, huv, hℓ, by rw [Exposure6.compLabel_spec hh hℓ]⟩
  · rintro ⟨u, v, ℓ, huv, hℓ, rfl⟩
    exact ⟨(u, v), ⟨huv, ℓ, hℓ⟩, by rw [Exposure6.compLabel_spec hh hℓ]⟩

lemma termsAtN_ext (hh : H0 F G) {h : Fin n} (hhost : h ∈ (extData F G Be D).hosts) :
    termsAtN (extData F G Be D) h = terminalsOf F G Be (pieceOf F G Be h) := by
  have hhost' : hostOf F G Be h = h := (Exposure2.hosts_mem hh D).1 hhost
  have hmemP : ∀ t, t ∈ pieceOf F G Be h ↔ hostOf F G Be t = h := by
    intro t
    constructor
    · exact Exposure2.hostOf_of_mem hh hhost'
    · intro ht
      rw [← ht, Exposure2.pieceOf_hostOf hh t]
      exact (pieceOf_spec hh _ t).2
  ext t
  simp only [termsAtN, extData, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, terminalsOf, hmemP]
  constructor
  · rintro (⟨cr, ⟨⟨p, ⟨hp1, hp2⟩, rfl⟩, hcr⟩, rfl⟩ | ⟨cr, ⟨⟨p, ⟨hp1, hp2⟩, rfl⟩, hcr⟩, rfl⟩)
    · exact ⟨hcr, p.2, hp2⟩
    · exact ⟨hcr, p.1, Exposure6.isCut_symm hp2⟩
  · rintro ⟨hht, u, hu⟩
    rcases lt_or_gt_of_ne hu.1.ne with hlt | hlt
    · exact Or.inl ⟨_, ⟨⟨(t, u), ⟨hlt, hu⟩, rfl⟩, hht⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨⟨(u, t), ⟨hlt, Exposure6.isCut_symm hu⟩, rfl⟩, hht⟩, rfl⟩

/-- The compressed tree at a host with a terminal is a tree (as `treeAll`). -/
lemma treeClause_ext (hF : F.Hyp G D) {h : Fin n} (hhost : h ∈ (extData F G Be D).hosts)
    (hne : (termsAtN (extData F G Be D) h).Nonempty) :
    Asm.IsTreeOn (SimpleGraph.fromRel fun a c =>
        ∃ cr ∈ (extData F G Be D).comps.filter (fun cr => cr.host = h), cr.u = a ∧ cr.v = c)
      (termsAtN (extData F G Be D) h ∪
        ((extData F G Be D).comps.filter fun cr => cr.host = h).image Expo.CompRec.u ∪
        ((extData F G Be D).comps.filter fun cr => cr.host = h).image Expo.CompRec.v) := by
  have hh : H0 F G := h0_of_hyp hF
  have hTm := termsAtN_ext hh hhost
  set P := pieceOf F G Be h with hPdef
  have hPpiece : IsPiece F G Be P := (pieceOf_spec hh Be h).1
  have hhost' : hostOf F G Be h = h := (Exposure2.hosts_mem hh D).1 hhost
  set E := (extData F G Be D).comps.filter fun cr => cr.host = h with hEdef
  have hrec : ∀ cr ∈ E, CompEdge F G Be P cr.u cr.v cr.label := by
    intro cr hcr
    rw [Finset.mem_filter] at hcr
    obtain ⟨u, v, ℓ, -, hℓ, rfl⟩ := (mem_comps_ext hh).1 hcr.1
    have hhu : hostOf F G Be u = h := hcr.2
    have hPu : pieceOf F G Be u = P := by
      rw [← Exposure2.pieceOf_hostOf hh u, hhu]
    rw [hPu] at hℓ
    exact hℓ
  have hrec' : ∀ u v ℓ, u < v → CompEdge F G Be P u v ℓ →
      (⟨h, u, v, ℓ⟩ : Expo.CompRec n) ∈ E := by
    intro u v ℓ huv hℓ
    have huP : u ∈ P := Exposure6.compEdge_mem hℓ
    have hPu : pieceOf F G Be u = P := pieceOf_eq hh hPpiece huP
    have hhu : hostOf F G Be u = h := Exposure2.hostOf_of_mem hh hhost' huP
    rw [Finset.mem_filter]
    refine ⟨(mem_comps_ext hh).2 ⟨u, v, ℓ, huv, by rw [hPu]; exact hℓ, by rw [hhu]⟩, rfl⟩
  have hG : (SimpleGraph.fromRel fun a b => ∃ cr ∈ E, cr.u = a ∧ cr.v = b) =
      CT.Gcv F G Be P := by
    ext a b
    rw [CT.gcv_adj, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, ⟨cr, hcr, rfl, rfl⟩ | ⟨cr, hcr, rfl, rfl⟩⟩
      · exact ⟨_, hrec cr hcr⟩
      · exact ⟨_, Exposure6.compEdge_symm (hrec cr hcr)⟩
    · rintro ⟨ℓ, hℓ⟩
      refine ⟨Exposure6.compEdge_ne hℓ, ?_⟩
      rcases lt_or_gt_of_ne (Exposure6.compEdge_ne hℓ) with hlt | hlt
      · exact Or.inl ⟨_, hrec' a b ℓ hlt hℓ, rfl, rfl⟩
      · exact Or.inr ⟨_, hrec' b a ℓ hlt (Exposure6.compEdge_symm hℓ), rfl, rfl⟩
  have hne' : (terminalsOf F G Be P).Nonempty := by rw [← hTm]; exact hne
  have htree := CT.gcv_tree hh hF.2.1 hPpiece hne'
  have hV : termsAtN (extData F G Be D) h ∪ E.image Expo.CompRec.u ∪ E.image Expo.CompRec.v =
      compVerts F G Be P := by
    apply Finset.Subset.antisymm
    · intro y hy
      simp only [Finset.mem_union, Finset.mem_image] at hy
      rcases hy with (hy | ⟨cr, hcr, rfl⟩) | ⟨cr, hcr, rfl⟩
      · rw [hTm] at hy
        exact Finset.mem_union_left _ hy
      · exact (hrec cr hcr).1
      · exact (hrec cr hcr).2.1
    · intro u hu
      by_cases hut : u ∈ terminalsOf F G Be P
      · rw [← hTm] at hut
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hut)
      · obtain ⟨t, ht⟩ := hne'
        have htc : t ∈ compVerts F G Be P := Finset.mem_union_left _ ht
        have hut' : u ≠ t := fun he => hut (he ▸ ht)
        obtain ⟨w⟩ := htree.1.2 u hu t htc
        cases w with
        | nil => exact absurd rfl hut'
        | cons hadj _ =>
          have hadj' := ((CentroidsProof.restr_adj _ _ _ _).1 hadj).1
          rw [← hG, SimpleGraph.fromRel_adj] at hadj'
          rcases hadj'.2 with ⟨cr, hcr, h1, -⟩ | ⟨cr, hcr, -, h2⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨cr, hcr, h1⟩))
          · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨cr, hcr, h2⟩)
  show Asm.IsTreeOn (SimpleGraph.fromRel fun a b => ∃ cr ∈ E, cr.u = a ∧ cr.v = b)
    (termsAtN (extData F G Be D) h ∪ E.image Expo.CompRec.u ∪ E.image Expo.CompRec.v)
  rw [hG, hV]
  exact htree

/-- **The exterior data is of bounded format** (as `boundedFmt_xof`), for total mass at most
`mt`. -/
theorem bfmt_extData (hF : F.Hyp G D) (hBe : 1 ≤ Be) {mt : ℕ} (hmt : F.massOf univ ≤ mt) :
    BFmt Be mt (extData F G Be D) := by
  have hh : H0 F G := h0_of_hyp hF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := Exposure1.encExposureI
    obtain ⟨h1, h2, -⟩ := hK n F G D Be 1 hF hBe le_rfl
    rw [Exposure2.hosts_card hh D]
    have hsplit : (pieces F G Be).card ≤
        ((pieces F G Be).filter (ExposedPiece F G Be)).card +
          ((pieces F G Be).filter (SmallPiece F G Be)).card := by
      rw [← Finset.card_filter_add_card_filter_not (p := ExposedPiece F G Be)]
      refine Nat.add_le_add_left (Finset.card_le_card fun Q hQ => ?_) _
      simp only [Finset.mem_filter, pieces, Finset.mem_univ, true_and] at hQ ⊢
      rcases hQ.1 with hs | he
      · exact ⟨Or.inl hs, hs⟩
      · exact absurd he hQ.2
    have := Nat.mul_le_mul_left Be hsplit
    rw [Nat.mul_add] at this
    rw [Nat.mul_comm]
    have h1' : Be * ((pieces F G Be).filter (ExposedPiece F G Be)).card ≤ 2 * mt := h1.trans (by omega)
    have h2' : Be * ((pieces F G Be).filter (SmallPiece F G Be)).card ≤ 6 * mt + Be :=
      h2.trans (by omega)
    omega
  · obtain ⟨h1, -, -⟩ := Exposure2.encExposureII n F G D Be hF hBe
    exact h1.2.2.2
  · intro cr hcr
    simp only [extData, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hcr
    obtain ⟨⟨u, v⟩, ⟨huv, -⟩, rfl⟩ := hcr
    exact huv
  · intro cr hcr
    obtain ⟨u, v, ℓ, huv, -, rfl⟩ := (mem_comps_ext hh).1 hcr
    refine ⟨?_, huv⟩
    rw [Exposure2.hosts_mem hh]
    exact Exposure2.hostOf_hostOf hh u
  · intro cr hcr cr' hcr' h1 h2 h3
    obtain ⟨u, v, ℓ, -, hℓ, rfl⟩ := (mem_comps_ext hh).1 hcr
    obtain ⟨u', v', ℓ', -, hℓ', rfl⟩ := (mem_comps_ext hh).1 hcr'
    simp only at h2 h3
    subst h2 h3
    rw [Exposure6.compEdge_label hh hℓ hℓ']
  · intro h hhost
    have hTm := termsAtN_ext hh hhost
    set P := pieceOf F G Be h
    have hPpiece : IsPiece F G Be P := (pieceOf_spec hh Be h).1
    have hE : ∀ cr ∈ (extData F G Be D).comps.filter (fun cr => cr.host = h),
        cr.u ∈ compVerts F G Be P ∧ cr.v ∈ compVerts F G Be P := by
      intro cr hcr
      rw [Finset.mem_filter] at hcr
      obtain ⟨u, v, ℓ, -, hℓ, rfl⟩ := (mem_comps_ext hh).1 hcr.1
      have hhu : hostOf F G Be u = h := hcr.2
      have hPu : pieceOf F G Be u = P := by
        rw [← Exposure2.pieceOf_hostOf hh u, hhu]
      rw [hPu] at hℓ
      exact ⟨hℓ.1, hℓ.2.1⟩
    have hV : termsAtN (extData F G Be D) h ∪ ((extData F G Be D).comps.filter
        fun cr => cr.host = h).image Expo.CompRec.u ∪ ((extData F G Be D).comps.filter
        fun cr => cr.host = h).image Expo.CompRec.v ⊆ compVerts F G Be P := by
      intro y hy
      simp only [Finset.mem_union, Finset.mem_image] at hy
      rcases hy with (hy | ⟨cr, hcr, rfl⟩) | ⟨cr, hcr, rfl⟩
      · rw [hTm] at hy
        unfold compVerts; exact Finset.mem_union_left _ hy
      · exact (hE cr hcr).1
      · exact (hE cr hcr).2
    refine ⟨fun h0 => ?_, fun hne => ⟨treeClause_ext hF hhost hne, ?_⟩⟩
    · rw [hTm] at h0
      have hcv := ExpoSteiner.compVerts_empty (F := F) (T := G) (Be := Be) h0
      rw [Finset.eq_empty_iff_forall_notMem]
      intro cr hcr
      have := (hE cr hcr).1
      rw [hcv] at this
      exact Finset.notMem_empty _ this
    · have hne' : (terminalsOf F G Be P).Nonempty := by rw [← hTm]; exact hne
      have hcard := ExpoSteiner.compVerts_card hh hF.2.1 hPpiece hne'
      have := Finset.card_le_card hV
      rw [hTm]
      rw [hTm] at this
      omega

end

end PaperII.Batch8.G.BijG.Tr

#print axioms PaperII.Batch8.G.BijG.Tr.bfmt_extData
