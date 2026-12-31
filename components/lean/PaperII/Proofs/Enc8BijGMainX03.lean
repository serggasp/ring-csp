import PaperII.Proofs.Enc8BijGMainX02

/-! `enc:bijection` (Part G), vertex part: **`𝔛(𝔣, T) ∈ candSetG`.** The candidate `XN` (the
exterior data of `T` for the frame `frD 𝔣`, transported to `V^pot(𝔟)` and in normal form) is the
candidate of a raw candidate (priorities of weight at most `D + 1` and rank in `V^pot(𝔟)`, host
masses at most `max{B_e, 4^h}`) and is of bounded format (`bfmt_extData`, total mass at most
`m_tot`). This is Part F's `xof_mem_candSet` (`rawXof`, `boundedFmt_xof`) for Part G; no tree
clause hypothesis is needed (it is proved in `treeClause_ext`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

/-! ### Raw candidates over `V^pot(𝔟)` -/

variable (x C b) in
/-- A priority of the format of `RawCandG`: weight at most `D + 1`, rank in `V^pot(𝔟)`. -/
def PrioOKG (p : Expo.Prio) : Prop := (ofLex p).1 ≤ DG x C + 1 ∧ (ofLex p).2 < nPV x C b

/-- The raw record of a cut edge. -/
def rawCutG (cr : Expo.CutRec (nPV x C b)) (h : PrioOKG x C b cr.prio) :
    Fin (DG x C + 2) × Fin (nPV x C b) × PV x C b × PV x C b × PV x C b × PV x C b :=
  (⟨(ofLex cr.prio).1, by have := h.1; omega⟩, ⟨(ofLex cr.prio).2, h.2⟩, cr.u, cr.v, cr.hu, cr.hv)

/-- The raw record of a compressed edge. -/
def rawCompG (cr : Expo.CompRec (nPV x C b)) (h : PrioOKG x C b cr.label) :
    PV x C b × PV x C b × PV x C b × Fin (DG x C + 2) × Fin (nPV x C b) :=
  (cr.host, cr.u, cr.v, ⟨(ofLex cr.label).1, by have := h.1; omega⟩, ⟨(ofLex cr.label).2, h.2⟩)

/-- The raw candidate of a candidate with priorities and host masses of the format. -/
def rawOf (Y : Expo.Cand (nPV x C b)) (hcut : ∀ cr ∈ Y.cuts, PrioOKG x C b cr.prio)
    (hcomp : ∀ cr ∈ Y.comps, PrioOKG x C b cr.label)
    (hmass : ∀ h ∈ Y.hosts, Y.hmass h ≤ massB x) : RawCandG x C b :=
  (Y.hosts, fun h => ⟨if h ∈ Y.hosts then Y.hmass h else 0, by
      split_ifs with hh
      · exact Nat.lt_succ_of_le (hmass h hh)
      · exact Nat.succ_pos _⟩,
    Y.exposed,
    Y.cuts.attach.image (fun c => rawCutG c.1 (hcut c.1 c.2)),
    Y.comps.attach.image (fun c => rawCompG c.1 (hcomp c.1 c.2)),
    fun t j => Batch7.Proofs.Bij.st4inv (Y.status t ((j : ℕ) + 1)))

/-- **A candidate with priorities and host masses of the format is, in normal form, the candidate
of a raw candidate.** -/
theorem toCandG_rawOf (Y : Expo.Cand (nPV x C b)) (hcut : ∀ cr ∈ Y.cuts, PrioOKG x C b cr.prio)
    (hcomp : ∀ cr ∈ Y.comps, PrioOKG x C b cr.label)
    (hmass : ∀ h ∈ Y.hosts, Y.hmass h ≤ massB x) :
    toCandG (rawOf Y hcut hcomp hmass) = Batch7.PF.normC (DG x C) Y := by
  have hcuts : (toCandG (rawOf Y hcut hcomp hmass)).cuts = Y.cuts := by
    simp only [toCandG, rawOf, Finset.image_image]
    conv_rhs => rw [← Finset.attach_image_val (s := Y.cuts)]
    refine Finset.image_congr fun c _ => ?_
    simp [rawCutG]
  refine Batch7.Proofs.TreePart.cand_ext rfl ?_ ?_ hcuts ?_ ?_
  · funext h
    simp only [toCandG, rawOf, Batch7.PF.normC]
    by_cases hh : h ∈ Y.hosts <;> simp [hh]
  · funext h
    simp only [toCandG, rawOf, Batch7.PF.normC]
    by_cases hh : h ∈ Y.hosts <;> simp [hh]
  · simp only [toCandG, rawOf, Finset.image_image, Batch7.PF.normC]
    conv_rhs => rw [← Finset.attach_image_val (s := Y.comps)]
    refine Finset.image_congr fun c _ => ?_
    simp [rawCompG]
  · funext t j
    have hterms : (toCandG (rawOf Y hcut hcomp hmass)).terms = Y.terms := by
      unfold Expo.Cand.terms; rw [hcuts]
    have hs : (toCandG (rawOf Y hcut hcomp hmass)).status t j =
        if h : t ∈ (toCandG (rawOf Y hcut hcomp hmass)).terms ∧ 1 ≤ j ∧ j ≤ DG x C then
          Batch7.PF.st4 ((rawOf Y hcut hcomp hmass).2.2.2.2.2 t ⟨j - 1, by omega⟩) else .none := rfl
    rw [hs]
    simp only [Batch7.PF.normC]
    by_cases h1 : t ∈ Y.terms ∧ 1 ≤ j ∧ j ≤ DG x C
    · have h1' : t ∈ (toCandG (rawOf Y hcut hcomp hmass)).terms ∧ 1 ≤ j ∧ j ≤ DG x C := by
        rw [hterms]; exact h1
      rw [dif_pos h1', if_pos h1]
      simp only [rawOf]
      rw [Batch7.Proofs.Bij.st4_st4inv, Nat.sub_add_cancel h1.2.1]
    · have h1' : ¬ (t ∈ (toCandG (rawOf Y hcut hcomp hmass)).terms ∧ 1 ≤ j ∧ j ≤ DG x C) := by
        rw [hterms]; exact h1
      rw [dif_neg h1', if_neg h1]

/-! ### The priorities and host masses of `𝔛(𝔣, T)` -/

open Expo in
lemma compEdge_label_edge {n : ℕ} {F : Frame n} {G : SimpleGraph (Fin n)} {Be : ℕ}
    {P : Finset (Fin n)} {u v : Fin n} {ℓ : Prio} (h : CompEdge F G Be P u v ℓ) :
    ∃ a c, G.Adj a c ∧ ℓ = F.prio s(a, c) := by
  obtain ⟨-, -, p, -, -, -, hmin⟩ := h
  have hm := Batch7.Proofs.Bij.min?_mem' hmin
  obtain ⟨z, hz, hzl⟩ := List.mem_map.1 hm
  rw [← hzl]
  induction z using Sym2.ind with
  | _ a c =>
    have hadj := p.adj_of_mem_edges hz
    rw [CentroidsProof.restr_adj] at hadj
    exact ⟨a, c, hadj.1, rfl⟩

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

lemma prioOK_frD (𝔣 : (CG b r).Fields) {T : Finset (Fin (CG b r).M1)} {a c : Fin (CG b r).nV}
    (h : ((CG b r).gr T).Adj a c) : PrioOKG x C b ((frD hb hr 𝔣).prio s(a, c)) := by
  have hz : s(a, c) ∈ (CG.Gam (CG b r)).edgeSet := CG.gr_le_gam _ T h
  obtain ⟨e, he⟩ := gam_edge hz
  rw [he, frD_prio_ends]
  simp only [PrioOKG, prioD, ofLex_toLex]
  refine ⟨?_, (emb hb hr (reprE e)).2⟩
  rw [DG_eq (b := b) (r := r)]
  exact weight_le 𝔣 e

lemma cuts_ok (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1)) :
    ∀ cr ∈ (XG hb hr 𝔣 T).cuts, PrioOKG x C b cr.prio := by
  intro cr hcr
  obtain ⟨c', hc', rfl⟩ := (Tr.mem_cuts_cmap _).1 hcr
  simp only [extD, Expo.extData, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hc'
  obtain ⟨⟨u, v⟩, ⟨-, hc, -⟩, rfl⟩ := hc'
  exact prioOK_frD hb hr 𝔣 hc

lemma comps_ok (𝔣 : (CG b r).Fields) {T : Finset (Fin (CG b r).M1)} (hT : T ∈ CopyData.STC (CG b r)) :
    ∀ cr ∈ (XG hb hr 𝔣 T).comps, PrioOKG x C b cr.label := by
  intro cr hcr
  obtain ⟨c', hc', rfl⟩ := (Tr.mem_comps_cmap _).1 hcr
  have hh := Tr.h0_of_hyp (frD_hyp hb hr 𝔣 (stc_tree hT))
  obtain ⟨u, v, ℓ, -, hℓ, rfl⟩ := (Tr.mem_comps_ext hh).1 hc'
  obtain ⟨a, c, hac, hl⟩ := compEdge_label_edge hℓ
  show PrioOKG x C b ℓ
  rw [hl]
  exact prioOK_frD hb hr 𝔣 hac

lemma hmass_ok (𝔣 : (CG b r).Fields) {T : Finset (Fin (CG b r).M1)} (hT : T ∈ CopyData.STC (CG b r)) :
    ∀ h ∈ (XG hb hr 𝔣 T).hosts, (XG hb hr 𝔣 T).hmass h ≤ massB x := by
  intro h hh
  obtain ⟨a, -, rfl⟩ := Tr.mem_sm'.1 hh
  have hhyp := frD_hyp hb hr 𝔣 (stc_tree hT)
  have h0 := Tr.h0_of_hyp hhyp
  have e1 : (XG hb hr 𝔣 T).hmass (embO hb hr a) = (extD hb hr 𝔣 T).hmass a := by
    unfold XG; exact Tr.cmap_hmass _ a
  rw [e1]
  unfold extD
  simp only [Expo.extData]
  rcases (ExpoBase.pieceOf_spec h0 (params x).Be a).1 with hs | ⟨S, c, -, -, -, hP⟩
  · exact hs.2.trans (le_max_left _ _)
  · rw [hP]
    unfold Expo.Frame.massOf
    rw [Finset.sum_singleton]
    exact (frame_mass_le 𝔣 c).trans (le_max_right _ _)

/-- **`𝔛(𝔣, T) ∈ candSetG`**: for a spanning tree `T` of `Γ(𝔟,𝔯)` (`T ∈ STC`), the candidate
`XN 𝔣 T` over `V^pot(𝔟)` is a candidate of bounded format of the enumerated format. -/
theorem XN_mem_candSetG (𝔣 : (CG b r).Fields) {T : Finset (Fin (CG b r).M1)}
    (hT : T ∈ CopyData.STC (CG b r)) : XN hb hr 𝔣 T ∈ candSetG x C b := by
  unfold candSetG
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨rawOf (XG hb hr 𝔣 T) (cuts_ok hb hr 𝔣 T) (comps_ok hb hr 𝔣 hT) (hmass_ok hb hr 𝔣 hT),
    Finset.mem_univ _, toCandG_rawOf _ _ _ _⟩, ?_⟩
  rw [Tr.boundedFmtG_iff, XN, Tr.bfmt_normC, XG, Tr.bfmt_cmap]
  exact Tr.bfmt_extData (frD_hyp hb hr 𝔣 (stc_tree hT)) (Be_pos' x) (massOf_frame_le hr 𝔣)

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.XN_mem_candSetG
