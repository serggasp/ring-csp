import PaperII.Proofs.Enc8BijGMainO07

/-! `enc:bijection` (Part G), vertex part, onto: **the view of genuine records for an edge set
containing the copy edges.** `viewG_gen` and `view_ag` (`Enc8BijGMainS07`, `Enc8BijGMainS11`) use of
the spanning tree `T` only that it contains the copy edges; here they are restated under this
hypothesis (`viewG_gen'`, `view_ag'`), for the edge set read off the primary fields before it is
known to be a tree. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

variable (S' : Finset (Fin (CG b r).nV)) {rw : PV x C b → List Bool}

lemma inTF_edge' (hc : CodesOK T tc) (hT : ∀ e, (CG b r).IsCopy e → e ∈ T) (hg : GenW hb hr 𝔣 T tc S' rw)
    {a c : Fin (CG b r).nV} {e : Fin (CG b r).M1} (hn : NearE S' e)
    (he : s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) :
    inTF (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) (emb hb hr c) ↔ e ∈ T := by
  unfold inTF
  rw [isCopyF_edge S' hc hg hn he]
  by_cases hcp : (CG b r).IsCopy e
  · simp only [hcp, true_or, hT e hcp]
  · obtain ⟨s0, hf, -⟩ := fldF_edge S' hc hg hn he hcp
    simp only [hcp, false_or, hf, Option.some.injEq, exists_eq_left']
    simp [eiOf]

set_option maxHeartbeats 1600000 in
/-- **The view of genuine records.** -/
theorem viewG_gen' (hc : CodesOK T tc) (hT : ∀ e, (CG b r).IsCopy e → e ∈ T) (hg : GenW hb hr 𝔣 T tc S' rw) :
    ∃ vw, viewG (Tr.sm (embO hb hr) S') rw = some vw ∧
      (∀ z w, vw.gr.Adj z w → ∃ a c, emb hb hr a = z ∧ emb hb hr c = w) ∧
      (∀ a c, vw.gr.Adj (emb hb hr a) (emb hb hr c) ↔
        ∃ e, NearE S' e ∧ s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) ∧
      (∀ a c, vw.grT.Adj (emb hb hr a) (emb hb hr c) ↔
        ∃ e ∈ T, NearE S' e ∧ s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) ∧
      (∀ e, NearE S' e →
        vw.fr.prio s(emb hb hr ((CG b r).ends e).1, emb hb hr ((CG b r).ends e).2) = prioD hb hr 𝔣 e) ∧
      vw.fr.mass = pMass ∧
      (∀ a ∈ S', vw.fr.pins (emb hb hr a) = (frD hb hr 𝔣).pins a) ∧
      (∀ e a c, NearE S' e → s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2) →
        vw.code (emb hb hr a) (emb hb hr c) = (eiOf 𝔣 T tc e).code) := by
  set dd := ddG (Tr.sm (embO hb hr) S') rw with hdd
  refine ⟨vwOf dd, viewG_eq _ _ (ddG_all S' hc hg), ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro z w h
    rw [vwOf, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact adjF_range S' hc hg h
    · obtain ⟨a, c, h1, h2⟩ := adjF_range S' hc hg h
      exact ⟨c, a, h2, h1⟩
  · intro a c
    rw [vwOf, SimpleGraph.fromRel_adj, adjF_symm dd (emb hb hr c), or_self, adjF_emb S' hc hg]
    constructor
    · exact fun h => h.2
    · rintro ⟨e, hn, he⟩
      exact ⟨ne_of_edge he, e, hn, he⟩
  · intro a c
    rw [vwOf, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · obtain ⟨e, hn, he⟩ := (adjF_emb S' hc hg a c).1 h1
        exact ⟨e, (inTF_edge' S' hc hT hg hn he).1 h2, hn, he⟩
      · obtain ⟨e, hn, he⟩ := (adjF_emb S' hc hg c a).1 h1
        exact ⟨e, (inTF_edge' S' hc hT hg hn he).1 h2, hn, sym_swap he⟩
    · rintro ⟨e, heT, hn, he⟩
      exact ⟨ne_of_edge he, Or.inl ⟨(adjF_emb S' hc hg a c).2 ⟨e, hn, he⟩,
        (inTF_edge' S' hc hT hg hn he).2 heT⟩⟩
  · intro e hn
    show toLex (min (wtF dd _ _) (wtF dd _ _), min (rkF dd _ _) (rkF dd _ _)) = _
    rw [wtF_edge S' hc hg hn rfl, wtF_edge S' hc hg hn Sym2.eq_swap, rkF_edge S' hc hg hn rfl,
      rkF_edge S' hc hg hn Sym2.eq_swap, min_self, min_self]
    rfl
  · intro a ha
    show pinsF dd (emb hb hr a) = CopyData.pins 𝔣 a
    unfold pinsF
    rw [hdd, ddG_emb S' hc hg a, if_pos ha]
    simp only
    by_cases h0 : (a : ℕ) < (keyData x C).n
    · rw [if_pos ((pKind_emb_eq0 hb hr a).2 h0)]
      exact anchorPins_eq a h0
    · rw [if_neg (fun h => h0 ((pKind_emb_eq0 hb hr a).1 h)), fieldsAt_recD, if_neg (by simp [ESlot.kind])]
      have h0' : (CG b r).n ≤ (a : ℕ) := by have : (CG b r).n = (keyData x C).n := rfl; omega
      unfold CopyData.pins
      rw [dif_neg (by omega)]
      simp only [eiAt, CG.cedge, dif_pos h0', Option.map_some, Option.getD_some]
      have hi : 2 * (CG b r).nI ≤ 2 * (CG b r).nI + ((a : ℕ) - (CG b r).n) / 2 ∧
          2 * (CG b r).nI + ((a : ℕ) - (CG b r).n) / 2 < 3 * (CG b r).nI := by
        have := a.2; have := CopyData.nV_eq (CG b r); omega
      unfold eiOf pinBit
      simp only [dif_pos hi, Fin.coe_cast, headSide_emb]
      have e1 : 2 * (CG b r).nI + ((a : ℕ) - (CG b r).n) / 2 - 2 * (CG b r).nI = ((a : ℕ) - (CG b r).n) / 2 := by
        omega
      have hn : (CG b r).n = (keyData x C).n := rfl
      simp only [e1, hn]
      by_cases hp : ((a : ℕ) - (keyData x C).n) % 2 = 0
      · simp [hp, h0']
      · have hp1 : ((a : ℕ) - (keyData x C).n) % 2 = 1 := by omega
        simp [hp, hp1, h0', show (keyData x C).n ≤ (a : ℕ) by omega]
  · intro e a c hn he
    show (fldF dd _ _).bind _ = _
    by_cases hcp : (CG b r).IsCopy e
    · rw [fldF_copy S' hc hg he hcp]
      simp [eiOf, hT e hcp]
    · obtain ⟨s0, hf, -⟩ := fldF_edge S' hc hg hn he hcp
      rw [hf]
      by_cases heT : e ∈ T <;> simp [eiOf, heT]

variable {S'}

theorem view_ag' (hc : CodesOK T tc) (hT : ∀ e, (CG b r).IsCopy e → e ∈ T)
    {S' : Finset (Fin (CG b r).nV)} {rw : PV x C b → List Bool} (hg : GenW hb hr 𝔣 T tc S' rw) :
    ∃ vw, viewG (Tr.sm (embO hb hr) S') rw = some vw ∧ ViewAg (hb := hb) (hr := hr) (𝔣 := 𝔣) (T := T) S' vw := by
  obtain ⟨vw, hvw, hrng, hgr, hgrT, hpr, hm, hpins, -⟩ := viewG_gen' S' hc hT hg
  have hv' := viewG_eq _ _ (ddG_all S' hc hg)
  rw [hvw] at hv'
  have hle : vw.grT ≤ vw.gr := by rw [Option.some_inj.1 hv']; exact grT_le_gr _
  have adjT : ∀ a ∈ S', ∀ c, vw.grT.Adj (emb hb hr a) (emb hb hr c) ↔ ((CG b r).gr T).Adj a c := by
    intro a ha c
    rw [hgrT, Enc8CopyGraph.CG.gr_adj]
    constructor
    · rintro ⟨e, he, -, h⟩; exact ⟨e, he, h.symm⟩
    · rintro ⟨e, he, h⟩
      refine ⟨e, he, ?_, h.symm⟩
      rcases sym2_cases h.symm with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl (h1 ▸ ha)
      · exact Or.inr (h1 ▸ ha)
  refine ⟨vw, hvw, ⟨fun z w h => hrng z w (hle h), adjT, ?_, ?_, hm, hpins⟩⟩
  · ext u v
    rw [CentroidsProof.restr_adj]
    constructor
    · rintro ⟨h, hu, hv⟩
      obtain ⟨a, ha, rfl⟩ := Tr.mem_sm'.1 hu
      obtain ⟨c, hc', rfl⟩ := Tr.mem_sm'.1 hv
      have := (adjT a ha c).1 h
      exact Tr.gm_adj.2 ((CentroidsProof.restr_adj _ _ _ _).2 ⟨this, ha, hc'⟩)
    · intro h
      obtain ⟨a, c, h', rfl, rfl⟩ := Tr.gm_adj_range h
      obtain ⟨h1, ha, hc'⟩ := (CentroidsProof.restr_adj _ _ _ _).1 h'
      exact ⟨(adjT a ha c).2 h1, Tr.mem_sm.2 ha, Tr.mem_sm.2 hc'⟩
  · intro a ha c h
    obtain ⟨e, he, hs⟩ := (Enc8CopyGraph.CG.gr_adj _ _ _).1 h
    have hn : NearE S' e := by
      rcases sym2_cases hs with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Or.inl (h1 ▸ ha)
      · exact Or.inr (h2 ▸ ha)
    have hpe := hpr e hn
    have hsm : s(emb hb hr a, emb hb hr c) =
        s(emb hb hr ((CG b r).ends e).1, emb hb hr ((CG b r).ends e).2) := by
      rcases sym2_cases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
    rw [hsm, hpe, ← hs, frD_prio_ends]


/-- The edge set read off primary fields contains the copy edges. -/
lemma copy_TOf (pr : Fin (CG b r).nV → PrimG x C) {e : Fin (CG b r).M1} (h : (CG b r).IsCopy e) :
    e ∈ TOf hb hr pr := by
  unfold TOf; simp [h]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.viewG_gen'
#print axioms PaperII.Batch8.G.BijG.view_ag'
