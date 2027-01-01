import PaperII.Proofs.Enc7TreeII3

/-! `enc:tree-part` (ii), existence: the computed fields of `(𝔣, T)` pass (C7). -/

namespace PaperII.Batch7.Proofs.TreePart

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch6.Expo PaperII.Batch6.Asm PaperII.Batch6.CentroidsProof
open PaperII.Batch6.ExpoBase

open Classical

variable {x : RedInput} {C : ℕ} {X : Expo.Cand (nV x)} {pr : Fin (nV x) → Prim x C}

namespace Hyp2

variable (H : Hyp2 X pr)
include H

lemma out_piece {v : Fin (nV x)} (hh : v ∈ X.hosts) :
    (cpOf X pr v).out v = pieceOf (frame (primData pr).1) (gr x (primData pr).2.1) (Be x) v := by
  rw [H.out_eq, ← (H.asm_facts.2.1 v).1]
  exact (H.asm_facts.2.1 v).2 ((H.hosts_iff v).1 hh)

lemma cuts_eq : X.cuts = (extData (frame (primData pr).1) (gr x (primData pr).2.1) (Be x)
    (D x C)).cuts := by
  conv_lhs => rw [H.hXeq]
  rfl

lemma comps_eq : X.comps = (extData (frame (primData pr).1) (gr x (primData pr).2.1) (Be x)
    (D x C)).comps := by
  conv_lhs => rw [H.hXeq]
  rfl

set_option maxHeartbeats 2000000 in
/-- (C7) for the computed fields of `(𝔣, T)`. -/
theorem check7 (v : Fin (nV x)) :
    let c := cpOf X pr v
    v ∈ X.hosts → ∃ vw, view (C := C) (c.out v) c.recs = some vw ∧
    let P := c.out v
    let G := grS P vw.2.1
    let Fr := frame vw.1
    let Tm := termsAt X v
    P.card = X.hmass v ∧ (X.exposed v = true → P = {v}) ∧
    (∀ a ∈ P, ∀ b ∈ P, G.Reachable a b) ∧
    (∀ a b : Fin (nV x),
      (∃ e ∈ vw.2.1, (ends x e = (a, b) ∨ ends x e = (b, a)) ∧ a ∈ P ∧ b ∉ P) ↔
        ∃ cr ∈ X.cuts, (cr.u = a ∧ cr.v = b ∧ cr.hu = v) ∨ (cr.u = b ∧ cr.v = a ∧ cr.hv = v)) ∧
    (∀ e ∈ vw.2.1, ∀ cr ∈ X.cuts, ∀ a b : Fin (nV x), (ends x e = (a, b) ∨ ends x e = (b, a)) →
      a ∈ P → b ∉ P → ((cr.u = a ∧ cr.v = b ∧ cr.hu = v) ∨ (cr.u = b ∧ cr.v = a ∧ cr.hv = v)) →
      cr.prio = prio vw.1 e) ∧
    compTreeLoc Fr G P Tm v = X.comps.filter (fun cr => cr.host = v) ∧
    (∀ t ∈ Tm, ∀ j ∈ Finset.Icc 1 (D x C),
      Expo.status Fr (Expo.comp (Expo.Tgt Fr G j) P t) j = X.status t j) ∧
    (∀ j ∈ Finset.Icc 1 (D x C), ∀ y ∈ P, Expo.comp (Expo.Tgt Fr G j) P y ∩ Tm = ∅ →
      Expo.status Fr (Expo.comp (Expo.Tgt Fr G j) P y) j ≠ .conflict) ∧
    (c.Fv : ℕ) = FlocLoc (C := C) Fr G P Tm ∧
    ∀ y ∈ P, ∀ e ∈ edgesAt x y, ∀ cd, vw.2.2 e = some cd → e ∉ vw.2.1 →
      cd.1.check (wν x) (nameW x (nuLoc X Fr G P Tm (.prio (prio vw.1 e)) y)) := by
  intro c hh
  set F := frame (primData pr).1 with hF
  set T := gr x (primData pr).2.1 with hT
  set P0 := pieceOf F T (Be x) v with hP0
  have hH : H0 F T := H.h0
  have hag := H.agree
  have hPo : c.out v = P0 := H.out_piece hh
  have hrecs : ∀ y ∈ P0, c.recs y = trueRec pr y := by
    intro y hy
    rw [← hPo, H.out_eq] at hy
    exact H.recs_S v y hy
  obtain ⟨vw, hvw, hA, hrestr, hmem, hcode⟩ := view_true_agree H.hP P0 c.recs hrecs
  have hr : restr (grS P0 vw.2.1) P0 = restr T P0 := by
    unfold grS; rw [restr_restr _ subset_rfl, hrestr]
  have hG := grS_le P0 vw.2.1
  have hTm : termsAt X v = terminalsOf F T (Be x) P0 := termsAt_eq hH hag hh
  have hhost : hostOf F T (Be x) v = v := by
    have := hh; rw [hag.1] at this; exact (Exposure2.hosts_mem hH _).1 this
  obtain ⟨hPpiece, hvP⟩ := pieceOf_spec hH (Be x) v
  obtain ⟨-, -, -, -, hA4, hA4'⟩ := H.asm_facts.1
  have hout : (cAD pr).out v = P0 := by rw [← H.out_cAD]; exact hPo
  obtain ⟨hm, hex, hreach, hcut⟩ := hA4 v hh
  rw [hout, massOf_frame] at hm
  rw [hout] at hex hreach hcut
  have hcut' := hA4' v hh
  simp only [hout] at hcut'
  refine ⟨vw, by rw [hPo]; exact hvw, ?_⟩
  simp only [hPo, hTm]
  refine ⟨hm, hex, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    have := hreach a ha b hb
    rw [← hr] at this
    exact this.mono (restr_le _ _)
  · intro a b
    constructor
    · rintro ⟨e, he, hab, ha, hb⟩
      have hn : Near P0 e := by
        unfold Near; rcases hab with h1 | h1 <;> rw [h1] <;> simp [ha]
      have hadj : T.Adj a b := by
        rw [hT, gr_adj_iff]
        exact ⟨fun h => hb (h ▸ ha), e, (hmem e hn).1 he, hab⟩
      obtain ⟨cr, hcr, -, hm'⟩ := (hcut a b).1 ⟨hadj, ha, hb⟩
      exact ⟨cr, hcr, hm'⟩
    · rintro ⟨cr, hcr, hm'⟩
      have key : T.Adj a b ∧ a ∈ P0 ∧ b ∉ P0 := by
        rcases hm' with ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩
        · obtain ⟨h1, h2, h4, -⟩ := (hcut' cr hcr).1 h3
          exact ⟨h1, h2, h4⟩
        · obtain ⟨h1, h2, h4, -⟩ := (hcut' cr hcr).2 h3
          exact ⟨h1.symm, h2, h4⟩
      obtain ⟨hadj, ha, hb⟩ := key
      rw [hT, gr_adj_iff] at hadj
      obtain ⟨-, e, he, hab⟩ := hadj
      have hn : Near P0 e := by
        unfold Near; rcases hab with h1 | h1 <;> rw [h1] <;> simp [ha]
      exact ⟨e, (hmem e hn).2 he, hab, ha, hb⟩
  · intro e he cr hcr a b hab ha hb hm'
    have hn : Near P0 e := by
      unfold Near; rcases hab with h1 | h1 <;> rw [h1] <;> simp [ha]
    rw [prio_congr hA hn, ← frame_prio_ends (primData pr).1 hab]
    rcases hm' with ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩
    · exact ((hcut' cr hcr).1 h3).2.2.2
    · rw [((hcut' cr hcr).2 h3).2.2.2, Sym2.eq_swap]
  · rw [compTreeLoc_congr hr (fun u hu w _ huw => frame_prio_congr hA (hG huw) (Or.inl hu)) v,
      H.comps_eq]
    exact compTreeLoc_eq_ext hH (Be x) (D x C) hhost
  · intro t ht j hj
    rw [compTgt_congr hA hG hr j t, statusP hA (comp_subset _ _ _) j]
    have htP : t ∈ P0 := (Finset.mem_filter.1 ht).1
    have hterm : IsTerminal F T (Be x) t := (Finset.mem_filter.1 ht).2
    have htE : t ∈ (extData F T (Be x) (D x C)).terms := (Exposure6.extData_terms hH _ t).2 hterm
    have hXs : X.status t j = (extData F T (Be x) (D x C)).status t j := by
      rw [H.hXeq]
      simp only [Xof, normC]
      rw [if_pos ⟨htE, (Finset.mem_Icc.1 hj)⟩]
    rw [hXs, Exposure6.extData_status hH _ hterm hj]
    unfold termStatus
    rw [pieceOf_eq hH hPpiece htP]
  · intro j hj y hy hY
    rw [compTgt_congr hA hG hr j y] at hY ⊢
    rw [statusP hA (comp_subset _ _ _) j]
    have hVI := Exposure6.encExposureVI (nV x) F T (D x C) (Be x) (frameHyp _ H.tree) Be_pos'
    have hall : ∀ j ∈ Finset.Icc 1 (D x C), ∀ w,
        status F (gcomp (Tgt F T j) w) j ≠ .conflict := by
      intro j hj w
      have := H.hPin j hj (gcomp (gr x (gt (primData pr).1 (primData pr).2.1 j)) w)
        (Finset.mem_image.2 ⟨w, Finset.mem_univ _, rfl⟩)
      rwa [gr_gt_eq] at this
    exact (hVI.2.1.1 hall).1 j hj P0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPpiece⟩) _
      (Finset.mem_image.2 ⟨y, hy, rfl⟩) hY
  · rw [H.Fv_eq v, if_pos hh, flocLoc_congr hA hG hr]
    rfl
  · intro y hy e he cd hcd heT
    have hn : Near P0 e := by
      unfold Near; rcases mem_edgesAt_iff.1 he with h1 | h1 <;> rw [h1] <;> simp [hy]
    rw [hcode e] at hcd
    by_cases hc : ¬ IsCopy x e ∧ Near P0 e
    · rw [if_pos hc] at hcd
      have heT' : e ∉ (primData pr).2.1 := fun h' => heT ((hmem e hn).2 h')
      obtain ⟨k1, k2⟩ := H.hcodes e heT' cd hcd
      rw [nuLoc_congr X hA hG hr, prio_congr hA hn,
        nuLoc_eq_nu hH H.cuts_eq H.comps_eq hPpiece hy]
      rcases mem_edgesAt_iff.1 he with h1 | h1
      · rw [← h1]; exact k1
      · rw [← h1]; exact k2
    · rw [if_neg hc] at hcd
      cases hcd

end Hyp2

end PaperII.Batch7.Proofs.TreePart
