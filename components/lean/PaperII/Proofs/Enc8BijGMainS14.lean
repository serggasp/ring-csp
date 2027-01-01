import PaperII.Proofs.Enc8BijGMainS12
import PaperII.Proofs.Enc8BijGMainS13

/-! `enc:bijection` (Part G), vertex part: **(C7) at a host, the compressed tree and the statuses.**
With the view of the genuine records on `out_z` (the image of the piece `Π` of the host), the local
compressed tree of `out_z` is the set of compressed edges of `XN 𝔣 T` hosted by `z` (`compTreeLocN`
transported along the embedding, `compTreeLocN_gm`, and computed on `Π`, `compTreeLocN_eq_ext`); the
statuses of the components of the terminals are those listed by `XN 𝔣 T` (`extData_status`); and
for pin-consistent `(𝔣, T)` no component without terminal is in conflict (`enc:exposure` (vi)). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch6.Expo Enc8PotEmbed Enc8CopyGraph
open PaperII.Batch6.CentroidsProof

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

lemma XN_comps : (XN hb hr 𝔣 T).comps = (XG hb hr 𝔣 T).comps := rfl

lemma XN_status_term (hT : T ∈ CopyData.STC (CG b r)) {a : Fin (CG b r).nV}
    (ha : IsTerminal (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be a) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (DG x C)) :
    (XN hb hr 𝔣 T).status (emb hb hr a) j =
      termStatus (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be a j := by
  have hD : DG x C = (CG b r).D := DG_eq
  have hj' : j ∈ Finset.Icc 1 (CG b r).D := hD ▸ hj
  have hterm : embO hb hr a ∈ (XG hb hr 𝔣 T).terms := by
    unfold XG
    rw [Tr.terms_cmap, Tr.mem_sm]
    exact (Exposure6.extData_terms (h0_frD hb hr 𝔣 hT) _ a).2 ha
  have h1 : (XN hb hr 𝔣 T).status (emb hb hr a) j = (XG hb hr 𝔣 T).status (embO hb hr a) j := by
    show (Batch7.PF.normC (DG x C) (XG hb hr 𝔣 T)).status (embO hb hr a) j = _
    simp only [Batch7.PF.normC]
    rw [if_pos ⟨hterm, (Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2⟩]
  rw [h1]
  unfold XG
  rw [Tr.cmap_status]
  unfold extD
  exact Exposure6.extData_status (h0_frD hb hr 𝔣 hT) _ ha hj'

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1600000 in
/-- **(C7) at a host, compressed tree and statuses.** -/
theorem c7c_vpD (hT : T ∈ CopyData.STC (CG b r)) (hpcons : CopyData.PinCons 𝔣 T)
    (y : Fin (CG b r).nV) (hz : emb hb hr y ∈ (XN hb hr 𝔣 T).hosts) {vw : ViewG x C b}
    (hag : ViewAg (hb := hb) (hr := hr) (𝔣 := 𝔣) (T := T) ((asmA hb hr 𝔣 T).S y) vw)
    (hpc : (asmA hb hr 𝔣 T).S y = pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y) :
    let c := compD hb hr 𝔣 T tc y
    let z := emb hb hr y
    let X := XN hb hr 𝔣 T
    let P := c.out z
    let G := restr vw.grT P
    let Fr := vw.fr
    let Tm := termsAtN X z
    compTreeLocN Fr G P Tm z = X.comps.filter (fun cr => cr.host = z) ∧
    (∀ t ∈ Tm, ∀ j ∈ Finset.Icc 1 (DG x C),
      status Fr (comp (Tgt Fr G j) P t) j = X.status t j) ∧
    (∀ j ∈ Finset.Icc 1 (DG x C), ∀ y' ∈ P, comp (Tgt Fr G j) P y' ∩ Tm = ∅ →
      status Fr (comp (Tgt Fr G j) P y') j ≠ .conflict) := by
  intro c z X P G Fr Tm
  have hy := (asmData_host_iff y).1 hz
  have hh := h0_frD hb hr 𝔣 hT
  have hhost : hostOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y = y :=
    (ExpoBase.isHost_iff hh).1 hy
  obtain ⟨hPpiece, hyP⟩ := ExpoBase.pieceOf_spec hh (params x).Be y
  have hTm0 := termsAtN_XN hT hy
  have hext := Tr.compTreeLocN_eq_ext hh (params x).Be (CG b r).D hhost
  obtain ⟨Pc, hPc⟩ : ∃ Pc, Pc = pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y := ⟨_, rfl⟩
  rw [← hPc] at hPpiece hyP hTm0 hpc hext
  obtain ⟨Tc, hTc⟩ : ∃ Tc, Tc = terminalsOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be Pc := ⟨_, rfl⟩
  rw [← hTc] at hTm0 hext
  have hP : P = Tr.sm (embO hb hr) Pc := by
    show c.out z = _
    rw [out_compD hT y, hpc]
  have hTm : Tm = Tr.sm (embO hb hr) Tc := hTm0
  rw [hpc] at hag
  have hD : DG x C = (CG b r).D := DG_eq
  -- agreement of the view with `(frD 𝔣, T)` on the piece
  have hadj : ∀ a ∈ Pc, ∀ c' ∈ Pc, G.Adj (embO hb hr a) (embO hb hr c') ↔ ((CG b r).gr T).Adj a c' := by
    intro a ha c' hc'
    show (restr vw.grT P).Adj _ _ ↔ _
    rw [restr_adj, hP, Tr.mem_sm, Tr.mem_sm, embO_apply, embO_apply, hag.adjT a ha c']
    simp [ha, hc']
  have hprio : ∀ a ∈ Pc, ∀ c' ∈ Pc, ((CG b r).gr T).Adj a c' →
      Fr.prio s(embO hb hr a, embO hb hr c') = (frD hb hr 𝔣).prio s(a, c') := by
    intro a ha c' _ h
    exact hag.prio a ha c' h
  have hpins : ∀ a ∈ Pc, Fr.pins (embO hb hr a) = (frD hb hr 𝔣).pins a := fun a ha => hag.pins a ha
  refine ⟨?_, ?_, ?_⟩
  · -- the compressed tree
    have hG' : restr G (Tr.sm (embO hb hr) Pc) = Tr.gm (embO hb hr) (restr ((CG b r).gr T) Pc) := by
      show restr (restr vw.grT P) _ = _
      rw [hP, restr_restr, hag.restrT]
    have hac : (restr ((CG b r).gr T) Pc).IsAcyclic :=
      (stc_tree hT).isAcyclic.anti (CentroidsProof.restr_le _ _)
    have hp : ∀ a c', (restr ((CG b r).gr T) Pc).Adj a c' →
        Fr.prio s(embO hb hr a, embO hb hr c') = (frD hb hr 𝔣).prio s(a, c') := by
      intro a c' h
      rw [restr_adj] at h
      exact hprio a h.2.1 c' h.2.2 h.1
    have h1 := Tr.compTreeLocN_gm (Fr := frD hb hr 𝔣) (Fr' := Fr) (Tm := Tc) hG' hac hp y
    rw [hext] at h1
    have h2 := Tr.compsAt_cmap (e := embO hb hr) (extD hb hr 𝔣 T) y
    show compTreeLocN Fr G P Tm (embO hb hr y) = (XG hb hr 𝔣 T).comps.filter fun cr => cr.host = embO hb hr y
    rw [hP, hTm, h1]
    unfold XG
    rw [h2]
    rfl
  · intro t ht j hj
    rw [hTm] at ht
    obtain ⟨a, ha, rfl⟩ := Tr.mem_sm'.1 ht
    rw [hTc] at ha
    unfold terminalsOf at ha
    rw [Finset.mem_filter] at ha
    obtain ⟨haP, hterm⟩ := ha
    rw [hP, comp_tgt_sm (frD hb hr 𝔣) ((CG b r).gr T) Pc Fr G j hadj hprio a,
      status_sm (frD hb hr 𝔣) Fr Pc _ (comp_subset _ _ _) hpins j, embO_apply, XN_status_term hT hterm hj]
    unfold termStatus
    rw [ExpoBase.pieceOf_eq hh hPpiece haP]
  · intro j hj y' hy' hY
    rw [hP] at hy' hY ⊢
    obtain ⟨a, ha, rfl⟩ := Tr.mem_sm'.1 hy'
    rw [comp_tgt_sm (frD hb hr 𝔣) ((CG b r).gr T) Pc Fr G j hadj hprio a] at hY ⊢
    rw [status_sm (frD hb hr 𝔣) Fr Pc _ (comp_subset _ _ _) hpins j]
    rw [hTm, Tr.inter_sm, Finset.map_eq_empty, hTc] at hY
    have hVI := Exposure6.encExposureVI _ (frD hb hr 𝔣) ((CG b r).gr T) (CG b r).D (params x).Be
      (frD_hyp hb hr 𝔣 (stc_tree hT)) (Be_pos' x)
    have hall := (pinCons_iff hb hr 𝔣 T).1 hpcons
    have hj' : j ∈ Finset.Icc 1 (CG b r).D := hD ▸ hj
    exact (hVI.2.1.1 hall).1 j hj' Pc (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPpiece⟩) _
      (Finset.mem_image.2 ⟨a, ha, rfl⟩) hY

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.c7c_vpD
