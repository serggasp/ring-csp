import PaperII.Proofs.Enc8BijGMainO10
import PaperII.Proofs.Enc8BijGMainS17

/-! `enc:bijection` (Part G), vertex part, onto: **`X = XN (fE t) (TE t)`** (as `X_eq_Xof` of Part F).
At a host `emb y` the view of the genuine records on the image of the piece of `y` transports the
local compressed tree, the statuses and the components above the digits to the exposure of
`(𝔣, T)` (`c7t`, the computation of `c7c_vpD` without pin-consistency). With (C7) at the hosts of
the term, `X` and `XN (fE t) (TE t)` have the same compressed edges at every host and the same
statuses at the terminals; hosts, masses, flags and cut edges agree by `sound_E` (`X_eq_XN`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch6.Expo Enc8PotEmbed Enc8CopyGraph
open PaperII.Batch6.CentroidsProof

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

section Transport

variable {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1600000 in
/-- **(C7) at a host transported to the exposure of `(𝔣, T)`.** -/
theorem c7t (hT : T ∈ CopyData.STC (CG b r)) (y : Fin (CG b r).nV)
    (hy : ∃ Q, IsHost (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be Q y) {Pc : Finset (Fin (CG b r).nV)}
    (hPc : Pc = pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y) {vw : ViewG x C b}
    (hag : ViewAg (hb := hb) (hr := hr) (𝔣 := 𝔣) (T := T) Pc vw) :
    compTreeLocN vw.fr (restr vw.grT (Tr.sm (embO hb hr) Pc)) (Tr.sm (embO hb hr) Pc)
        (termsAtN (XN hb hr 𝔣 T) (emb hb hr y)) (emb hb hr y) =
      (XN hb hr 𝔣 T).comps.filter (fun cr => cr.host = emb hb hr y) ∧
    (∀ t ∈ termsAtN (XN hb hr 𝔣 T) (emb hb hr y), ∀ j ∈ Finset.Icc 1 (DG x C),
      status vw.fr (comp (Tgt vw.fr (restr vw.grT (Tr.sm (embO hb hr) Pc)) j) (Tr.sm (embO hb hr) Pc) t) j =
        (XN hb hr 𝔣 T).status t j) ∧
    termsAtN (XN hb hr 𝔣 T) (emb hb hr y) =
      Tr.sm (embO hb hr) (terminalsOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be Pc) ∧
    (∀ j, ∀ a ∈ Pc, comp (Tgt vw.fr (restr vw.grT (Tr.sm (embO hb hr) Pc)) j) (Tr.sm (embO hb hr) Pc)
        (emb hb hr a) = Tr.sm (embO hb hr) (comp (Tgt (frD hb hr 𝔣) ((CG b r).gr T) j) Pc a) ∧
      status vw.fr (comp (Tgt vw.fr (restr vw.grT (Tr.sm (embO hb hr) Pc)) j) (Tr.sm (embO hb hr) Pc)
        (emb hb hr a)) j =
        status (frD hb hr 𝔣) (comp (Tgt (frD hb hr 𝔣) ((CG b r).gr T) j) Pc a) j) := by
  obtain ⟨Tc, hTc⟩ : ∃ Tc, Tc = terminalsOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be Pc := ⟨_, rfl⟩
  rw [← hTc]
  set P := Tr.sm (embO hb hr) Pc with hP
  set G := restr vw.grT P with hG
  set Fr := vw.fr with hFr
  set Tm := termsAtN (XN hb hr 𝔣 T) (emb hb hr y) with hTmd
  have hh := h0_frD hb hr 𝔣 hT
  have hhost : hostOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y = y :=
    (ExpoBase.isHost_iff hh).1 hy
  obtain ⟨hPpiece, hyP⟩ := ExpoBase.pieceOf_spec hh (params x).Be y
  have hTm : Tm = Tr.sm (embO hb hr) Tc := by rw [hTmd, termsAtN_XN hT hy, hTc, hPc]
  have hext := Tr.compTreeLocN_eq_ext hh (params x).Be (CG b r).D hhost
  rw [← hPc] at hPpiece hyP hext
  rw [← hTc] at hext
  have hadj : ∀ a ∈ Pc, ∀ c' ∈ Pc, G.Adj (embO hb hr a) (embO hb hr c') ↔ ((CG b r).gr T).Adj a c' := by
    intro a ha c' hc'
    rw [hG, restr_adj, hP, Tr.mem_sm, Tr.mem_sm, embO_apply, embO_apply, hag.adjT a ha c']
    simp [ha, hc']
  have hprio : ∀ a ∈ Pc, ∀ c' ∈ Pc, ((CG b r).gr T).Adj a c' →
      Fr.prio s(embO hb hr a, embO hb hr c') = (frD hb hr 𝔣).prio s(a, c') := by
    intro a ha c' _ h
    exact hag.prio a ha c' h
  have hpins : ∀ a ∈ Pc, Fr.pins (embO hb hr a) = (frD hb hr 𝔣).pins a := fun a ha => hag.pins a ha
  refine ⟨?_, ?_, hTm, ?_⟩
  · have hG' : restr G (Tr.sm (embO hb hr) Pc) = Tr.gm (embO hb hr) (restr ((CG b r).gr T) Pc) := by
      rw [hG, hP, restr_restr, hag.restrT]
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
    rw [hTm, hP, h1]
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
  · intro j a ha
    have e1 := comp_tgt_sm (frD hb hr 𝔣) ((CG b r).gr T) Pc Fr G j hadj hprio a
    simp only [embO_apply] at e1
    rw [hP]
    refine ⟨e1, ?_⟩
    rw [e1, status_sm (frD hb hr 𝔣) Fr Pc _ (comp_subset _ _ _) hpins j]

end Transport

variable {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}

attribute [local irreducible] cpE prE

variable {t : (Lsys b S X).Term}

/-- The data of a host of the term: the host of the exposure, the view of its stored records on the
image of its piece, and (C7) there. -/
lemma host_E (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C))
    {y : Fin (CG b r).nV} (hz : emb hb hr y ∈ X.hosts) :
    (∃ Q, IsHost (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be Q y) ∧
    (cpE hb hr t y).out (emb hb hr y) = Tr.sm (embO hb hr)
      (pieceOf (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be y) ∧
    ∃ vw, viewG ((cpE hb hr t y).out (emb hb hr y)) (cpE hb hr t y).recs = some vw ∧
      ViewAg (hb := hb) (hr := hr) (𝔣 := fE hb hr t) (T := TE hb hr t)
        (pieceOf (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be y) vw := by
  obtain ⟨hT, hag, hcan⟩ := sound_E h hX hE
  have hyX : y ∈ (XP hb hr X).hosts := Tr.cpull_hosts.2 hz
  rw [hag.1] at hyX
  have hy := (hosts_ext0 y).1 hyX
  have hpc : (AE hb hr t).S y = pieceOf (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be y := by
    rw [hcan, ← asmA_out hT]
    exact ((asmData_facts hb hr _ hT).2.1 y).2.1 hy
  have hout : (cpE hb hr t y).out (emb hb hr y) = Tr.sm (embO hb hr)
      (pieceOf (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be y) := by
    rw [out_eq_S h, ← sm_S h, hpc]
  obtain ⟨vw, hvw, hagv⟩ := view_E h y
  rw [hpc] at hagv
  refine ⟨hy, hout, vw, ?_, hagv⟩
  rw [out_eq_S h]; exact hvw

lemma termsAtN_congr {m : ℕ} {X Y : Expo.Cand m} (h : X.cuts = Y.cuts) (z : Fin m) :
    termsAtN X z = termsAtN Y z := by
  unfold termsAtN; rw [h]

lemma terms_congr {m : ℕ} {X Y : Expo.Cand m} (h : X.cuts = Y.cuts) : X.terms = Y.terms := by
  unfold Expo.Cand.terms; rw [h]

set_option maxHeartbeats 4000000 in
/-- **`X = XN (fE t) (TE t)`.** -/
theorem X_eq_XN (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C)) :
    X = XN hb hr (fE hb hr t) (TE hb hr t) := by
  obtain ⟨hT, hag, -⟩ := sound_E h hX hE
  have hXc := X_eq_cmap h hX hE
  obtain ⟨hfmt, hnf1, hnf2⟩ := candSetG_nf hX
  have hXN := XN_mem_candSetG (hb := hb) (hr := hr) (fE hb hr t) hT
  obtain ⟨hfmtN, hnfN1, hnfN2⟩ := candSetG_nf hXN
  have hhosts : X.hosts = (XN hb hr (fE hb hr t) (TE hb hr t)).hosts := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, rfl⟩ := emb_of_named h (Or.inl hz)
      have hy : y ∈ (XP hb hr X).hosts := Tr.cpull_hosts.2 hz
      rw [hag.1] at hy
      exact (asmData_host_iff y).2 ((hosts_ext0 y).1 hy)
    · intro hz
      obtain ⟨y, rfl⟩ := asmData_host_range hz
      have hy := (hosts_ext0 (𝔣 := fE hb hr t) (T := TE hb hr t) y).2 ((asmData_host_iff y).1 hz)
      rw [← hag.1] at hy
      exact Tr.cpull_hosts.1 hy
  have hcuts : X.cuts = (XN hb hr (fE hb hr t) (TE hb hr t)).cuts := by
    ext cr
    rw [mem_cuts_XN, ← hag.2.2]
    conv_lhs => rw [← hXc]
    exact Tr.mem_cuts_cmap _
  -- per host: compressed edges and statuses
  have key : ∀ y, emb hb hr y ∈ X.hosts →
      X.comps.filter (fun cr => cr.host = emb hb hr y) =
        (XN hb hr (fE hb hr t) (TE hb hr t)).comps.filter (fun cr => cr.host = emb hb hr y) ∧
      ∀ t' ∈ termsAtN X (emb hb hr y), ∀ j ∈ Finset.Icc 1 (DG x C),
        X.status t' j = (XN hb hr (fE hb hr t) (TE hb hr t)).status t' j := by
    intro y hz
    obtain ⟨hy, hout, vw, hvw, hagv⟩ := host_E h hX hE hz
    obtain ⟨-, nb, -, c⟩ := chkE h y
    obtain ⟨vw0, hvw0, -, -, -, -, -, hcomp, hstat, -⟩ := c.c7 hz
    rw [hvw] at hvw0
    have hvv : vw = vw0 := Option.some.inj hvw0
    subst hvv
    rw [hout, termsAtN_congr hcuts] at hcomp hstat
    obtain ⟨t1, t2, -, -⟩ := c7t hT y hy rfl hagv
    refine ⟨hcomp.symm.trans t1, fun t' ht' j hj => ?_⟩
    rw [termsAtN_congr hcuts] at ht'
    rw [← hstat t' ht' j hj, t2 t' ht' j hj]
  apply Batch7.Proofs.TreePart.cand_ext
  · exact hhosts
  · funext z
    by_cases hz : z ∈ X.hosts
    · obtain ⟨y, rfl⟩ := emb_of_named h (Or.inl hz)
      have hz' := hhosts ▸ hz
      rw [XN_hmass y hz']
      exact ((hag.2.1 y (Tr.cpull_hosts.2 hz)).1 : _)
    · rw [(hnf1 z hz).1, (hnfN1 z (hhosts ▸ hz)).1]
  · funext z
    by_cases hz : z ∈ X.hosts
    · obtain ⟨y, rfl⟩ := emb_of_named h (Or.inl hz)
      have hz' := hhosts ▸ hz
      have e1 : X.exposed (emb hb hr y) = (Expo.extData (frD hb hr (fE hb hr t))
          ((CG b r).gr (TE hb hr t)) (params x).Be 0).exposed y :=
        (hag.2.1 y (Tr.cpull_hosts.2 hz)).2
      rw [e1]
      show _ = (Batch7.PF.normC (DG x C) (XG hb hr _ _)).exposed (embO hb hr y)
      simp only [Batch7.PF.normC]
      have hz'' : embO hb hr y ∈ (XG hb hr (fE hb hr t) (TE hb hr t)).hosts := hz'
      rw [decide_eq_true hz'', Bool.true_and]
      unfold XG
      rw [Tr.cmap_exposed]
      simp only [extD, Expo.extData]
    · rw [(hnf1 z hz).2, (hnfN1 z (hhosts ▸ hz)).2]
  · exact hcuts
  · ext cr
    constructor
    · intro hcr
      have hh := (hfmt.2.2.2.1 cr hcr).1
      obtain ⟨y, hy⟩ := emb_of_named h (Or.inl hh)
      have := congrArg (fun s => cr ∈ s) (key y (hy ▸ hh)).1
      simp only [mem_filter, eq_iff_iff] at this
      exact (this.1 ⟨hcr, hy.symm⟩).1
    · intro hcr
      have hh := (hfmtN.2.2.2.1 cr hcr).1
      rw [← hhosts] at hh
      obtain ⟨y, hy⟩ := emb_of_named h (Or.inl hh)
      have := congrArg (fun s => cr ∈ s) (key y (hy ▸ hh)).1
      simp only [mem_filter, eq_iff_iff] at this
      exact (this.2 ⟨hcr, hy.symm⟩).1
  · funext t' j
    by_cases htj : t' ∈ X.terms ∧ 1 ≤ j ∧ j ≤ DG x C
    · obtain ⟨hh, hhm, htm⟩ : ∃ hh ∈ X.hosts, t' ∈ termsAtN X hh := by
        have := htj.1
        simp only [Expo.Cand.terms, Finset.mem_union, Finset.mem_image] at this
        rcases this with ⟨cr, hcr, rfl⟩ | ⟨cr, hcr, rfl⟩
        · refine ⟨cr.hu, (hE.1.2.1 cr hcr).1, ?_⟩
          simp only [termsAtN, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          exact Or.inl ⟨cr, ⟨hcr, rfl⟩, rfl⟩
        · refine ⟨cr.hv, (hE.1.2.1 cr hcr).2, ?_⟩
          simp only [termsAtN, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          exact Or.inr ⟨cr, ⟨hcr, rfl⟩, rfl⟩
      obtain ⟨y, rfl⟩ := emb_of_named h (Or.inl hhm)
      exact (key y hhm).2 t' htm j (Finset.mem_Icc.2 htj.2)
    · rw [hnf2 t' j htj, hnfN2 t' j (by rw [← terms_congr hcuts]; exact htj)]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.c7t
#print axioms PaperII.Batch8.G.BijG.X_eq_XN
