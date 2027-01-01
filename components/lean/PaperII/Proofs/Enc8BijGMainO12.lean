import PaperII.Proofs.Enc8BijGMainO11

/-! `enc:bijection` (Part G), vertex part, onto: **pin-consistency and the evaluation checks** (as
`part_i` of Part F). Every vertex `a` of `Γ(𝔟,𝔯)` lies in the piece of the host `hostOf a`, whose
image is a host of `X` (`host_of_vertex`). (C7) at that host, transported to the exposure of
`(fE t, TE t)` (`c7t`), gives the local no-conflict condition on the pieces; with (E3) of
`X = XN (fE t) (TE t)` and `enc:exposure` (vi) this is pin-consistency (`pinCons_E`). The code check
of (C7) at the host of an end of an edge `e ∉ TE t`, with the name computed locally transported to
`ν_{θ_e}` (`nuLocN_gm`, `nuLocN_eq_nu`, as in `c7code_vpD`), is the evaluation check with the names
`nuPot` (`checks_E`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch6.Expo Enc8PotEmbed Enc8CopyGraph
open PaperII.Batch6.CentroidsProof

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

lemma nuLocN_congrX {m : ℕ} {X Y : Expo.Cand m} (h1 : X.cuts = Y.cuts) (h2 : X.comps = Y.comps)
    (Fr : Frame m) (G : SimpleGraph (Fin m)) (P Tm : Finset (Fin m)) (θ : Cutoff) (y : Fin m) :
    nuLocN X Fr G P Tm θ y = nuLocN Y Fr G P Tm θ y := by
  have he : X.ExtEdge = Y.ExtEdge := by
    funext u v l; simp only [Expo.Cand.ExtEdge, h1, h2]
  have ht : X.terms = Y.terms := terms_congr h1
  unfold nuLocN; simp only [he, ht]

/-- The name `nuPot` from the name of the image vertex in `w_ν^G` bits. -/
lemma nuPot_check_of {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)} {κ : Codes.Code}
    {e : Fin (CG b r).M1} {a : Fin (CG b r).nV}
    (h : κ.check (wN x C) (pName (emb hb hr (Expo.nu (CopyData.frame 𝔣) ((CG b r).gr T) (params x).Be
      (.prio (toLex (CopyData.weight 𝔣 e, (e : ℕ)))) a)))) :
    κ.check (wNu (keyData x C) (params x)) (nuPot x C b r 𝔣 T e a) := by
  refine check_cast wN_eq.symm (fun j => ?_) h
  unfold pName nuPot
  rw [Fin.val_cast, emb_val]
  have key : ∀ (k : ℕ), k = wNu (keyData x C) (params x) → ∀ (N i : ℕ),
      (natBits k N).getD i false = (natBits (wNu (keyData x C) (params x)) N).getD i false := by
    intro k hk; subst hk; intro N i; rfl
  exact (key _ wN_eq _ _).symm

variable {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}

attribute [local irreducible] cpE prE

variable {t : (Lsys b S X).Term}

lemma AE_S_host (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C))
    {y : Fin (CG b r).nV} (hz : emb hb hr y ∈ X.hosts) :
    (AE hb hr t).S y = pieceOf (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be y ∧
    ∃ Q, IsHost (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be Q y := by
  obtain ⟨hT, hag, hcan⟩ := sound_E h hX hE
  have hyX : y ∈ (XP hb hr X).hosts := Tr.cpull_hosts.2 hz
  rw [hag.1] at hyX
  have hy := (hosts_ext0 y).1 hyX
  refine ⟨?_, hy⟩
  rw [hcan, ← asmA_out hT]
  exact ((asmData_facts hb hr _ hT).2.1 y).2.1 hy

lemma host_of_vertex (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C))
    (a : Fin (CG b r).nV) :
    emb hb hr (hostOf (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be a) ∈ X.hosts ∧
    pieceOf (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be
        (hostOf (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be a) =
      pieceOf (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be a := by
  obtain ⟨hT, -, -⟩ := sound_E h hX hE
  have hH := h0_frD hb hr (fE hb hr t) hT
  refine ⟨?_, Exposure2.pieceOf_hostOf hH a⟩
  rw [congrArg Expo.Cand.hosts (X_eq_XN h hX hE), asmData_host_iff]
  exact (ExpoBase.isHost_iff hH).2 (Exposure2.hostOf_hostOf hH a)

set_option maxHeartbeats 4000000 in
/-- **Pin-consistency** of the data read off a term. -/
theorem pinCons_E (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C)) :
    CopyData.PinCons (fE hb hr t) (TE hb hr t) := by
  obtain ⟨hT, -, -⟩ := sound_E h hX hE
  have hXeq := X_eq_XN h hX hE
  have hcuts := congrArg Expo.Cand.cuts hXeq
  have hH := h0_frD hb hr (fE hb hr t) hT
  have hD : DG x C = (CG b r).D := DG_eq
  rw [pinCons_iff hb hr (fE hb hr t) (TE hb hr t)]
  have hVI := Exposure6.encExposureVI _ (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (CG b r).D
    (params x).Be (frD_hyp hb hr _ (stc_tree hT)) (Be_pos' x)
  refine hVI.2.1.2 ⟨?_, ?_⟩
  · intro j hj Q hQ Y hY hYt
    obtain ⟨a, haQ, rfl⟩ := mem_image.1 hY
    have hQ' : IsPiece (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be Q :=
      (Finset.mem_filter.1 hQ).2
    have hQa := ExpoBase.pieceOf_eq hH hQ' haQ
    obtain ⟨hzX, hpe⟩ := host_of_vertex h hX hE a
    obtain ⟨hh, hhd⟩ : ∃ hh, hh = hostOf (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be a :=
      ⟨_, rfl⟩
    rw [← hhd] at hzX hpe
    obtain ⟨hpc, hy⟩ := AE_S_host h hX hE hzX
    obtain ⟨vw, hvw, hag⟩ := view_E h hh
    rw [hpc] at hag
    obtain ⟨-, nb, -, c⟩ := chkE h hh
    obtain ⟨vw0, hvw0, -, -, -, -, -, -, -, hnc, -⟩ := c.c7 hzX
    have hout : (cpE hb hr t hh).out (emb hb hr hh) = Tr.sm (embO hb hr)
        (pieceOf (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be hh) := by
      rw [out_eq_S h, ← sm_S h, hpc]
    rw [hout, termsAtN_congr hcuts] at hnc
    rw [hout] at hvw0
    rw [← sm_S h, hpc] at hvw
    rw [hvw] at hvw0
    have hvv : vw = vw0 := Option.some.inj hvw0
    subst hvv
    obtain ⟨-, -, t3, t4⟩ := c7t hT hh hy rfl hag
    rw [hpe, hQa] at t3 t4 hnc
    rw [t3] at hnc
    have haQ' : emb hb hr a ∈ Tr.sm (embO hb hr) Q := Tr.mem_sm.2 haQ
    have := hnc j (hD ▸ hj) (emb hb hr a) haQ' (by
      rw [(t4 j a haQ).1, Tr.inter_sm, hYt]; rfl)
    rwa [(t4 j a haQ).2] at this
  · have h3 := hE.2.2
    rw [hXeq] at h3
    unfold XN at h3
    rw [Batch7.Proofs.TreePart.normC_E3] at h3
    unfold XG at h3
    rw [Tr.E3_cmap] at h3
    unfold extD at h3
    rw [hD] at h3
    exact h3

set_option maxHeartbeats 4000000 in
/-- **The evaluation checks** of the codes read off a term, with the names `nuPot`. -/
theorem checks_E (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C)) :
    ∀ e (he : e ∉ TE hb hr t),
      (tcE hb hr t e he).check (wNu (keyData x C) (params x))
        (nuPot x C b r (fE hb hr t) (TE hb hr t) e ((CG b r).ends e).1) ∧
      (tcE hb hr t e he).check (wNu (keyData x C) (params x))
        (nuPot x C b r (fE hb hr t) (TE hb hr t) e ((CG b r).ends e).2) := by
  obtain ⟨hT, -, -⟩ := sound_E h hX hE
  have hXeq := X_eq_XN h hX hE
  have hcuts := congrArg Expo.Cand.cuts hXeq
  have hcomps := congrArg Expo.Cand.comps hXeq
  have hH := h0_frD hb hr (fE hb hr t) hT
  have hc := codesE h
  intro e he
  have key : ∀ y1 y2, s(y1, y2) = s(((CG b r).ends e).1, ((CG b r).ends e).2) →
      (tcE hb hr t e he).check (wNu (keyData x C) (params x))
        (nuPot x C b r (fE hb hr t) (TE hb hr t) e y1) := by
    intro y1 y2 hs
    obtain ⟨hzX, hpe⟩ := host_of_vertex h hX hE y1
    obtain ⟨hh, hhd⟩ : ∃ hh, hh = hostOf (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be y1 :=
      ⟨_, rfl⟩
    rw [← hhd] at hzX hpe
    obtain ⟨hpc, hy⟩ := AE_S_host h hX hE hzX
    obtain ⟨Pc, hPc⟩ : ∃ Pc, Pc = pieceOf (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be hh :=
      ⟨_, rfl⟩
    rw [← hPc] at hpc
    have hg : GenW hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) Pc (cpE hb hr t hh).recs := by
      rw [← hpc]; exact genW_E h hh
    obtain ⟨vw, hvw, -, hgr, hgrT, hpr, -, -, hcode⟩ :=
      viewG_gen' Pc hc (fun e he => copy_TOf _ he) hg
    obtain ⟨vw2, hvw2, hag⟩ := view_ag' hc (fun e he => copy_TOf _ he) hg
    rw [hvw] at hvw2
    have hv2 : vw = vw2 := Option.some.inj hvw2
    subst hv2
    obtain ⟨-, nb, -, c⟩ := chkE h hh
    obtain ⟨vw0, hvw0, -, -, -, -, -, -, -, -, -, hcode7⟩ := c.c7 hzX
    have hout : (cpE hb hr t hh).out (emb hb hr hh) = Tr.sm (embO hb hr) Pc := by
      rw [out_eq_S h, ← sm_S h, hpc]
    rw [hout] at hvw0 hcode7
    rw [hvw] at hvw0
    have hvv : vw = vw0 := Option.some.inj hvw0
    subst hvv
    have hPpiece : IsPiece (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be Pc := by
      rw [hPc]; exact (ExpoBase.pieceOf_spec hH (params x).Be hh).1
    have hy1 : y1 ∈ Pc := by
      rw [hPc, hpe]; exact (ExpoBase.pieceOf_spec hH (params x).Be y1).2
    have hn : NearE Pc e := by
      rcases sym2_cases hs with ⟨h1, -⟩ | ⟨h1, -⟩
      · left; rw [← h1]; exact hy1
      · right; rw [← h1]; exact hy1
    have hadjg : vw.gr.Adj (emb hb hr y1) (emb hb hr y2) := (hgr y1 y2).2 ⟨e, hn, hs⟩
    have hnT : ¬ vw.grT.Adj (emb hb hr y1) (emb hb hr y2) := by
      intro h'
      obtain ⟨e', he', -, hs'⟩ := (hgrT y1 y2).1 h'
      have := ends_inj' hb hr (hs.symm.trans hs')
      subst this
      exact he he'
    have hv : tcE hb hr t e he ∈ Batch7.PF.codeSet (wN x C) := by
      rw [mem_codeSet_iff]; unfold wN; exact hc e he
    have hcd : vw.code (emb hb hr y1) (emb hb hr y2) = some ⟨tcE hb hr t e he, hv⟩ := by
      rw [hcode e y1 y2 hn hs]
      unfold eiOf
      simp only [dif_pos he, dif_pos hv]
    have hchk := hcode7 (emb hb hr y1) (Tr.mem_sm.2 hy1) (emb hb hr y2) hadjg hnT _ hcd
    have hprio : vw.fr.prio s(emb hb hr y1, emb hb hr y2) = prioD hb hr (fE hb hr t) e := by
      rw [← hpr e hn]
      rcases sym2_cases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
    rw [hprio, nuLocN_congrX hcuts hcomps, termsAtN_congr hcuts, termsAtN_XN hT hy, ← hPc] at hchk
    have hadj : ∀ a ∈ Pc, ∀ c' ∈ Pc, (restr vw.grT (Tr.sm (embO hb hr) Pc)).Adj (embO hb hr a)
        (embO hb hr c') ↔ ((CG b r).gr (TE hb hr t)).Adj a c' := by
      intro a ha c' hc'
      rw [restr_adj, Tr.mem_sm, Tr.mem_sm, embO_apply, embO_apply, hag.adjT a ha c']
      simp [ha, hc']
    have hpr' : ∀ a ∈ Pc, ∀ c' ∈ Pc, ((CG b r).gr (TE hb hr t)).Adj a c' →
        vw.fr.prio s(embO hb hr a, embO hb hr c') = (frD hb hr (fE hb hr t)).prio s(a, c') := by
      intro a ha c' _ h'
      exact hag.prio a ha c' h'
    have hA := Tr.restr_above_sm (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) Pc vw.fr
      (restr vw.grT (Tr.sm (embO hb hr) Pc)) (.prio (prioD hb hr (fE hb hr t) e)) hadj hpr'
    have hnu : nuLocN (XN hb hr (fE hb hr t) (TE hb hr t)) vw.fr (restr vw.grT (Tr.sm (embO hb hr) Pc))
        (Tr.sm (embO hb hr) Pc) (Tr.sm (embO hb hr) (terminalsOf (frD hb hr (fE hb hr t))
          ((CG b r).gr (TE hb hr t)) (params x).Be Pc)) (.prio (prioD hb hr (fE hb hr t) e)) (emb hb hr y1) =
        emb hb hr (Expo.nu (CopyData.frame (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be
          (.prio (toLex (CopyData.weight (fE hb hr t) e, (e : ℕ)))) y1) := by
      show nuLocN (Batch7.PF.normC (DG x C) (Tr.cmap (embO hb hr) (extD hb hr _ _))) _ _
        (Tr.sm (embO hb hr) Pc) (Tr.sm (embO hb hr) _) _ (embO hb hr y1) = _
      rw [Tr.nuLocN_normC, Tr.nuLocN_gm _ hA y1]
      unfold extD
      rw [Tr.nuLocN_eq_nu hH (D := (CG b r).D) rfl rfl hPpiece hy1,
        Tr.nu_congr_mass (F := frD hb hr (fE hb hr t)) (F' := CopyData.frame (fE hb hr t)) rfl _ _
          (above_frD hb hr _ (CG.gr_le_gam (CG b r) _) e)]
      rfl
    rw [hnu] at hchk
    exact nuPot_check_of hchk
  exact ⟨key _ _ rfl, key _ _ Sym2.eq_swap⟩

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.pinCons_E
#print axioms PaperII.Batch8.G.BijG.checks_E
