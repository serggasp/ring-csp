import PaperII.Proofs.Enc8BijGMainO13
import PaperII.Proofs.Enc8BijGMainS20
import PaperII.Proofs.Enc8RedGMain

/-! `enc:bijection` (Part G), vertex part: **the onto part, `VertSO`, `G.EncBijectionGM` and
`RedG.EncReductionExplicit`.** In the setting `OSet` the vertex slots and the port values of the
term are those of the encoded vertex part `vpD` of the data `(fE t, TE t, tcE t)` read off the
primary fields (`vp_E`; the local values are `(primD y, compD y)` by `pr_E`, `cp_E`). So the
*outcome* payloads are the relation words of `oc (fE t)` (`outcome_pay`), and (C4) gives the
relations of the test cells (`rel_E`) and (C3) the factors `ϖ_c = 1`, whence `ϖ(fE t) = 1`
(`varpi_E`). With `X = XN (fE t) (TE t)` (`X_eq_XN`), the spanning tree (`sound_E`),
pin-consistency (`pinCons_E`), the evaluation checks (`checks_E`) and (C1), (C2) (`dir_dec`,
`allowed_dec`), the vertex datum `(𝔯, fE t, TE t, tcE t)` meets `VCond` and `VValid` and encodes to
`(X, vp)` (`vert_onto`). Hence `VertSO` (`vertSO_of_onto`), `G.EncBijectionGM`
(`encBijectionGM_of_SO`) and `RedG.EncReductionExplicit` (`encReductionExplicit_of`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch6.Expo Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

/-- **`ϖ(𝔣)` is the product of the factors `ϖ_c(𝔣)`** of the constraint cells. -/
lemma varpiG_eq_prod (𝔣 : (CG b r).Fields) :
    varpiG x C b r 𝔣 = ∏ c : Fin (NF.I1 x).further.length,
      Batch7.PF.varpiRel (Fin.cast rfl c : Fin (Batch7.PF.nc x))
        (fun t => CopyData.oc 𝔣 ⟨t, lt_of_lt_of_le t.2 testsD_len_le⟩) := by
  unfold varpiG
  refine Finset.prod_congr rfl fun c _ => ?_
  symm
  unfold Batch7.PF.varpiRel
  dsimp only
  have hPQ : (fun bb => bb ∈ scopeBox ((NF.I1 x).further.get c).scope (NF.lo1 x) (NF.hi1 x) ∧
      ∀ t ∈ (List.finRange (testsD x).length).filter (fun t => ((testsD x).get t).2.2 = Sum.inl c),
        ∀ (h1 : ((testsD x).get t).1 ∈ ((NF.I1 x).further.get c).scope)
          (h2 : ((testsD x).get t).2.1 ∈ ((NF.I1 x).further.get c).scope),
          ∀ (ht : (t : ℕ) < (copyData x C b r).nI),
            relOfG (bb ⟨_, h1⟩) (bb ⟨_, h2⟩) = CopyData.oc 𝔣 ⟨t, ht⟩) =
      (fun bb => bb ∈ scopeBox ((Batch7.PF.cons1 x).get (Fin.cast rfl c)).scope (NF.lo1 x) (NF.hi1 x) ∧
      ∀ t ∈ Batch7.PF.testsOfCon (Fin.cast rfl c : Fin (Batch7.PF.nc x)),
        ∀ (h1 : ((Batch7.PF.tests x).get t).1 ∈ ((Batch7.PF.cons1 x).get (Fin.cast rfl c)).scope)
          (h2 : ((Batch7.PF.tests x).get t).2.1 ∈ ((Batch7.PF.cons1 x).get (Fin.cast rfl c)).scope),
          Batch7.PF.relOf (bb ⟨_, h1⟩) (bb ⟨_, h2⟩) =
            CopyData.oc 𝔣 ⟨t, lt_of_lt_of_le t.2 testsD_len_le⟩) := by
    funext bb
    apply propext
    constructor
    · rintro ⟨hb, hh⟩
      exact ⟨hb, fun t ht h1 h2 => hh t
        (List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (Finset.mem_filter.1 ht).2⟩) h1 h2 _⟩
    · rintro ⟨hb, hh⟩
      exact ⟨hb, fun t ht h1 h2 _ => hh t
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, of_decide_eq_true (List.mem_filter.1 ht).2⟩) h1 h2⟩
  split_ifs with h3 h1 h1
  · exact congrArg ((NF.I1 x).further.get c).f (Batch7.Proofs.Bij.choose_congr hPQ.symm h3 h1)
  · exfalso; exact h1 (hPQ ▸ h3)
  · exfalso; exact h3 (hPQ.symm ▸ h1)
  · rfl

variable {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}

attribute [local irreducible] cpE prE

variable {t : (Lsys b S X).Term}

/-- The local value at `emb y` is that of the encoding. -/
lemma valAt_E (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C))
    (y : Fin (CG b r).nV) :
    valAt hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) (emb hb hr y) = vAt (vpOf t) (emb hb hr y) := by
  obtain ⟨val, hv, h1, h2⟩ := vAt_E h y
  rw [hv]
  unfold valAt
  have hs : PrimShapeG (emb hb hr y) (primAt hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) (emb hb hr y)) ∧
      CompShapeG (emb hb hr y) (compAt hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) (emb hb hr y)) := by
    have e1 : primAt hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) (emb hb hr y) = val.1.1 := by
      rw [primAt_emb, h1, pr_E h y]
    have e2 : compAt hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) (emb hb hr y) = val.1.2 := by
      rw [compAt_emb, h2, cp_E h hX hE y]
    rw [e1, e2]; exact val.2
  rw [dif_pos hs]
  refine congrArg some (Subtype.ext (Prod.ext ?_ ?_))
  · show primAt hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) (emb hb hr y) = val.1.1
    rw [primAt_emb, h1, pr_E h y]
  · show compAt hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) (emb hb hr y) = val.1.2
    rw [compAt_emb, h2, cp_E h hX hE y]

lemma pxD_of (hb hr) (𝔣 : (CG b r).Fields) (T tc) {p : ℕ} {zz : AtPort b p} {v : VValG b zz.1}
    (hv : valAt hb hr 𝔣 T tc zz.1 = some v) : pxD hb hr 𝔣 T tc p zz = v := by
  unfold pxD; rw [hv]

set_option maxHeartbeats 2000000 in
/-- The port values of the term are those of the encoding. -/
lemma px_E (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C))
    (p : Fin (2 * (keyData x C).r')) (zz : AtPort b (p : ℕ)) :
    (vpOf t).2.1 p zz = pxD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) p zz := by
  obtain ⟨z, hk, hpa⟩ := zz
  obtain ⟨pv, hpv⟩ := p
  simp only at hpa
  subst hpa
  obtain ⟨y, -, -, hy⟩ := emb_of_kind1 (hb := hb) (hr := hr) hk
  have e2 := valAt_E h hX hE y
  rw [hy, vAt_perm (vpOf t) hk hpv] at e2
  have e3 : pxD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) (pA z) ⟨z, hk, rfl⟩ =
      (vpOf t).2.1 ⟨pA z, hpv⟩ (atP z hk hpv) :=
    pxD_of hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) e2
  clear e2
  generalize vpOf t = vp at e3 ⊢
  generalize pxD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) = P at e3 ⊢
  exact e3.symm

/-- **The vertex slots and port values of the term are those of the encoding.** -/
theorem vp_E (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C)) :
    (vpOf t).1 = (vpD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t)).1 ∧
    (vpOf t).2.1 = (vpD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t)).2.1 := by
  refine ⟨?_, ?_⟩
  · funext v z
    obtain ⟨z, rfl, hk⟩ := z
    show (vpOf t).1 (pTask z) ⟨z, rfl, hk⟩ = vsD hb hr _ _ _ (pTask z) ⟨z, rfl, hk⟩
    unfold vsD
    by_cases he : ∃ y, emb hb hr y = z
    · obtain ⟨y, rfl⟩ := he
      rw [preE_emb, Option.isSome_some, if_pos rfl, valAt_E h hX hE y, vAt_eq (vpOf t) hk]
    · have hn : preE hb hr z = none := Tr.pre_none (fun a ha => he ⟨a, ha⟩)
      rw [hn]
      simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      have hp := h.pres (pTask z) ⟨z, rfl, hk⟩
      cases hc : (vpOf t).1 (pTask z) ⟨z, rfl, hk⟩ with
      | none => rfl
      | some val =>
        exfalso
        have : ((t (.inl (pTask z))).2 ⟨z, rfl, hk⟩).isSome := by
          change ((vpOf t).1 (pTask z) ⟨z, rfl, hk⟩).isSome; rw [hc]; rfl
        exact he (hp.1 this)
  · funext p zz
    exact px_E h hX hE p zz

/-- **The relation received on an *outcome* link** in the setting `OSet`. -/
lemma rcv_outcome_E (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C))
    (q : Fin (keyData x C).r') {d : DestG x} (hd : testDest (x := x) (q : ℕ) = some d) :
    rcvM t (destCellG (b := b) (m := S.length) (q : ℕ)) (.outcome q) =
      some (Batch7.PF.relWord (CopyData.oc (fE hb hr t) ⟨q, q_lt_nI q.2⟩)) := by
  obtain ⟨hT, -, -⟩ := sound_E h hX hE
  have h1 : OKpot S (RL.outcome (b := b) q) := by
    show (testDest (x := x) (q : ℕ)).isSome; rw [hd]; rfl
  have h2 : rcvR (RL.outcome (b := b) (m := S.length) q) ≠ sndR (RL.outcome q) := by
    show destCellG (q : ℕ) ≠ _
    unfold destCellG; rw [hd]; cases d <;> simp [sndR]
  rw [rcvM_eq, if_pos ⟨⟨h1, h2⟩, rfl⟩]
  show payM b S.length (.outcome q) ((vpOf t).2.1 ⟨2 * (q : ℕ), by omega⟩) = _
  rw [(vp_E h hX hE).2]
  exact outcome_pay (codesE h) hT q

/-- **`ϖ(fE t) = 1`** by (C3) at the constraint cells. -/
theorem varpi_E (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C)) :
    varpiG x C b r (fE hb hr t) = 1 := by
  rw [varpiG_eq_prod]
  refine Finset.prod_eq_one fun c _ => ?_
  have hC := h.ok.2.2.1 c
  have hrel : ∀ t' ∈ Batch7.PF.testsOfCon (Fin.cast rfl c : Fin (Batch7.PF.nc x)),
      relAt (rcvM t (.inr (.inr (.inl c)))) t' =
        some (CopyData.oc (fE hb hr t) ⟨t', lt_of_lt_of_le t'.2 testsD_len_le⟩) := by
    intro t' ht'
    have hd : testDest (x := x) ((Fin.cast (r'_eqG x C).symm t' : Fin (keyData x C).r') : ℕ) =
        some (Sum.inl c) := by
      rw [Enc8PayloadG.testDest_eq]
      exact congrArg some (Finset.mem_filter.1 ht').2
    have hδ : destCellG (b := b) (m := S.length)
        ((Fin.cast (r'_eqG x C).symm t' : Fin (keyData x C).r') : ℕ) = .inr (.inr (.inl c)) := by
      unfold destCellG; rw [hd]
    unfold relAt
    rw [← hδ, rcv_outcome_E h hX hE _ hd, Option.bind_some, Batch7.Proofs.Bij.relOfWord_relWord]
    rfl
  have h2 := hC.2
  rw [Batch7.Proofs.Bij.varpiRel_congr _
    (rel' := fun t' => CopyData.oc (fE hb hr t) ⟨t', lt_of_lt_of_le t'.2 testsD_len_le⟩)
    (fun t' ht' => by rw [hrel t' ht']; rfl)] at h2
  exact h2

/-- **The relations of the test cells are those of the encoding** ((C4)). -/
theorem rel_E (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C)) :
    (vpOf t).2.2 = (vpD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t)).2.2 := by
  obtain ⟨hT, -, -⟩ := sound_E h hX hE
  funext u
  have hq := qU_lt (C := C) u
  have hU := h.ok.2.2.2 u
  simp only [ChkM] at hU
  rw [dif_pos hq] at hU
  have hd := testDest_U (C := C) u
  have hδ : destCellG (b := b) (m := S.length) ((keyData x C).r' - x.U.card + (u : ℕ)) =
      .inr (.inr (.inr (.inl u))) := by
    unfold destCellG; rw [hd]
  have hro := rcv_outcome_E h hX hE ⟨_, hq⟩ hd
  rw [hδ] at hro
  rw [hro, Option.bind_some, Batch7.Proofs.Bij.relOfWord_relWord] at hU
  show (t (.inr (.inr (.inr (.inl u)))) : Batch7.PF.Rel) = relD hb hr _ _ _ u
  rw [relD_eq (codesE h) hT u]
  exact (Option.some.inj hU).symm

set_option maxHeartbeats 4000000 in
variable (hb) in
/-- **The onto part of `VertSO`.** -/
theorem vert_onto (hH : x.Hyp B C) :
    ∀ r ∈ recs (P := params x) b, ∀ X ∈ candSetG x C b, X.E (params x).Be (DG x C) →
      ∀ vp : VP b, ∀ τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b), τ'.r = r →
        VOk X (asmM (S := rowsOf (P := params x) b) X (encT b hb τ') vp) →
        ∃ d, d.r = r ∧ VCond d ∧ VValid d ∧ encV hb d = (X, vp) := by
  intro r hr X hX hE vp τ' hτ hV
  set t := asmM (S := rowsOf (P := params x) b) X (encT b hb τ') vp with ht
  have h : OSet hb hr t :=
    ⟨fun v => by rw [ht, sl_encT, hτ], fun v => pres_of_VOk hτ hV v, hV⟩
  obtain ⟨hT, -, -⟩ := sound_E h hX hE
  have h12 : ∀ y, VChecks12G b (emb hb hr y) (prE hb hr t y) := fun y => (chkE h y).1
  refine ⟨⟨r, fE hb hr t, TE hb hr t, tcE hb hr t⟩, rfl,
    ⟨hr, allowed_dec h12, dir_dec h12, hT, pinCons_E h hX hE, codesE h⟩,
    ⟨varpi_E h hX hE, checks_E h hX hE⟩, ?_⟩
  rw [encV_eq hb _ hr]
  have hvp : vpOf t = vp := vpOf_asmM _ _
  obtain ⟨e1, e2⟩ := vp_E h hX hE
  have e3 := rel_E h hX hE
  rw [hvp] at e1 e2 e3
  refine Prod.ext (X_eq_XN h hX hE).symm (Prod.ext e1.symm (Prod.ext e2.symm e3.symm))

/-- **`VertSO`.** -/
theorem vertSO (hb : b ∈ extBranches (keyData x C) (params x)) : VertSO x C b B hb :=
  vertSO_of_onto hb (vert_onto hb)

end

/-- **`enc:bijection` for Part G** (`G.EncBijectionGM`). -/
theorem encBijectionGM : EncBijectionGM :=
  encBijectionGM_of_SO fun _ _ _ _ _ _ hb => vertSO hb

end PaperII.Batch8.G.BijG

namespace PaperII.Batch8.G.Enc8RedG

/-- **`enc:reduction` for the explicit reduction of Part G** (`RedG.EncReductionExplicit`). -/
theorem encReductionExplicit : RedG.EncReductionExplicit :=
  encReductionExplicit_of BijG.encBijectionGM

end PaperII.Batch8.G.Enc8RedG

#print axioms PaperII.Batch8.G.BijG.vert_onto
#print axioms PaperII.Batch8.G.BijG.vertSO
#print axioms PaperII.Batch8.G.BijG.encBijectionGM
#print axioms PaperII.Batch8.G.Enc8RedG.encReductionExplicit
