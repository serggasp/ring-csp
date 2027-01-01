import PaperII.Proofs.Enc8BijGMainS09

/-! `enc:bijection` (Part G), vertex part: **(C5) for the encoded vertex part.** At `emb y` the
copy is the received *edge* payload, the record is the record of the primary fields, the copied
fields and the neighbours, (A1) and (A2) hold for `𝔛(𝔣, T)`, an inactive vertex stores its own
record and `F_z = 0` off the hosts (`c5_vpD`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

lemma hosts_ext0 (y : Fin (CG b r).nV) :
    y ∈ (Expo.extData (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be 0).hosts ↔
      ∃ Q, Expo.IsHost (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be Q y := by
  show y ∈ Finset.univ.filter (fun h => ∃ P, Expo.IsHost (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be P h) ↔ _
  rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma normC_exposed_imp {nn : ℕ} (D : ℕ) (X : Expo.Cand nn) (z : Fin nn)
    (h : (Batch7.PF.normC D X).exposed z = true) : X.exposed z = true := by
  simp only [Batch7.PF.normC, Bool.and_eq_true] at h; exact h.2

lemma normC_hmass_of {nn : ℕ} (D : ℕ) (X : Expo.Cand nn) (z : Fin nn) (hz : z ∈ X.hosts) :
    (Batch7.PF.normC D X).hmass z = X.hmass z := by
  simp [Batch7.PF.normC, hz]

lemma XN_exposed (y : Fin (CG b r).nV) (h : (XN hb hr 𝔣 T).exposed (emb hb hr y) = true) :
    (Expo.extData (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be 0).exposed y = true := by
  have e : (XG hb hr 𝔣 T).exposed (embO hb hr y) = (extD hb hr 𝔣 T).exposed y := by
    unfold XG; exact Tr.cmap_exposed _ y
  have h' := normC_exposed_imp _ _ _ h
  have h4 : emb hb hr y = embO hb hr y := rfl
  rw [h4, e] at h'
  exact h'

lemma XN_hmass (y : Fin (CG b r).nV) (hz : emb hb hr y ∈ (XN hb hr 𝔣 T).hosts) :
    (XN hb hr 𝔣 T).hmass (emb hb hr y) =
        (Expo.extData (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be 0).hmass y := by
  have e : (XG hb hr 𝔣 T).hmass (embO hb hr y) = (extD hb hr 𝔣 T).hmass y := by
    unfold XG; exact Tr.cmap_hmass _ y
  have h' := normC_hmass_of (DG x C) (XG hb hr 𝔣 T) _ hz
  have h4 : emb hb hr y = embO hb hr y := rfl
  show (Batch7.PF.normC (DG x C) (XG hb hr 𝔣 T)).hmass _ = _
  rw [h', h4, e]
  rfl

lemma act_compD (y : Fin (CG b r).nV) : (compD hb hr 𝔣 T tc y).act = (asmA hb hr 𝔣 T).act y := rfl

lemma S_compD (y : Fin (CG b r).nV) :
    (compD hb hr 𝔣 T tc y).S = Tr.sm (embO hb hr) ((asmA hb hr 𝔣 T).S y) := rfl

lemma ptr_compD_none (hT : T ∈ CopyData.STC (CG b r)) (y : Fin (CG b r).nV) :
    (compD hb hr 𝔣 T tc y).ptr = none ↔ (asmA hb hr 𝔣 T).ptr y = none := by
  rw [compD_eq]; exact asmData_ptr_none hT _ _ y

lemma Fv_compD (hT : T ∈ CopyData.STC (CG b r)) (y : Fin (CG b r).nV) :
    ((compD hb hr 𝔣 T tc y).Fv : ℕ) = FvA hb hr 𝔣 T y := by
  rw [compD_eq]; exact asmData_Fv hT _ _ y

set_option maxHeartbeats 1600000 in
/-- **(C5) at a vertex of the encoded vertex part.** -/
theorem c5_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r))
    (cr : Fin (keyData x C).n → TaskCore x C) (hcr : ∀ w, (cr w).sl = fun i => r i w)
    (y : Fin (CG b r).nV) (nb : ESlot → Option (PV x C b))
    (hnb : ∀ s ∈ slotsOf b (emb hb hr y), nb s = nbE hb hr y s) :
    let p := primD hb hr 𝔣 T tc y
    let c := compD hb hr 𝔣 T tc y
    let z := emb hb hr y
    let X := XN hb hr 𝔣 T
    (incSlot z ≠ none → c.copy.map Batch7.PF.BW.toL = edgeIn (vpD hb hr 𝔣 T tc) cr z) ∧
    (∃ inc : Option (EI x C),
      (match incSlot z with
        | some s => ∃ w ei, c.copy.map Batch7.PF.BW.toL = some w ∧ decPayG s w = some ei ∧
            inc = some ei
        | none => inc = none) ∧
      c.rcd.toL = recWordG z ⟨p.own, inc, p.bdm, p.bdp, nb⟩) ∧
    ((z ∈ X.hosts → c.ptr = none ∧ (X.exposed z = true ∨ X.hmass z = 1 → c.act = false)) ∧
      (z ∉ X.hosts → c.ptr ≠ none)) ∧
    (c.act = false → c.S = {z} ∧ inA (vpD hb hr 𝔣 T tc) z = ∅) ∧
    (c.act = false → (c.srec z).toL = c.rcd.toL) ∧
    (z ∉ X.hosts → (c.Fv : ℕ) = 0) := by
  intro p c z X
  obtain ⟨hwf, hA1, hA2, -, -, -⟩ := (asmData_facts hb hr 𝔣 hT).1
  have hyS : y ∈ (asmA hb hr 𝔣 T).S y := (hwf y).1
  have hhost : z ∈ X.hosts ↔ ∃ Q, Expo.IsHost (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be Q y :=
    asmData_host_iff y
  refine ⟨fun h => copy_vpD hc hT cr hcr y h, ⟨(recD hb hr 𝔣 T tc y).inc, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have hW := (recD_WF hb hr hc y (𝔣 := 𝔣)).2.1
    cases hs : incSlot (emb hb hr y) with
    | none => simp only [hs] at hW; exact hW
    | some s =>
      simp only [hs] at hW
      obtain ⟨ei, hei, hwf'⟩ := hW
      refine ⟨payWordG s ei, ei, ?_, ?_, hei⟩
      · simp only [c, compD, hs, Option.map_some, hei, Option.getD_some, bwOf_payWordG]
      · exact decPayG_payWordG (incSlot_kind hs) hwf'
  · rw [rcd_compD, recW_emb]
    exact recWordG_congr rfl rfl rfl rfl fun s hs => (hnb s hs).symm
  · intro hz
    have hz' := (hosts_ext0 (hb := hb) (hr := hr) (𝔣 := 𝔣) (T := T) y).2 (hhost.1 hz)
    obtain ⟨h1, h2⟩ := (hA1 y).1 hz'
    refine ⟨(ptr_compD_none hT y).2 h1, fun h => ?_⟩
    rw [act_compD]
    apply h2
    rcases h with h | h
    · left
      exact XN_exposed y h
    · right
      rw [XN_hmass y hz] at h
      exact h
  · intro hz h0
    have hz' : y ∉ (Expo.extData (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be 0).hosts := fun h =>
      hz (hhost.2 ((hosts_ext0 y).1 h))
    exact (hA1 y).2 hz' ((ptr_compD_none hT y).1 h0)
  · intro ha
    obtain ⟨h1, h2⟩ := hA2 y (by rw [← act_compD (tc := tc)]; exact ha)
    refine ⟨by rw [S_compD, h1, Tr.sm_singleton]; rfl, ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro m hm
    obtain ⟨y', kk, hp, -⟩ := (mem_inA_vpD' hc hT y m).1 hm
    have : y' ∈ (asmA hb hr 𝔣 T).R y := mem_R.2 ⟨_, hp⟩
    rw [h2] at this
    exact Finset.notMem_empty _ this
  · intro _
    rw [srec_compD, SD_eq, if_pos ((mem_smE _).2 hyS), rcd_compD]
  · intro hz
    rw [Fv_compD hT]
    unfold FvA
    rw [if_neg (fun h => hz (hhost.2 h))]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.c5_vpD
