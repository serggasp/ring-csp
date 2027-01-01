import PaperII.Proofs.Enc8BijGMainS10

/-! `enc:bijection` (Part G), vertex part: **(C7) at a host, first part.** The view of the genuine
records on the image of a set `S'` agrees with `T` on `S'` (`restr_grT_view`), and at a host `emb y`
the mass, exposure, connectivity and cut clauses of (C7) hold (`c7a_vpD`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

/-- The view of genuine records, with its agreement with `T`, the frame and the codes. -/
structure ViewAg (S' : Finset (Fin (CG b r).nV)) (vw : ViewG x C b) : Prop where
  rng : ∀ z w, vw.grT.Adj z w → ∃ a c, emb hb hr a = z ∧ emb hb hr c = w
  adjT : ∀ a ∈ S', ∀ c, vw.grT.Adj (emb hb hr a) (emb hb hr c) ↔ ((CG b r).gr T).Adj a c
  restrT : Expo.restr vw.grT (Tr.sm (embO hb hr) S') =
    Tr.gm (embO hb hr) (Expo.restr ((CG b r).gr T) S')
  prio : ∀ a ∈ S', ∀ c, ((CG b r).gr T).Adj a c →
    vw.fr.prio s(emb hb hr a, emb hb hr c) = (frD hb hr 𝔣).prio s(a, c)
  mass : vw.fr.mass = pMass
  pins : ∀ a ∈ S', vw.fr.pins (emb hb hr a) = (frD hb hr 𝔣).pins a

lemma grT_le_gr (dd : (y : PV x C b) → Option (RecDG b y)) :
    (vwOf dd).grT ≤ (vwOf dd).gr := by
  intro u v h
  simp only [vwOf, SimpleGraph.fromRel_adj] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases h.2 with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem view_ag (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r))
    {S' : Finset (Fin (CG b r).nV)} {rw : PV x C b → List Bool} (hg : GenW hb hr 𝔣 T tc S' rw) :
    ∃ vw, viewG (Tr.sm (embO hb hr) S') rw = some vw ∧ ViewAg (hb := hb) (hr := hr) (𝔣 := 𝔣) (T := T) S' vw := by
  obtain ⟨vw, hvw, hrng, hgr, hgrT, hpr, hm, hpins, -⟩ := viewG_gen S' hc hT hg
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

lemma mem_cuts_XN {cr : Expo.CutRec (nPV x C b)} :
    cr ∈ (XN hb hr 𝔣 T).cuts ↔
      ∃ c' ∈ (Expo.extData (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be 0).cuts,
        Tr.cutMap (embO hb hr) c' = cr := by
  have h1 : (XN hb hr 𝔣 T).cuts = (XG hb hr 𝔣 T).cuts := rfl
  have h2 : (extD hb hr 𝔣 T).cuts =
      (Expo.extData (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be 0).cuts := rfl
  rw [h1, XG, Tr.mem_cuts_cmap, h2]

lemma genW_compD (y : Fin (CG b r).nV) :
    GenW hb hr 𝔣 T tc ((asmA hb hr 𝔣 T).S y) (compD hb hr 𝔣 T tc y).recs := by
  intro a ha
  rw [recs_compD, if_pos (by rw [SD_eq]; exact Tr.mem_sm.2 ha), recW_emb]

set_option maxHeartbeats 1600000 in
/-- **(C7) at a host, first part**: the view, the mass, the exposure, connectivity and cuts. -/
theorem c7a_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) (y : Fin (CG b r).nV)
    (hz : emb hb hr y ∈ (XN hb hr 𝔣 T).hosts) :
    let c := compD hb hr 𝔣 T tc y
    let z := emb hb hr y
    let X := XN hb hr 𝔣 T
    ∃ vw, viewG (c.out z) c.recs = some vw ∧
      ViewAg (hb := hb) (hr := hr) (𝔣 := 𝔣) (T := T) ((asmA hb hr 𝔣 T).S y) vw ∧
      c.out z = Tr.sm (embO hb hr) ((asmA hb hr 𝔣 T).S y) ∧
      (asmA hb hr 𝔣 T).S y = Expo.pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y ∧
      massG (c.out z) = X.hmass z ∧ (X.exposed z = true → c.out z = {z}) ∧
      (∀ a ∈ c.out z, ∀ a' ∈ c.out z, (Expo.restr vw.grT (c.out z)).Reachable a a') ∧
      (∀ a a' : PV x C b, (vw.grT.Adj a a' ∧ a ∈ c.out z ∧ a' ∉ c.out z) ↔
        ∃ cr ∈ X.cuts, (cr.u = a ∧ cr.v = a' ∧ cr.hu = z) ∨ (cr.u = a' ∧ cr.v = a ∧ cr.hv = z)) ∧
      (∀ a a' : PV x C b, ∀ cr ∈ X.cuts, vw.grT.Adj a a' → a ∈ c.out z → a' ∉ c.out z →
        ((cr.u = a ∧ cr.v = a' ∧ cr.hu = z) ∨ (cr.u = a' ∧ cr.v = a ∧ cr.hv = z)) →
        cr.prio = vw.fr.prio s(a, a')) := by
  intro c z X
  set A := asmA hb hr 𝔣 T with hA
  set E0 := Expo.extData (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be 0 with hE0
  have hy := (asmData_host_iff y).1 hz
  have hz' : y ∈ E0.hosts := (hosts_ext0 y).2 hy
  obtain ⟨-, -, -, -, hA4, hA4'⟩ := (asmData_facts hb hr 𝔣 hT).1
  have hOS := ((asmData_facts hb hr 𝔣 hT).2.1 y)
  have hout : A.out y = A.S y := hOS.1
  have hpc : A.S y = Expo.pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y := by
    rw [← hout]; exact hOS.2.1 hy
  obtain ⟨hm, hex, hreach, hcut⟩ := hA4 y hz'
  have hcut' := hA4' y hz'
  rw [hout] at hm hex hreach hcut hcut'
  have hP : c.out z = Tr.sm (embO hb hr) (A.S y) := out_compD hT y
  obtain ⟨vw, hvw, hag⟩ := view_ag hc hT (genW_compD (tc := tc) y)
  refine ⟨vw, by rw [hP]; exact hvw, hag, hP, hpc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP, massG_sm, hm, XN_hmass y hz]
  · intro he
    rw [hP, hex (XN_exposed y he), Tr.sm_singleton]; rfl
  · intro a ha a' ha'
    rw [hP] at ha ha' ⊢
    obtain ⟨u, hu, rfl⟩ := Tr.mem_sm'.1 ha
    obtain ⟨u', hu', rfl⟩ := Tr.mem_sm'.1 ha'
    rw [hag.restrT]
    exact Tr.reach_gm.2 (hreach u hu u' hu')
  · intro a a'
    rw [hP]
    constructor
    · rintro ⟨h, ha, ha'⟩
      obtain ⟨u, hu, rfl⟩ := Tr.mem_sm'.1 ha
      obtain ⟨-, u', -, rfl⟩ := hag.rng _ _ h
      simp only [embO_apply] at h ⊢
      have hu' : u' ∉ A.S y := fun h' => ha' (Tr.mem_sm.2 h')
      obtain ⟨cr, hcr, -, hm'⟩ := (hcut u u').1 ⟨(hag.adjT u hu u').1 h, hu, hu'⟩
      refine ⟨Tr.cutMap (embO hb hr) cr, mem_cuts_XN.2 ⟨cr, hcr, rfl⟩, ?_⟩
      rcases hm' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; simp [Tr.cutMap, h1, h2, h3, z]
      · right; simp [Tr.cutMap, h1, h2, h3, z]
    · rintro ⟨cr, hcr, hm'⟩
      obtain ⟨c', hc', rfl⟩ := mem_cuts_XN.1 hcr
      have key : ∃ u u', emb hb hr u = a ∧ emb hb hr u' = a' ∧
          ((CG b r).gr T).Adj u u' ∧ u ∈ A.S y ∧ u' ∉ A.S y := by
        rcases hm' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · simp only [Tr.cutMap, embO_apply] at h1 h2 h3
          obtain ⟨k1, k2, k4, -⟩ := (hcut' c' hc').1 (emb_inj hb hr h3)
          exact ⟨_, _, h1, h2, k1, k2, k4⟩
        · simp only [Tr.cutMap, embO_apply] at h1 h2 h3
          obtain ⟨k1, k2, k4, -⟩ := (hcut' c' hc').2 (emb_inj hb hr h3)
          exact ⟨_, _, h2, h1, k1.symm, k2, k4⟩
      obtain ⟨u, u', rfl, rfl, hadj, hu, hu'⟩ := key
      exact ⟨(hag.adjT u hu u').2 hadj, Tr.mem_sm.2 hu, fun h => hu' (Tr.mem_sm.1 h)⟩
  · intro a a' cr hcr h ha ha' hm'
    rw [hP] at ha ha'
    obtain ⟨u, hu, rfl⟩ := Tr.mem_sm'.1 ha
    obtain ⟨-, u', -, rfl⟩ := hag.rng _ _ h
    simp only [embO_apply] at h ⊢
    have hadj := (hag.adjT u hu u').1 h
    rw [hag.prio u hu u' hadj]
    obtain ⟨c', hc', rfl⟩ := mem_cuts_XN.1 hcr
    simp only [Tr.cutMap, embO_apply] at hm' ⊢
    rcases hm' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have k := ((hcut' c' hc').1 (emb_inj hb hr h3)).2.2.2
      rw [k, emb_inj hb hr h1, emb_inj hb hr h2]
    · have k := ((hcut' c' hc').2 (emb_inj hb hr h3)).2.2.2
      rw [k, emb_inj hb hr h1, emb_inj hb hr h2, Sym2.eq_swap]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.view_ag
#print axioms PaperII.Batch8.G.BijG.c7a_vpD
