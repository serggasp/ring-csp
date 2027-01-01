import PaperII.Proofs.Enc8BijGMainS08

/-! `enc:bijection` (Part G), vertex part: **(C6) for the encoded vertex part.** At an active
vertex `emb y` the received node words are decoded to the sets `out_{emb y'}` of the senders and
their records, these sets are disjoint and with `emb y` make up `S_{emb y}`, and the view of the
stored records on `S_{emb y}` is the image of `(frD 𝔣, T)` there; so (A3) of the canonical
assembly data gives the tree, least-centroid, frontier and mass conditions (`c6_vpD`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

variable (hb hr 𝔣 T tc) in
/-- The decoding of a received assembly payload: the set `out` and the records of its sender. -/
def decD (q : PV x C b × ℕ × List Bool) : Finset (PV x C b) × (PV x C b → List Bool) :=
  if h : ∃ y', emb hb hr y' = q.1 then
    ((compD hb hr 𝔣 T tc h.choose).out (emb hb hr h.choose), (compD hb hr 𝔣 T tc h.choose).recs)
  else (∅, fun _ => [])

lemma decD_emb (y' : Fin (CG b r).nV) (k : ℕ) (w : List Bool) :
    decD hb hr 𝔣 T tc (emb hb hr y', k, w) =
      ((compD hb hr 𝔣 T tc y').out (emb hb hr y'), (compD hb hr 𝔣 T tc y').recs) := by
  have h : ∃ y'', emb hb hr y'' = emb hb hr y' := ⟨y', rfl⟩
  unfold decD
  rw [dif_pos h]
  have : h.choose = y' := emb_inj hb hr h.choose_spec
  simp only [this]

lemma mem_inA_vpD' (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) (y : Fin (CG b r).nV)
    (m : PV x C b × ℕ × List Bool) :
    m ∈ inA (vpD hb hr 𝔣 T tc) (emb hb hr y) ↔ ∃ y', ∃ kk : Fin (KmaxG x + 1),
      (asmA hb hr 𝔣 T).ptr y' = some (y, (kk : ℕ)) ∧
      m = (emb hb hr y', (kk : ℕ), nodeWordG b (emb hb hr y') ((compD hb hr 𝔣 T tc y').out (emb hb hr y'))
        (compD hb hr 𝔣 T tc y').recs) := by
  rw [mem_inA_vpD hc hT]
  constructor
  · rintro ⟨y0, y', h0, kk, hp, rfl⟩
    rw [emb_inj hb hr h0] at hp
    exact ⟨y', kk, hp, rfl⟩
  · rintro ⟨y', kk, hp, rfl⟩
    exact ⟨y, y', rfl, kk, hp, rfl⟩

lemma ptr_kk (hT : T ∈ CopyData.STC (CG b r)) {y y' : Fin (CG b r).nV} {k : ℕ}
    (h : (asmA hb hr 𝔣 T).ptr y' = some (y, k)) : ∃ kk : Fin (KmaxG x + 1), (kk : ℕ) = k :=
  ⟨⟨k, Nat.lt_succ_of_le (asmA_k_le hT h)⟩, rfl⟩

lemma mem_R {A : Asm.AsmData (CG b r).nV} {y y' : Fin (CG b r).nV} :
    y' ∈ A.R y ↔ ∃ k, A.ptr y' = some (y, k) := by
  unfold Asm.AsmData.R; simp

lemma srec_compD (y : Fin (CG b r).nV) (z : PV x C b) :
    ((compD hb hr 𝔣 T tc y).srec z).toL = if z ∈ SD hb hr 𝔣 T y then recW hb hr 𝔣 T tc z else [] :=
  recs_compD y z

lemma rcd_compD (y : Fin (CG b r).nV) :
    (compD hb hr 𝔣 T tc y).rcd.toL = recW hb hr 𝔣 T tc (emb hb hr y) := by
  unfold compD
  exact bwOf_toL (recW_le 𝔣 T tc _)

lemma massG_sm (S' : Finset (Fin (CG b r).nV)) :
    massG (Tr.sm (embO hb hr) S') = (frD hb hr 𝔣).massOf S' := by
  unfold massG Expo.Frame.massOf
  rw [Finset.sum_map]
  refine sum_congr rfl fun a _ => ?_
  simp only [RelEmbedding.coe_toEmbedding, embO_apply]
  rw [pMass_emb hb hr 𝔣 a, frD_mass]

lemma map_biUnion' {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (f : β ↪ γ) (s : Finset α)
    (t : α → Finset β) : (s.biUnion t).map f = s.biUnion fun a => (t a).map f := by
  ext w
  simp only [mem_map, mem_biUnion]
  constructor
  · rintro ⟨u, ⟨a, ha, hu⟩, rfl⟩; exact ⟨a, ha, u, hu, rfl⟩
  · rintro ⟨a, ha, u, hu, rfl⟩; exact ⟨u, ⟨a, ha, hu⟩, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **(C6) at an active vertex of the encoded vertex part.** -/
theorem c6_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) (y : Fin (CG b r).nV) :
    let c := compD hb hr 𝔣 T tc y
    let z := emb hb hr y
    let rcA := inA (vpD hb hr 𝔣 T tc) (emb hb hr y)
    c.act = true → ∃ dec : PV x C b × ℕ × List Bool → Finset (PV x C b) × (PV x C b → List Bool),
      (∀ q ∈ rcA, decNodeG q.1 q.2.2 = some (dec q)) ∧
      (c.srec z).toL = c.rcd.toL ∧
      (∀ q ∈ rcA, ∀ y ∈ (dec q).1, (c.srec y).toL = (dec q).2 y) ∧
      (∀ q ∈ rcA, ∀ q' ∈ rcA, q.1 ≠ q'.1 → Disjoint (dec q).1 (dec q').1) ∧
      (∀ q ∈ rcA, z ∉ (dec q).1) ∧
      c.S = insert z (rcA.biUnion fun q => (dec q).1) ∧
      ∃ vw, viewG c.S c.recs = some vw ∧
        Asm.IsTreeOn (Expo.restr vw.grT c.S) c.S ∧ Expo.IsLC vw.fr (Expo.restr vw.grT c.S) c.S z ∧
        Asm.Fr vw.fr (Expo.restr vw.grT c.S) 1 c.S = ↑(insert {z} (rcA.image fun q => (dec q).1)) ∧
        ∀ q ∈ rcA, 2 ^ q.2.1 ≤ massG c.S ∧ massG c.S < 2 ^ (q.2.1 + 1) := by
  intro c z rcA hact
  obtain ⟨hwf, -, -, hA3, -, -⟩ := (asmData_facts hb hr 𝔣 hT).1
  set A := asmA hb hr 𝔣 T with hA
  have hact' : A.act y = true := hact
  obtain ⟨hdisj, hnot, hS, htree, hlc, hfr, hmass⟩ := hA3 y hact'
  have hyS : y ∈ A.S y := (hwf y).1
  have hcS : c.S = Tr.sm (embO hb hr) (A.S y) := rfl
  have hout : ∀ y', (compD hb hr 𝔣 T tc y').out (emb hb hr y') = Tr.sm (embO hb hr) (A.out y') := by
    intro y'; rw [out_compD hT, asmA_out hT]
  -- the received payloads
  have hmem : ∀ q, q ∈ rcA ↔ ∃ y', ∃ kk : Fin (KmaxG x + 1), A.ptr y' = some (y, (kk : ℕ)) ∧
      q = (emb hb hr y', (kk : ℕ), nodeWordG b (emb hb hr y') ((compD hb hr 𝔣 T tc y').out (emb hb hr y'))
        (compD hb hr 𝔣 T tc y').recs) := fun q => mem_inA_vpD' hc hT y q
  have hdec : ∀ q ∈ rcA, ∃ y', y' ∈ A.R y ∧ q.1 = emb hb hr y' ∧
      decD hb hr 𝔣 T tc q = (Tr.sm (embO hb hr) (A.out y'), (compD hb hr 𝔣 T tc y').recs) ∧
      ∃ kk : Fin (KmaxG x + 1), A.ptr y' = some (y, (kk : ℕ)) ∧ q.2.1 = kk := by
    intro q hq
    obtain ⟨y', kk, hp, rfl⟩ := (hmem q).1 hq
    exact ⟨y', mem_R.2 ⟨_, hp⟩, rfl, by rw [decD_emb, hout], kk, hp, rfl⟩
  have hbi : rcA.biUnion (fun q => (decD hb hr 𝔣 T tc q).1) =
      (A.R y).biUnion fun y' => Tr.sm (embO hb hr) (A.out y') := by
    ext w
    simp only [mem_biUnion]
    constructor
    · rintro ⟨q, hq, hw⟩
      obtain ⟨y', hy', -, hd, -⟩ := hdec q hq
      rw [hd] at hw
      exact ⟨y', hy', hw⟩
    · rintro ⟨y', hy', hw⟩
      obtain ⟨k, hp⟩ := mem_R.1 hy'
      obtain ⟨kk, rfl⟩ := ptr_kk hT hp
      refine ⟨_, (hmem _).2 ⟨y', kk, hp, rfl⟩, ?_⟩
      rw [decD_emb, hout]; exact hw
  have him : rcA.image (fun q => (decD hb hr 𝔣 T tc q).1) =
      (A.R y).image fun y' => Tr.sm (embO hb hr) (A.out y') := by
    ext Y
    simp only [mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨y', hy', -, hd, -⟩ := hdec q hq
      exact ⟨y', hy', by rw [hd]⟩
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨k, hp⟩ := mem_R.1 hy'
      obtain ⟨kk, rfl⟩ := ptr_kk hT hp
      exact ⟨_, (hmem _).2 ⟨y', kk, hp, rfl⟩, by rw [decD_emb, hout]⟩
  -- the view
  have hg : GenW hb hr 𝔣 T tc (A.S y) c.recs := by
    intro a ha
    show (compD hb hr 𝔣 T tc y).recs (emb hb hr a) = _
    rw [recs_compD, SD_eq, if_pos ((mem_smE _).2 ha), recW_emb]
  obtain ⟨vw, hvw, -, -, hT', -, hmassv, -, -⟩ := viewG_gen (A.S y) hc hT hg
  have hkey : Expo.restr (Expo.restr vw.grT (Tr.sm (embO hb hr) (A.S y))) (Tr.sm (embO hb hr) (A.S y)) =
      Expo.restr (Tr.gm (embO hb hr) ((CG b r).gr T)) (Tr.sm (embO hb hr) (A.S y)) := by
    rw [Batch7.Proofs.TreePart.restr_restr _ subset_rfl]
    ext u v
    simp only [PaperII.Batch6.CentroidsProof.restr_adj]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨a, ha, rfl⟩ := (mem_smE' _).1 h2
      obtain ⟨c', hc', rfl⟩ := (mem_smE' _).1 h3
      refine ⟨?_, h2, h3⟩
      have := Tr.gm_adj (e := embO hb hr) (G := (CG b r).gr T) (a := a) (c := c')
      simp only [embO_apply] at this
      rw [this, CG.gr_adj]
      obtain ⟨e, he, -, he'⟩ := (hT' a c').1 h1
      exact ⟨e, he, he'.symm⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨a, ha, rfl⟩ := (mem_smE' _).1 h2
      obtain ⟨c', hc', rfl⟩ := (mem_smE' _).1 h3
      refine ⟨?_, h2, h3⟩
      have := Tr.gm_adj (e := embO hb hr) (G := (CG b r).gr T) (a := a) (c := c')
      simp only [embO_apply] at this
      rw [this, CG.gr_adj] at h1
      obtain ⟨e, he, he'⟩ := h1
      have hn : NearE (A.S y) e := by
        rcases sym2_cases he'.symm with ⟨h4, -⟩ | ⟨h4, -⟩
        · left; rw [← h4]; exact ha
        · right; rw [← h4]; exact ha
      exact (hT' a c').2 ⟨e, he, hn, he'.symm⟩
  have hMA : Tr.MassAg (e := embO hb hr) (frD hb hr 𝔣) vw.fr := by
    intro a; rw [hmassv]; simp only [embO_apply]; rw [pMass_emb hb hr 𝔣 a, frD_mass]
  refine ⟨decD hb hr 𝔣 T tc, ?_, ?_, ?_, ?_, ?_, ?_, vw, hvw, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨y', kk, hp, rfl⟩ := (hmem q).1 hq
    rw [decD_emb]; exact decNode_compD hc hT y'
  · show ((compD hb hr 𝔣 T tc y).srec (emb hb hr y)).toL = (compD hb hr 𝔣 T tc y).rcd.toL
    rw [srec_compD, SD_eq, if_pos ((mem_smE _).2 hyS), rcd_compD]
  · intro q hq w hw
    obtain ⟨y', hy', -, hd, -⟩ := hdec q hq
    rw [hd] at hw ⊢
    simp only
    have hwS : w ∈ Tr.sm (embO hb hr) (A.S y) := by
      rw [hS, Tr.sm, Finset.map_insert, map_biUnion']
      exact mem_insert_of_mem (mem_biUnion.2 ⟨y', hy', hw⟩)
    rw [srec_compD, SD_eq, if_pos hwS, recs_compD, SD_eq, if_pos (by rwa [← asmA_out hT])]
  · intro q hq q' hq' hne
    obtain ⟨y1, hy1, h1, hd1, -⟩ := hdec q hq
    obtain ⟨y2, hy2, h2, hd2, -⟩ := hdec q' hq'
    rw [hd1, hd2]
    simp only [Tr.sm]
    rw [Finset.disjoint_map]
    exact hdisj y1 hy1 y2 hy2 (fun h => hne (by rw [h1, h2, h]))
  · intro q hq
    obtain ⟨y', hy', -, hd, -⟩ := hdec q hq
    rw [hd]
    simp only
    rw [show z = emb hb hr y from rfl, mem_smE]
    exact hnot y' hy'
  · rw [hcS, hbi, hS, Tr.sm, Finset.map_insert, map_biUnion']
    rfl
  · rw [hcS, Batch7.Proofs.TreePart.isTreeOn_congr hkey, Tr.isTreeOn_sm]
    exact htree
  · rw [hcS, Batch7.Proofs.TreePart.isLC_congr rfl hkey subset_rfl, show z = embO hb hr y from rfl,
      Tr.isLC_sm hMA]
    exact hlc
  · rw [hcS, Batch7.Proofs.TreePart.fr_congr rfl hkey, Tr.fr_sm hMA, hfr, him]
    ext Y
    simp only [Set.mem_image, mem_coe, mem_insert, mem_image]
    constructor
    · rintro ⟨Y', h1 | ⟨y', hy', rfl⟩, rfl⟩
      · left; rw [h1, Tr.sm_singleton]; rfl
      · right; exact ⟨y', hy', rfl⟩
    · rintro (rfl | ⟨y', hy', rfl⟩)
      · exact ⟨{y}, Or.inl rfl, by rw [Tr.sm_singleton]; rfl⟩
      · exact ⟨A.out y', Or.inr ⟨y', hy', rfl⟩, rfl⟩
  · intro q hq
    obtain ⟨y', -, -, -, kk, hp, hk⟩ := hdec q hq
    rw [hk, hcS, massG_sm]
    exact hmass y' kk hp

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.c6_vpD
