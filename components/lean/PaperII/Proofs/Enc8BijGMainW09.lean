import PaperII.Proofs.Enc8BijGMainW08
import PaperII.Proofs.Enc8BijGMainAsm

/-! `enc:bijection` (Part G), vertex part, records: **the record data of a vertex datum are full,
and the incoming fields are the fields of the sender.** The record data `recD` list a neighbour at
the designated and the incoming slot (`recD_full`), so `decRecG` reads them back from their word.
The record word reads the neighbours only at the slots of the vertex (`recWordG_congr`). For a
vertex `emb y` with an incoming slot, the other end of the edge at that slot is the designated
end of the same edge (`inc_sender`), so the copied fields of `recD y` are the designated fields of
the sender (`inc_eq_own`); an edge payload depends on the slot only through its kind
(`payWordG_kind`). The primary fields read off `recD` have the shape of the vertex and pass
(C1), (C2) for allowed fields passing the direction checks (`primD_checks12`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7.Proofs Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

/-! ### Generic facts on records and payloads -/

lemma recWordG_congr {z : PV x C b} {d d' : RecDG b z} (h1 : d.own = d'.own) (h2 : d.inc = d'.inc)
    (h3 : d.bdm = d'.bdm) (h4 : d.bdp = d'.bdp) (h5 : ∀ s ∈ slotsOf b z, d.nb s = d'.nb s) :
    recWordG z d = recWordG z d' := by
  have hf : ∀ s, d.fieldsAt s = d'.fieldsAt s := fun s => by simp only [RecDG.fieldsAt, h1, h2]
  unfold recWordG
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun s hs => ?_) (by simp only [h3, h4])
  simp only [h5 s hs, hf s]

lemma payWordG_kind {s s' : ESlot} (h : s.kind = s'.kind) (ei : EI x C) : payWordG s ei = payWordG s' ei := by
  unfold payWordG; rw [h]

lemma EI.WF_kind {s s' : ESlot} (h : s.kind = s'.kind) {ei : EI x C} (hw : ei.WF s) : ei.WF s' :=
  ⟨hw.1, fun hk => hw.2 (h.trans hk)⟩

lemma incSlot_cases {z : PV x C b} {s : ESlot} (h : incSlot z = some s) :
    (s = .item ∧ ((pKind z = 1 ∧ pA z % 2 = 1) ∨ (pKind z = 2 ∧ ¬ IsIssuerPort z))) ∨
      (s = .dumL ∧ pKind z = 0 ∧ 0 < pA z) := by
  unfold incSlot at h
  split_ifs at h with h1 h2
  · cases h; exact Or.inl ⟨rfl, h1⟩
  · cases h; exact Or.inr ⟨rfl, h2⟩

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

/-! ### Full records -/

lemma recD_full (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code) (y : Fin (CG b r).nV) : Full (recD hb hr 𝔣 T tc y) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · simp only [recD, nbE, Option.isSome_map]
    rw [CG.cnb_isSome]; exact (cedge_isSome_of_desSlot hb hr hs).1
  · simp only [recD, nbE, Option.isSome_map]
    rw [CG.cnb_isSome]; exact (cedge_isSome_of_incSlot hb hr hs).1

lemma recD_fieldsAt_des {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
    {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code} {y : Fin (CG b r).nV} {s : ESlot}
    (hs : desSlot (emb hb hr y) = some s) : (recD hb hr 𝔣 T tc y).own = ((eiAt 𝔣 T tc y s).getD (EI.dflt x C)) := by
  simp only [recD, hs]

lemma recD_inc {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
    {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code} {y : Fin (CG b r).nV} {s : ESlot}
    (hs : incSlot (emb hb hr y) = some s) : (recD hb hr 𝔣 T tc y).inc = eiAt 𝔣 T tc y s := by
  simp only [recD, hs]

/-! ### The sender of the incoming edge -/

lemma cedge_mate_item {y : Fin (CG b r).nV} (h1 : (keyData x C).n ≤ (y : ℕ)) :
    CG.cedge (CG b r) (CG.mate (CG b r) y) .item = CG.cedge (CG b r) y .item := by
  have hm := mate_val (r := r) h1
  have m1 : (CG b r).n ≤ ((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) := by
    show (keyData x C).n ≤ _; rw [hm]; split_ifs <;> omega
  simp only [CG.cedge, dif_pos m1, dif_pos (show (CG b r).n ≤ (y : ℕ) from h1)]
  congr 1; ext; simp only
  show 2 * (CG b r).nI + (((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) - (keyData x C).n) / 2 =
    2 * (CG b r).nI + ((y : ℕ) - (keyData x C).n) / 2
  rw [hm]; split_ifs <;> omega

/-- **The sender of the incoming edge**: the other end at the incoming slot is the designated end
of the same edge, at a slot of the same kind. -/
theorem inc_sender {y : Fin (CG b r).nV} {s : ESlot} (hs : incSlot (emb hb hr y) = some s) :
    ∃ y0 s0, CG.cnb (CG b r) y s = some y0 ∧ desSlot (emb hb hr y0) = some s0 ∧
      CG.cedge (CG b r) y0 s0 = CG.cedge (CG b r) y s ∧ s0.kind = s.kind := by
  have hn : (CG b r).n = (keyData x C).n := rfl
  obtain ⟨-, hs'⟩ := cedge_isSome_of_incSlot hb hr hs
  have hkind := pKind_emb hb hr y
  rcases hs' with rfl | rfl
  · -- item: `y` is a port; its mate is the designated end
    have hc := incSlot_cases hs
    have hy : (keyData x C).n ≤ (y : ℕ) := by
      by_contra hy
      simp only [not_le] at hy
      have hk0 := (pKind_emb_eq0 hb hr y).2 hy
      rcases hc with ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨h, -⟩
      · omega
      · omega
      · cases h
    refine ⟨CG.mate (CG b r) y, .item, ?_, ?_, cedge_mate_item (r := r) hy, rfl⟩
    · simp only [CG.cnb]; rw [if_pos (show (CG b r).n ≤ (y : ℕ) from hy)]
    · unfold desSlot
      rw [if_pos]
      by_cases h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r'
      · -- a permanent port: `y` is odd, its mate even
        left
        have hm := mate_val (r := r) hy
        have m1 : (keyData x C).n ≤ ((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) := by
          rw [hm]; split_ifs <;> omega
        have m2 : (((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) - (keyData x C).n) / 2 < (keyData x C).r' := by
          rw [hm]; split_ifs <;> omega
        have hp := pKind_emb_perm hb hr m1 m2
        have hpy := pKind_emb_perm hb hr hy h2
        refine ⟨hp.1, ?_⟩
        rw [hp.2, hm]
        have hodd : ((y : ℕ) - (keyData x C).n) % 2 = 1 := by
          rcases hc with ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩ | ⟨-, h, -⟩
          · rw [hpy.2] at h; exact h
          · rw [hpy.1] at h; cases h
          · rw [hpy.1] at h; cases h
        split_ifs <;> omega
      · -- a hosted port that is not the issuer's port: its mate is the issuer's port
        right
        simp only [not_lt] at h2
        have hk2 : pKind (emb hb hr y) = 2 := by
          rw [hkind, if_neg (by omega), if_neg (by omega)]
        have hni : ¬ IsIssuerPort (emb hb hr y) := by
          rcases hc with ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ | ⟨-, h, -⟩
          · rw [hk2] at h; cases h
          · exact h
          · rw [hk2] at h; cases h
        have := item_host hb hr hy h2
        rw [if_neg hni] at this
        exact issuerOf_iss this
  · -- dumL: `y` is an anchor `v > 0`; the anchor `v - 1` is the designated end
    unfold incSlot at hs
    split_ifs at hs with h1 h2
    · cases hs
    obtain ⟨hk0, hpa⟩ := h2
    have hy := (pKind_emb_eq0 hb hr y).1 hk0
    rw [pA_emb_anchor hb hr hy] at hpa
    set y0 : Fin (CG b r).nV := ⟨(y : ℕ) - 1, by have := CopyData.nV_eq (CG b r); omega⟩
    have hy0 : (y0 : ℕ) < (keyData x C).n := by simp only [y0]; omega
    refine ⟨y0, .dumR, ?_, ?_, ?_, rfl⟩
    · simp only [CG.cnb]; rw [dif_pos (show (y : ℕ) < (CG b r).n ∧ 0 < (y : ℕ) from ⟨hy, hpa⟩)]
    · unfold desSlot
      have hk0' := (pKind_emb_eq0 hb hr y0).2 hy0
      have hnot : ¬ ((pKind (emb hb hr y0) = 1 ∧ pA (emb hb hr y0) % 2 = 0) ∨
          IsIssuerPort (emb hb hr y0)) := by
        rintro (⟨h, -⟩ | ⟨h, -⟩) <;> rw [hk0'] at h <;> cases h
      rw [if_neg hnot, if_pos ⟨hk0', by rw [pA_emb_anchor hb hr hy0]; simp only [y0]; omega⟩]
    · simp only [CG.cedge]
      rw [dif_pos (show (y0 : ℕ) + 1 < (CG b r).n by simp only [y0]; omega),
        dif_pos (show (y : ℕ) < (CG b r).n ∧ 0 < (y : ℕ) from ⟨hy, hpa⟩)]

/-- **The copied fields are the designated fields of the sender.** -/
theorem inc_eq_own {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
    {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code} {y : Fin (CG b r).nV} {s : ESlot}
    (hs : incSlot (emb hb hr y) = some s) :
    ∃ y0 s0, CG.cnb (CG b r) y s = some y0 ∧ desSlot (emb hb hr y0) = some s0 ∧ s0.kind = s.kind ∧
      (recD hb hr 𝔣 T tc y).inc = some (recD hb hr 𝔣 T tc y0).own := by
  obtain ⟨y0, s0, h1, h2, h3, h4⟩ := inc_sender hb hr hs
  refine ⟨y0, s0, h1, h2, h4, ?_⟩
  rw [recD_inc hb hr hs, recD_fieldsAt_des hb hr h2]
  obtain ⟨he, -⟩ := cedge_isSome_of_incSlot hb hr hs
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 he
  have he' : CG.cedge (CG b r) y0 s0 = some e := h3.trans he
  simp only [eiAt, he, he', Option.map_some, Option.getD_some]

/-! ### The primary fields -/

/-- The primary fields at `emb y` read off the record data. -/
def primD (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code) (y : Fin (CG b r).nV) : PrimG x C :=
  ⟨(recD hb hr 𝔣 T tc y).own, (recD hb hr 𝔣 T tc y).bdm, (recD hb hr 𝔣 T tc y).bdp⟩

lemma primD_shape {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
    {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code} (hc : CodesOK T tc) (y : Fin (CG b r).nV) :
    PrimShapeG (emb hb hr y) (primD hb hr 𝔣 T tc y) := by
  have hW := recD_WF hb hr hc y (𝔣 := 𝔣)
  unfold primD PrimShapeG
  dsimp only
  exact ⟨hW.1, hW.2.2.1⟩

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.recWordG_congr
#print axioms PaperII.Batch8.G.BijG.inc_sender
#print axioms PaperII.Batch8.G.BijG.inc_eq_own
#print axioms PaperII.Batch8.G.BijG.primD_shape
