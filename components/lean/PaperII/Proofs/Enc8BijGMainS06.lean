import PaperII.Proofs.Enc8BijGMainS05

/-! `enc:bijection` (Part G), vertex part: **fields, weights and ranks read from genuine records.**
For an edge `e` of `Γ(𝔟,𝔯)` with an end in `S'`, the view of genuine records on the image of `S'`
reads at `{emb a, emb c}` (the image of the ends of `e`) the fields `eiOf e` (none for a copy
edge; `fldF_edge`), the weight `weight 𝔣 e` (`wtF_edge`) and the rank of the representative of
`e` in `V^pot(𝔟)` (`rkF_edge`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

lemma slot_info (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    {a c : Fin (CG b r).nV} {s : ESlot} {e : Fin (CG b r).M1}
    (h : CG.cnb (CG b r) a s = some c) (he : s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) :
    CG.cedge (CG b r) a s = some e ∧ s.kind = (CG.eslot (CG b r) e).kind := by
  obtain ⟨e', he', h2, h3⟩ := cnb_edge h
  have : e' = e := ends_inj' hb hr (h2.symm.trans he)
  subst this
  refine ⟨he', ?_⟩
  rcases h3 with rfl | rfl
  · rfl
  · exact dual_kind _

lemma exists_slot {a c : Fin (CG b r).nV} {e : Fin (CG b r).M1}
    (he : s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) :
    ∃ s, CG.cnb (CG b r) a s = some c ∧ CG.cedge (CG b r) a s = some e := by
  obtain ⟨h1, h2, h3, h4⟩ := CG.cedge_ends (CG b r) e
  rcases sym2_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, h1, h3⟩
  · exact ⟨_, h2, h4⟩

/-- **The representative of an edge** read at a slot. -/
lemma repE_edge {a c : Fin (CG b r).nV} {s : ESlot} {e : Fin (CG b r).M1}
    (hs : CG.cedge (CG b r) a s = some e) (hn : CG.cnb (CG b r) a s = some c) :
    repE (emb hb hr a) (emb hb hr c) s = emb hb hr (reprE e) := by
  have hnI : (CG b r).n = (keyData x C).n := rfl
  rcases CG.cnb_of_cedge (CG b r) hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [hn] at h <;> cases h <;>
    rcases CG.cedge_eq_some (CG b r) hs with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · unfold reprE CG.eslot
    split_ifs with h2 h3 <;> simp only [repE]
    · rw [headSide_emb]
      have := CG.ends_item (CG b r) e (by omega) h3
      simp only [hnI] at this
      simp only [this.1, decide_eq_true_eq]
      rw [if_neg (by omega)]
  · exfalso; exact CG.ends_ne (CG b r) e h1
  · exfalso; exact CG.ends_ne (CG b r) e h1.symm
  · unfold reprE CG.eslot
    split_ifs with h2 h3 <;> simp only [repE, ESlot.dual]
    · rw [headSide_emb]
      have := CG.ends_item (CG b r) e (by omega) h3
      simp only [hnI] at this
      simp only [this.2, decide_eq_true_eq]
      rw [if_pos (by omega)]

variable (S' : Finset (Fin (CG b r).nV)) {rw : PV x C b → List Bool}

/-- The half-edges at `emb a` towards `emb c` carry the edge `e`. -/
lemma halfE_edge (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) {a c : Fin (CG b r).nV}
    {e : Fin (CG b r).M1} (he : s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) {s : ESlot}
    (h : halfE (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) (emb hb hr c) s) :
    a ∈ S' ∧ CG.cnb (CG b r) a s = some c ∧ CG.cedge (CG b r) a s = some e ∧
      s.kind = (CG.eslot (CG b r) e).kind := by
  obtain ⟨ha, hn⟩ := (halfE_emb S' hc hg a c s).1 h
  exact ⟨ha, hn, slot_info hb hr hn he⟩

lemma fieldsR_edge (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) {a c : Fin (CG b r).nV}
    {e : Fin (CG b r).M1} (he : s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) {s : ESlot}
    (h : halfE (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) (emb hb hr c) s) :
    fieldsR (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) s =
      if (CG b r).IsCopy e then none else some (eiOf 𝔣 T tc e) := by
  obtain ⟨ha, -, hce, hk⟩ := halfE_edge S' hc hg he h
  rw [fieldsR_emb S' hc hg ha, hk]
  simp only [eslot_kind, eiAt, hce, Option.map_some]

lemma sym_swap {α : Type*} {a c u v : α} (h : s(a, c) = s(u, v)) : s(c, a) = s(u, v) :=
  Sym2.eq_swap.trans h

lemma fldF_copy (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) {a c : Fin (CG b r).nV}
    {e : Fin (CG b r).M1} (he : s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2))
    (hcp : (CG b r).IsCopy e) :
    fldF (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) (emb hb hr c) = none := by
  unfold fldF
  rw [dif_neg, dif_neg]
  · rintro ⟨s, h1, h2, -⟩
    have := (halfE_edge S' hc hg (sym_swap he) h1).2.2.2
    rw [this] at h2; exact h2 ((eslot_kind e).2 hcp)
  · rintro ⟨s, h1, h2, -⟩
    have := (halfE_edge S' hc hg he h1).2.2.2
    rw [this] at h2; exact h2 ((eslot_kind e).2 hcp)

/-- **The fields read at an edge that is not a copy edge.** -/
lemma fldF_edge (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) {a c : Fin (CG b r).nV}
    {e : Fin (CG b r).M1} (hn : NearE S' e) (he : s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2))
    (hcp : ¬ (CG b r).IsCopy e) :
    ∃ s0, fldF (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) (emb hb hr c) = some (s0, eiOf 𝔣 T tc e) ∧
      s0.kind = (CG.eslot (CG b r) e).kind := by
  unfold fldF
  by_cases h : ∃ s, halfE (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) (emb hb hr c) s ∧ s.kind ≠ 0 ∧
      (fieldsR (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) s).isSome
  · rw [dif_pos h, fieldsR_edge S' hc hg he h.choose_spec.1, if_neg hcp]
    exact ⟨_, rfl, (halfE_edge S' hc hg he h.choose_spec.1).2.2.2⟩
  rw [dif_neg h]
  by_cases h' : ∃ s, halfE (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr c) (emb hb hr a) s ∧ s.kind ≠ 0 ∧
      (fieldsR (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr c) s).isSome
  · rw [dif_pos h', fieldsR_edge S' hc hg (sym_swap he) h'.choose_spec.1, if_neg hcp]
    exact ⟨_, rfl, by rw [dual_kind]; exact (halfE_edge S' hc hg (sym_swap he) h'.choose_spec.1).2.2.2⟩
  exfalso
  have hk : (CG.eslot (CG b r) e).kind ≠ 0 := fun h0 => hcp ((eslot_kind e).1 h0)
  have hor : a ∈ S' ∨ c ∈ S' := by
    rcases hn with hn | hn <;> rcases sym2_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hn]
  rcases hor with ha | hc'
  · obtain ⟨s, hs1, hs2⟩ := exists_slot he
    have hh := (halfE_emb S' hc hg a c s).2 ⟨ha, hs1⟩
    have hks := (slot_info hb hr hs1 he).2
    refine h ⟨s, hh, hks ▸ hk, ?_⟩
    rw [fieldsR_edge S' hc hg he hh, if_neg hcp]; rfl
  · obtain ⟨s, hs1, hs2⟩ := exists_slot (sym_swap he)
    have hh := (halfE_emb S' hc hg c a s).2 ⟨hc', hs1⟩
    have hks := (slot_info hb hr hs1 (sym_swap he)).2
    refine h' ⟨s, hh, hks ▸ hk, ?_⟩
    rw [fieldsR_edge S' hc hg (sym_swap he) hh, if_neg hcp]; rfl

lemma near_cases {a c : Fin (CG b r).nV} {e : Fin (CG b r).M1} (hn : NearE S' e)
    (he : s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) : a ∈ S' ∨ c ∈ S' := by
  rcases hn with hn | hn <;> rcases sym2_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hn]

lemma halfE_exists (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) {a c : Fin (CG b r).nV}
    {e : Fin (CG b r).M1} (hn : NearE S' e) (he : s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) :
    (∃ s, halfE (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) (emb hb hr c) s) ∨
      (∃ s, halfE (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr c) (emb hb hr a) s) := by
  rcases near_cases S' hn he with ha | hc'
  · obtain ⟨s, hs1, -⟩ := exists_slot he
    exact Or.inl ⟨s, (halfE_emb S' hc hg a c s).2 ⟨ha, hs1⟩⟩
  · obtain ⟨s, hs1, -⟩ := exists_slot (sym_swap he)
    exact Or.inr ⟨s, (halfE_emb S' hc hg c a s).2 ⟨hc', hs1⟩⟩

lemma copyCond_edge (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) {a c : Fin (CG b r).nV}
    {e : Fin (CG b r).M1} (hn : NearE S' e) (he : s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) :
    ((∃ s, halfE (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) (emb hb hr c) s ∧ s.kind = 0) ∨
      (∃ s, halfE (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr c) (emb hb hr a) s ∧ s.kind = 0)) ↔
      (CG b r).IsCopy e := by
  constructor
  · rintro (⟨s, h, hk⟩ | ⟨s, h, hk⟩)
    · rw [(halfE_edge S' hc hg he h).2.2.2] at hk; exact (eslot_kind e).1 hk
    · rw [(halfE_edge S' hc hg (sym_swap he) h).2.2.2] at hk; exact (eslot_kind e).1 hk
  · intro hcp
    rcases halfE_exists S' hc hg hn he with ⟨s, h⟩ | ⟨s, h⟩
    · exact Or.inl ⟨s, h, by rw [(halfE_edge S' hc hg he h).2.2.2]; exact (eslot_kind e).2 hcp⟩
    · exact Or.inr ⟨s, h, by rw [(halfE_edge S' hc hg (sym_swap he) h).2.2.2]; exact (eslot_kind e).2 hcp⟩

lemma isCopyF_edge (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) {a c : Fin (CG b r).nV}
    {e : Fin (CG b r).M1} (hn : NearE S' e) (he : s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) :
    isCopyF (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) (emb hb hr c) ↔ (CG b r).IsCopy e :=
  copyCond_edge S' hc hg hn he

/-- **The weight read at an edge.** -/
lemma wtF_edge (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) {a c : Fin (CG b r).nV}
    {e : Fin (CG b r).M1} (hn : NearE S' e) (he : s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) :
    wtF (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) (emb hb hr c) = CopyData.weight 𝔣 e := by
  unfold wtF
  by_cases hcp : (CG b r).IsCopy e
  · rw [if_pos ((copyCond_edge S' hc hg hn he).2 hcp)]
    unfold CopyData.weight
    rw [if_pos (show (e : ℕ) < 2 * (CG b r).nI from hcp), DG_eq]
  · rw [if_neg (fun h => hcp ((copyCond_edge S' hc hg hn he).1 h))]
    obtain ⟨s0, hf, hk⟩ := fldF_edge S' hc hg hn he hcp
    rw [hf]
    simp only
    unfold CopyData.IsCopy at hcp
    unfold CopyData.weight
    rw [if_neg hcp]
    unfold CG.eslot at hk
    rw [if_neg hcp] at hk
    by_cases h3 : (e : ℕ) < 3 * (CG b r).nI
    · rw [if_pos h3] at hk
      rw [dif_pos h3, if_pos (by rw [hk]; rfl)]
      unfold eiOf
      simp only [dif_pos (show 2 * (CG b r).nI ≤ (e : ℕ) ∧ (e : ℕ) < 3 * (CG b r).nI by omega)]
      rfl
    · rw [if_neg h3] at hk
      rw [dif_neg h3, if_neg (by rw [hk]; simp [ESlot.kind])]

/-- **The rank read at an edge.** -/
lemma rkF_edge (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) {a c : Fin (CG b r).nV}
    {e : Fin (CG b r).M1} (hn : NearE S' e) (he : s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) :
    rkF (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) (emb hb hr c) = (emb hb hr (reprE e) : ℕ) := by
  unfold rkF
  by_cases h : ∃ s, halfE (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) (emb hb hr c) s
  · rw [dif_pos h]
    obtain ⟨-, hn', hce, -⟩ := halfE_edge S' hc hg he h.choose_spec
    rw [repE_edge hce hn']
  rw [dif_neg h]
  by_cases h' : ∃ s, halfE (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr c) (emb hb hr a) s
  · rw [dif_pos h']
    obtain ⟨-, hn', hce, -⟩ := halfE_edge S' hc hg (sym_swap he) h'.choose_spec
    rw [repE_edge hce hn']
  exfalso
  rcases halfE_exists S' hc hg hn he with h1 | h1
  · exact h h1
  · exact h' h1

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.fldF_edge
#print axioms PaperII.Batch8.G.BijG.wtF_edge
#print axioms PaperII.Batch8.G.BijG.rkF_edge
