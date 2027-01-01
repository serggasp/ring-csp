import PaperII.Proofs.Enc8BijGMainS02

/-! `enc:bijection` (Part G), vertex part: **genuine records of a set of vertices.** For a set
`S'` of vertices of `Γ(𝔟,𝔯)` with image `S` in `V^pot(𝔟)` and words `r` that are the record words
`recW` on `S`, the record data read by `viewG` (`ddG`) are `recD a` at `emb a` for `a ∈ S'`
(`ddG_emb`) and nothing elsewhere; a half-edge read from these records is a slot of `a ∈ S'` and
its neighbour in `Γ(𝔟,𝔯)` (`halfE_emb`), and the fields read at a slot of kind `≠ 0` are those
of the edge at the slot (`fieldsAt_recD`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

/-! ### Fields at the slots of genuine record data -/

lemma kind_ne0_cases {s : ESlot} (h : s.kind ≠ 0) : s = .item ∨ s = .dumL ∨ s = .dumR := by
  cases s <;> simp_all [ESlot.kind]

lemma des_or_inc {y : Fin (CG b r).nV} {s : ESlot} (hk : s.kind ≠ 0)
    (hs : (CG.cedge (CG b r) y s).isSome) :
    desSlot (emb hb hr y) = some s ∨ incSlot (emb hb hr y) = some s := by
  have hkind := pKind_emb hb hr y
  rcases kind_ne0_cases hk with rfl | rfl | rfl
  · simp only [CG.cedge] at hs
    split_ifs at hs with h1
    · have h1' : (keyData x C).n ≤ (y : ℕ) := h1
      rw [if_neg (by omega)] at hkind
      by_cases hd : (pKind (emb hb hr y) = 1 ∧ pA (emb hb hr y) % 2 = 0) ∨ IsIssuerPort (emb hb hr y)
      · left; unfold desSlot; rw [if_pos hd]
      · right; unfold incSlot; rw [if_pos]
        simp only [not_or, not_and] at hd
        by_cases h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r'
        · rw [if_pos h2] at hkind
          left; exact ⟨hkind, by have := hd.1 hkind; omega⟩
        · rw [if_neg h2] at hkind
          right; exact ⟨hkind, hd.2⟩
    · cases hs
  · simp only [CG.cedge] at hs
    split_ifs at hs with h1
    · right
      have hk0 := (pKind_emb_eq0 hb hr y).2 h1.1
      unfold incSlot
      rw [if_neg (by rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega), if_pos ⟨hk0, by rw [pA_emb_anchor hb hr h1.1]; exact h1.2⟩]
    · cases hs
  · simp only [CG.cedge] at hs
    split_ifs at hs with h1
    · left
      have hy : (y : ℕ) < (keyData x C).n := by have : (CG b r).n = (keyData x C).n := rfl; omega
      have hk0 := (pKind_emb_eq0 hb hr y).2 hy
      unfold desSlot
      rw [if_neg (by rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega), if_pos ⟨hk0, by rw [pA_emb_anchor hb hr hy]; exact h1⟩]
    · cases hs

lemma desSlot_kind {z : PV x C b} {s : ESlot} (h : desSlot z = some s) : s.kind ≠ 0 := by
  unfold desSlot at h; split_ifs at h <;> cases h <;> simp [ESlot.kind]

lemma incSlot_kind {z : PV x C b} {s : ESlot} (h : incSlot z = some s) : s.kind ≠ 0 := by
  unfold incSlot at h; split_ifs at h <;> cases h <;> simp [ESlot.kind]

/-- **The fields at a slot of genuine record data**: those of the edge at the slot (none at a
copy slot). -/
lemma fieldsAt_recD (y : Fin (CG b r).nV) (s : ESlot) :
    (recD hb hr 𝔣 T tc y).fieldsAt s = if s.kind = 0 then none else eiAt 𝔣 T tc y s := by
  unfold RecDG.fieldsAt
  by_cases hk : s.kind = 0
  · rw [if_pos hk, if_neg (fun h => desSlot_kind h hk), if_neg (fun h => incSlot_kind h hk)]
  rw [if_neg hk]
  by_cases hd : desSlot (emb hb hr y) = some s
  · rw [if_pos hd, recD_fieldsAt_des hb hr hd]
    obtain ⟨he, -⟩ := cedge_isSome_of_desSlot hb hr hd
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 he
    simp only [eiAt, he, Option.map_some, Option.getD_some]
  · rw [if_neg hd]
    by_cases hi : incSlot (emb hb hr y) = some s
    · rw [if_pos hi, recD_inc hb hr hi]
    · rw [if_neg hi]
      cases hc : CG.cedge (CG b r) y s with
      | none => simp only [eiAt, hc, Option.map_none]
      | some e =>
        exfalso
        rcases des_or_inc (hb := hb) (hr := hr) hk (by rw [hc]; rfl) with h | h
        · exact hd h
        · exact hi h

/-! ### The record data read from genuine record words -/

variable (hb hr) in
/-- The record data that `viewG` reads from words `rw` on a set `S`. -/
def ddG (S : Finset (PV x C b)) (rw : PV x C b → List Bool) : (y : PV x C b) → Option (RecDG b y) :=
  fun y => if y ∈ S then decRecG y (rw y) else none

variable (S' : Finset (Fin (CG b r).nV)) {rw : PV x C b → List Bool}

/-- Words that are the genuine record words on the image of `S'`. -/
def GenW (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1)) (tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code)
    (S' : Finset (Fin (CG b r).nV)) (rw : PV x C b → List Bool) : Prop :=
  ∀ a ∈ S', rw (emb hb hr a) = recWordG (emb hb hr a) (recD hb hr 𝔣 T tc a)

lemma mem_smE {a : Fin (CG b r).nV} : emb hb hr a ∈ Tr.sm (embO hb hr) S' ↔ a ∈ S' := by
  have := Tr.mem_sm (e := embO hb hr) (S := S') (a := a)
  simpa using this

lemma mem_smE' {z : PV x C b} : z ∈ Tr.sm (embO hb hr) S' ↔ ∃ a ∈ S', emb hb hr a = z := by
  have := Tr.mem_sm' (e := embO hb hr) (S := S') (z := z)
  simpa using this

lemma ddG_emb (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) (a : Fin (CG b r).nV) :
    ddG (Tr.sm (embO hb hr) S') rw (emb hb hr a) = if a ∈ S' then some (recD hb hr 𝔣 T tc a) else none := by
  unfold ddG
  by_cases ha : a ∈ S'
  · rw [if_pos ((mem_smE S').2 ha), if_pos ha, hg a ha]
    exact decRecG_recWordG (recD_WF hb hr hc a) (recD_full hb hr 𝔣 T tc a)
  · rw [if_neg (fun h => ha ((mem_smE S').1 h)), if_neg ha]

lemma ddG_some {z : PV x C b} {d : RecDG b z} (h : ddG (Tr.sm (embO hb hr) S') rw z = some d) :
    ∃ a ∈ S', emb hb hr a = z := by
  unfold ddG at h
  split_ifs at h with h1
  exact (mem_smE' S').1 h1

lemma ddG_all (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) :
    ∀ y ∈ Tr.sm (embO hb hr) S', (decRecG y (rw y)).isSome := by
  intro y hy
  obtain ⟨a, ha, rfl⟩ := (mem_smE' S').1 hy
  have := ddG_emb S' hc hg a
  unfold ddG at this
  rw [if_pos hy, if_pos ha] at this
  rw [this]; rfl

/-- **A half-edge read from genuine records** is a slot of a vertex of `S'` and its neighbour. -/
lemma halfE_iff (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) (z w : PV x C b) (s : ESlot) :
    halfE (ddG (Tr.sm (embO hb hr) S') rw) z w s ↔
      ∃ a ∈ S', emb hb hr a = z ∧ ∃ c, CG.cnb (CG b r) a s = some c ∧ emb hb hr c = w := by
  constructor
  · rintro ⟨d, hd, hs, hn⟩
    obtain ⟨a, ha, rfl⟩ := ddG_some S' hd
    rw [ddG_emb S' hc hg a, if_pos ha] at hd
    cases hd
    simp only [recD, nbE] at hn
    obtain ⟨c, hc', rfl⟩ := Option.map_eq_some_iff.1 hn
    exact ⟨a, ha, rfl, c, hc', rfl⟩
  · rintro ⟨a, ha, rfl, c, hc', rfl⟩
    refine ⟨recD hb hr 𝔣 T tc a, by rw [ddG_emb S' hc hg a, if_pos ha], ?_, ?_⟩
    · exact slot_mem hb hr (by rw [hc']; rfl)
    · simp only [recD, nbE, hc', Option.map_some]

lemma fieldsR_emb (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) {a : Fin (CG b r).nV} (ha : a ∈ S')
    (s : ESlot) :
    fieldsR (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) s =
      if s.kind = 0 then none else eiAt 𝔣 T tc a s := by
  unfold fieldsR
  rw [ddG_emb S' hc hg a, if_pos ha, Option.bind_some, fieldsAt_recD]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.fieldsAt_recD
#print axioms PaperII.Batch8.G.BijG.halfE_iff
