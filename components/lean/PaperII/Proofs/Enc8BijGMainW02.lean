import PaperII.Proofs.Enc8BijGMainW01
import PaperII.Proofs.Enc8BijGMainV06
import PaperII.Proofs.Enc8BijGTrSet

/-! `enc:bijection` (Part G), vertex part, records: **the record data of a vertex datum.** For
`𝔯 ∈ 𝓡_𝔟`, fields `𝔣`, an edge set `T` and codes `c_e` for the edges outside `T`, the record data
at the potential vertex `emb y` of a vertex `y` of `Γ(𝔟,𝔯)` (`recD`) hold the fields of the edge
of which `emb y` is the designated end (`desSlot`), the fields of the edge of which it is the
other end (`incSlot`), the bound records of an anchor and, at every slot, the image of the
neighbour of `y` at the slot (`nbE`). The fields of an edge (`eiOf`) are its digit and bit (item
edges), its membership in `T` and its code. These record data are well formed (`recD_WF`): the
slots used lie in `slotsOf (emb y)`, and the listed neighbours are neighbours in `Γ^pot(𝔟)`
(`Γ(𝔟,𝔯) ⊆ Γ^pot(𝔟)`, `emb_adj`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

/-! ### Slots of embedded vertices -/

/-- The image of the neighbour of `y` at a slot. -/
def nbE (y : Fin (CG b r).nV) (s : ESlot) : Option (PV x C b) := (CG.cnb (CG b r) y s).map (emb hb hr)

lemma pA_emb_anchor {y : Fin (CG b r).nV} (h : (y : ℕ) < (keyData x C).n) : pA (emb hb hr y) = y :=
  (pKind_emb_anchor hb hr h).2

lemma pKind_emb_eq0 (y : Fin (CG b r).nV) : pKind (emb hb hr y) = 0 ↔ (y : ℕ) < (keyData x C).n := by
  rw [pKind_emb]; split_ifs <;> simp_all

/-- A used slot of `y` is a slot of `emb y`. -/
lemma slot_mem {y : Fin (CG b r).nV} {s : ESlot} (h : (CG.cnb (CG b r) y s).isSome) :
    s ∈ slotsOf b (emb hb hr y) := by
  have hn : (CG b r).n = (keyData x C).n := rfl
  unfold slotsOf
  cases s with
  | prevC =>
    simp only [CG.cnb] at h
    split_ifs at h with hy
    · rw [if_neg (by rw [pKind_emb_eq0]; omega)]; simp
    · cases h
  | nextC => split_ifs <;> simp
  | item =>
    simp only [CG.cnb] at h
    split_ifs at h with hy
    · rw [if_neg (by rw [pKind_emb_eq0]; omega)]; simp
    · cases h
  | dumL =>
    simp only [CG.cnb] at h
    split_ifs at h with hy
    · have h0 : (y : ℕ) < (keyData x C).n := hy.1
      rw [if_pos ((pKind_emb_eq0 hb hr y).2 h0), pA_emb_anchor hb hr h0, if_pos hy.2]; simp
    · cases h
  | dumR =>
    simp only [CG.cnb] at h
    split_ifs at h with hy
    · have h0 : (y : ℕ) < (keyData x C).n := by omega
      rw [if_pos ((pKind_emb_eq0 hb hr y).2 h0), pA_emb_anchor hb hr h0, if_pos (show (y : ℕ) + 1 <
        (keyData x C).n from hy)]; simp
    · cases h

lemma nbE_none {y : Fin (CG b r).nV} {s : ESlot} (h : s ∉ slotsOf b (emb hb hr y)) : nbE hb hr y s = none := by
  unfold nbE
  cases hc : CG.cnb (CG b r) y s with
  | none => rfl
  | some c => exact absurd (slot_mem hb hr (by rw [hc]; rfl)) h

/-- The listed neighbours are neighbours in `Γ^pot(𝔟)`. -/
lemma nbE_adj {y : Fin (CG b r).nV} {s : ESlot} {w : PV x C b} (h : nbE hb hr y s = some w) :
    (potGr b).Adj (emb hb hr y) w := by
  unfold nbE at h
  cases hc : CG.cnb (CG b r) y s with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h; cases h
    exact emb_adj hb hr ((CG.gam_adj_iff_cnb (CG b r) y c).2 ⟨s, hc⟩)

/-! ### Designated and incoming slots of embedded vertices -/

lemma cedge_isSome_of_desSlot {y : Fin (CG b r).nV} {s : ESlot} (h : desSlot (emb hb hr y) = some s) :
    (CG.cedge (CG b r) y s).isSome ∧ (s = .item ∨ s = .dumR) := by
  have hn : (CG b r).n = (keyData x C).n := rfl
  unfold desSlot at h
  split_ifs at h with h1 h2
  · cases h
    have hy : (keyData x C).n ≤ (y : ℕ) := by
      by_contra hy; simp only [not_le] at hy
      have := (pKind_emb_eq0 hb hr y).2 hy
      rcases h1 with h1 | h1
      · omega
      · have := h1.1; omega
    simp only [CG.cedge]; rw [dif_pos (by omega)]; exact ⟨rfl, by simp⟩
  · cases h
    have hy := (pKind_emb_eq0 hb hr y).1 h2.1
    rw [pA_emb_anchor hb hr hy] at h2
    simp only [CG.cedge]; rw [dif_pos (show (y : ℕ) + 1 < (CG b r).n by omega)]
    exact ⟨rfl, by simp⟩

lemma cedge_isSome_of_incSlot {y : Fin (CG b r).nV} {s : ESlot} (h : incSlot (emb hb hr y) = some s) :
    (CG.cedge (CG b r) y s).isSome ∧ (s = .item ∨ s = .dumL) := by
  have hn : (CG b r).n = (keyData x C).n := rfl
  unfold incSlot at h
  split_ifs at h with h1 h2
  · cases h
    have hy : (keyData x C).n ≤ (y : ℕ) := by
      by_contra hy; simp only [not_le] at hy
      have := (pKind_emb_eq0 hb hr y).2 hy
      rcases h1 with h1 | h1
      · omega
      · have := h1.1; omega
    simp only [CG.cedge]; rw [dif_pos (by omega)]; exact ⟨rfl, by simp⟩
  · cases h
    have hy := (pKind_emb_eq0 hb hr y).1 h2.1
    rw [pA_emb_anchor hb hr hy] at h2
    simp only [CG.cedge]; rw [dif_pos (show (y : ℕ) < (CG b r).n ∧ 0 < (y : ℕ) by omega)]
    exact ⟨rfl, by simp⟩

/-! ### Fields of edges and record data -/

variable {hb hr}

/-- **The fields of an edge** for fields `𝔣`, edge set `T` and codes: digit and bit of an item
edge (digit `0`, bit `0` otherwise), membership in `T`, and the code if not in `T`. -/
def eiOf (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code) (e : Fin (CG b r).M1) : EI x C :=
  ⟨if h : 2 * (CG b r).nI ≤ (e : ℕ) ∧ (e : ℕ) < 3 * (CG b r).nI then
      Fin.cast DG_eq.symm (𝔣.j ⟨(e : ℕ) - 2 * (CG b r).nI, by omega⟩) else ⟨0, DG_pos x C⟩,
    if h : 2 * (CG b r).nI ≤ (e : ℕ) ∧ (e : ℕ) < 3 * (CG b r).nI then
      𝔣.b ⟨(e : ℕ) - 2 * (CG b r).nI, by omega⟩ else false,
    decide (e ∈ T),
    if h : e ∉ T then (if hv : tc e h ∈ Batch7.PF.codeSet (wN x C) then some ⟨_, hv⟩ else none)
      else none⟩

/-- Valid codes: of width `w_ν^G` at every edge outside `T`. -/
def CodesOK (T : Finset (Fin (CG b r).M1)) (tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code) : Prop :=
  ∀ e h, (tc e h).Valid (wNu (keyData x C) (params x))

lemma eiOf_code_isSome {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
    {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code} (hc : CodesOK T tc) (e : Fin (CG b r).M1) :
    ((eiOf 𝔣 T tc e).code.isSome ↔ (eiOf 𝔣 T tc e).mb = false) := by
  unfold eiOf
  simp only
  by_cases hT : e ∈ T
  · simp [hT]
  · have hv : tc e hT ∈ Batch7.PF.codeSet (wN x C) := by
      rw [mem_codeSet_iff]; unfold wN; exact hc e hT
    simp [hT, hv]

lemma eiOf_dummy {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
    {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code} {e : Fin (CG b r).M1}
    (he : 3 * (CG b r).nI ≤ (e : ℕ)) :
    ((eiOf 𝔣 T tc e).j : ℕ) = 0 ∧ (eiOf 𝔣 T tc e).b = false := by
  unfold eiOf; simp only; rw [dif_neg (by omega), dif_neg (by omega)]; exact ⟨rfl, rfl⟩

lemma cedge_dum {y : Fin (CG b r).nV} {s : ESlot} {e : Fin (CG b r).M1} (hs : s = .dumL ∨ s = .dumR)
    (h : CG.cedge (CG b r) y s = some e) : 3 * (CG b r).nI ≤ (e : ℕ) := by
  rcases hs with rfl | rfl <;> simp only [CG.cedge] at h <;> split_ifs at h <;> cases h <;> simp

lemma eiOf_WF {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
    {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code} (hc : CodesOK T tc) {y : Fin (CG b r).nV}
    {s : ESlot} {e : Fin (CG b r).M1} (h : CG.cedge (CG b r) y s = some e) : (eiOf 𝔣 T tc e).WF s := by
  refine ⟨eiOf_code_isSome hc e, fun hk => ?_⟩
  have hs : s = .dumL ∨ s = .dumR := by cases s <;> simp_all [ESlot.kind]
  exact eiOf_dummy (cedge_dum hs h)

variable (hb hr)

/-- The fields of the edge at a slot of `y`. -/
def eiAt (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code) (y : Fin (CG b r).nV) (s : ESlot) : Option (EI x C) :=
  (CG.cedge (CG b r) y s).map (eiOf 𝔣 T tc)

/-- The bound record `bd^-` of an anchor. -/
def bdmOf (𝔣 : (CG b r).Fields) (y : Fin (CG b r).nV) : Option (Fin (DG x C)) :=
  if h : (y : ℕ) < (CG b r).n then (𝔣.bdm ⟨y, h⟩).map (Fin.cast DG_eq.symm) else none

/-- The bound record `bd^+` of an anchor. -/
def bdpOf (𝔣 : (CG b r).Fields) (y : Fin (CG b r).nV) : Option (Fin (DG x C)) :=
  if h : (y : ℕ) < (CG b r).n then (𝔣.bdp ⟨y, h⟩).map (Fin.cast DG_eq.symm) else none

/-- **The record data at `emb y`.** -/
def recD (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code) (y : Fin (CG b r).nV) : RecDG b (emb hb hr y) :=
  ⟨match desSlot (emb hb hr y) with
    | some s => (eiAt 𝔣 T tc y s).getD (EI.dflt x C)
    | none => EI.dflt x C,
   match incSlot (emb hb hr y) with
    | some s => eiAt 𝔣 T tc y s
    | none => none,
   bdmOf 𝔣 y, bdpOf 𝔣 y, nbE hb hr y⟩

/-- **The record data are well formed.** -/
theorem recD_WF {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
    {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code} (hc : CodesOK T tc) (y : Fin (CG b r).nV) :
    (recD hb hr 𝔣 T tc y).WF := by
  refine ⟨?_, ?_, ?_, fun s hs => nbE_none hb hr hs, fun s w h => nbE_adj hb hr h⟩
  · simp only [recD]
    cases hd : desSlot (emb hb hr y) with
    | none => rfl
    | some s =>
      simp only
      obtain ⟨hs, -⟩ := cedge_isSome_of_desSlot hb hr hd
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hs
      simp only [eiAt, he, Option.map_some, Option.getD_some]
      exact eiOf_WF hc he
  · simp only [recD]
    cases hd : incSlot (emb hb hr y) with
    | none => rfl
    | some s =>
      simp only
      obtain ⟨hs, -⟩ := cedge_isSome_of_incSlot hb hr hd
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨eiOf 𝔣 T tc e, by simp only [eiAt, he, Option.map_some], eiOf_WF hc he⟩
  · intro hk
    have hy : ¬ (y : ℕ) < (CG b r).n := fun h => hk ((pKind_emb_eq0 hb hr y).2 h)
    simp [recD, bdmOf, bdpOf, dif_neg hy]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.recD_WF
