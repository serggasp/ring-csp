import PaperII.Proofs.Enc8BijGMainO02

/-! `enc:bijection` (Part G), vertex part, onto: **the fields, tree edges and codes read off primary
fields.** For primary fields `pr y` at the vertices `emb y` of `Γ(𝔟,𝔯)` of the shapes of the
vertices, the designated end of every edge that is not a copy edge holds its fields (`ownE`); they
give fields `𝔣` (digits and bits of the items, bound records of the anchors), the edge set `T`
(the copy edges and the edges with membership `1`) and codes (`fOf`, `TOf`, `tcOf`). These are the
data whose primary fields are `pr` (`primD_dec`); the codes are valid, and (C1), (C2) give the
direction checks and allowed bound records. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

variable (pr : Fin (CG b r).nV → PrimG x C)

/-- The fields of an edge held by its designated end. -/
def ownE (e : Fin (CG b r).M1) : EI x C :=
  if h : ∃ y, desE hb hr y = some e then (pr h.choose).own else EI.dflt x C

/-- The item edge of an item. -/
def itemE (i : Fin (CG b r).nI) : Fin (CG b r).M1 :=
  ⟨2 * (CG b r).nI + i, by have := i.2; have := (CG b r).M1_eq; omega⟩

/-- **The fields read off primary fields.** -/
def fOf : (CG b r).Fields where
  j i := Fin.cast DG_eq (ownE hb hr pr (itemE i)).j
  b i := (ownE hb hr pr (itemE i)).b
  bdm v := (pr ((CG b r).anchor v)).bdm.map (Fin.cast DG_eq)
  bdp v := (pr ((CG b r).anchor v)).bdp.map (Fin.cast DG_eq)

/-- **The edge set read off primary fields**: copy edges and edges with membership `1`. -/
def TOf : Finset (Fin (CG b r).M1) :=
  univ.filter fun e => (CG b r).IsCopy e ∨ (ownE hb hr pr e).mb = true

/-- A default code. -/
def code0 : Codes.Code := ⟨0, true, []⟩

/-- **The codes read off primary fields.** -/
def tcOf (e : Fin (CG b r).M1) (_ : e ∉ TOf hb hr pr) : Codes.Code :=
  ((ownE hb hr pr e).code.map Subtype.val).getD code0

variable {hb hr pr}

lemma ownE_eq {y : Fin (CG b r).nV} {e : Fin (CG b r).M1} (h : desE hb hr y = some e) :
    ownE hb hr pr e = (pr y).own := by
  have hex : ∃ y, desE hb hr y = some e := ⟨y, h⟩
  unfold ownE
  rw [dif_pos hex, desE_inj hex.choose_spec h]

lemma desSlot_of_desE {y : Fin (CG b r).nV} (h : desE hb hr y = none) : desSlot (emb hb hr y) = none := by
  unfold desE at h
  cases hs : desSlot (emb hb hr y) with
  | none => rfl
  | some s =>
    rw [hs, Option.bind_some] at h
    have := (cedge_isSome_of_desSlot hb hr hs).1
    rw [h] at this; cases this

/-- The fields at a designated end are well formed for the slot. -/
lemma own_WF (hP : ∀ y, PrimShapeG (emb hb hr y) (pr y)) {y : Fin (CG b r).nV} {e : Fin (CG b r).M1}
    (h : desE hb hr y = some e) :
    ((pr y).own.code.isSome ↔ (pr y).own.mb = false) ∧
      (¬ (2 * (CG b r).nI ≤ (e : ℕ) ∧ (e : ℕ) < 3 * (CG b r).nI) → ((pr y).own.j : ℕ) = 0 ∧ (pr y).own.b = false) := by
  obtain ⟨s, hs, -, hnc, hy⟩ := desE_spec h
  have hW := (hP y).1
  rw [hs] at hW
  refine ⟨hW.1, fun hni => hW.2 ?_⟩
  unfold CopyData.IsCopy at hnc
  rcases hy with ⟨-, rfl⟩ | ⟨-, rfl, h3⟩
  · unfold CG.eslot; rw [if_neg hnc, if_neg (by omega)]; rfl
  · exact absurd (eslot_item h3) hni

lemma cast_cast_DG (j : Fin (DG x C)) : Fin.cast DG_eq.symm (Fin.cast (DG_eq (b := b) (r := r)) j) = j := by
  ext; simp

lemma mem_TOf {e : Fin (CG b r).M1} (hnc : ¬ (CG b r).IsCopy e) :
    e ∈ TOf hb hr pr ↔ (ownE hb hr pr e).mb = true := by
  unfold TOf; simp [hnc]

/-- **The data read off primary fields have these primary fields.** -/
theorem primD_dec (hP : ∀ y, PrimShapeG (emb hb hr y) (pr y)) (y : Fin (CG b r).nV) :
    primD hb hr (fOf hb hr pr) (TOf hb hr pr) (tcOf hb hr pr) y = pr y := by
  rcases hpy : pr y with ⟨own, bdm, bdp⟩
  have hown : (primD hb hr (fOf hb hr pr) (TOf hb hr pr) (tcOf hb hr pr) y).own = own := by
    have hp : (primD hb hr (fOf hb hr pr) (TOf hb hr pr) (tcOf hb hr pr) y).own =
        (recD hb hr (fOf hb hr pr) (TOf hb hr pr) (tcOf hb hr pr) y).own := by simp only [primD]
    rw [hp, own_recD]
    cases hd : desE hb hr y with
    | none =>
      have h0 := (hP y).1
      rw [desSlot_of_desE hd, hpy] at h0
      exact h0.symm
    | some e =>
      rw [Option.elim_some]
      obtain ⟨hWc, hWd⟩ := own_WF hP hd
      rw [hpy] at hWc hWd
      have hoe := ownE_eq (pr := pr) hd
      rw [hpy] at hoe
      obtain ⟨-, -, -, hnc, -⟩ := desE_spec hd
      obtain ⟨oj, ob, omb, ocd⟩ := own
      simp only at hWc hWd
      unfold eiOf
      simp only [EI.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · split_ifs with hi
        · simp only [fOf]
          have : itemE (b := b) (r := r) ⟨(e : ℕ) - 2 * (CG b r).nI, by omega⟩ = e := by
            ext; simp [itemE]; omega
          rw [this, hoe]
          ext; simp
        · ext; simp [(hWd hi).1]
      · split_ifs with hi
        · simp only [fOf]
          have : itemE (b := b) (r := r) ⟨(e : ℕ) - 2 * (CG b r).nI, by omega⟩ = e := by
            ext; simp [itemE]; omega
          rw [this, hoe]
        · exact (hWd hi).2.symm
      · have := mem_TOf (hb := hb) (hr := hr) (pr := pr) hnc
        rw [hoe] at this
        by_cases hm : e ∈ TOf hb hr pr
        · rw [decide_eq_true hm]; exact (this.1 hm).symm
        · rw [decide_eq_false hm]; simpa using mt this.2 hm
      · by_cases hT : e ∈ TOf hb hr pr
        · rw [dif_neg (not_not.2 hT)]
          rw [mem_TOf hnc, hoe] at hT
          simp only at hT
          rw [hT] at hWc
          cases ocd with
          | none => rfl
          | some _ => simp at hWc
        · rw [dif_pos hT]
          have hmb : omb = false := by
            rw [mem_TOf hnc, hoe] at hT; simpa using hT
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hWc.2 hmb)
          subst hc
          have htc : tcOf hb hr pr e hT = c.1 := by
            unfold tcOf; rw [hoe]; rfl
          rw [dif_pos (by rw [htc]; exact c.2)]
          simp only [htc]
  have hbd : (primD hb hr (fOf hb hr pr) (TOf hb hr pr) (tcOf hb hr pr) y).bdm = bdm ∧
      (primD hb hr (fOf hb hr pr) (TOf hb hr pr) (tcOf hb hr pr) y).bdp = bdp := by
    change bdmOf (fOf hb hr pr) y = bdm ∧ bdpOf (fOf hb hr pr) y = bdp
    unfold bdmOf bdpOf
    by_cases hy : (y : ℕ) < (CG b r).n
    · rw [dif_pos hy, dif_pos hy]
      have ha : (CG b r).anchor ⟨y, hy⟩ = y := by ext; rfl
      cases bdm <;> cases bdp <;> simp [fOf, ha, hpy]
    · rw [dif_neg hy, dif_neg hy]
      have hk : pKind (emb hb hr y) ≠ 0 := fun h => hy ((pKind_emb_eq0 hb hr y).1 h)
      have := (hP y).2 hk
      rw [hpy] at this
      exact ⟨this.1.symm, this.2.symm⟩
  rcases hq : primD hb hr (fOf hb hr pr) (TOf hb hr pr) (tcOf hb hr pr) y with ⟨o', m', p'⟩
  rw [hq] at hown hbd
  simp only at hown hbd
  rw [hown, hbd.1, hbd.2]

/-- **The codes read off primary fields are valid.** -/
theorem codesOK_dec (hP : ∀ y, PrimShapeG (emb hb hr y) (pr y)) :
    CodesOK (TOf hb hr pr) (tcOf hb hr pr) := by
  intro e hT
  have hnc : ¬ (CG b r).IsCopy e := fun hc => hT (by unfold TOf; simp [hc])
  obtain ⟨y, hy⟩ := desE_surj (hb := hb) (hr := hr) hnc
  have hoe := ownE_eq (pr := pr) hy
  have hmb : (pr y).own.mb = false := by
    rw [mem_TOf hnc, hoe] at hT; simpa using hT
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((own_WF hP hy).1.2 hmb)
  have htc : tcOf hb hr pr e hT = c.1 := by unfold tcOf; rw [hoe, hc]; rfl
  rw [htc]
  have := c.2
  rw [mem_codeSet_iff] at this
  unfold wN at this
  exact this

/-- **(C1) gives the direction checks.** -/
theorem dir_dec (h12 : ∀ y, VChecks12G b (emb hb hr y) (pr y)) : (fOf hb hr pr).Dir := by
  intro i hi
  have hnc : ¬ (CG b r).IsCopy (itemE i) := by unfold CopyData.IsCopy itemE; simp
  obtain ⟨y, hy⟩ := desE_surj (hb := hb) (hr := hr) hnc
  change (ownE hb hr pr (itemE i)).b = false
  rw [ownE_eq hy]
  obtain ⟨s, hs, -, -, hyy⟩ := desE_spec hy
  have h1 : 2 * (CG b r).nI ≤ (itemE (b := b) (r := r) i : ℕ) := by simp [itemE]
  have h2 : (itemE (b := b) (r := r) i : ℕ) < 3 * (CG b r).nI := by simp [itemE]; omega
  obtain ⟨e1, e2⟩ := CG.ends_item (CG b r) (itemE i) h1 h2
  have hyv : (y : ℕ) = (keyData x C).n + 2 * i ∨ (y : ℕ) = (keyData x C).n + 2 * i + 1 := by
    have hie : (itemE (b := b) (r := r) i : ℕ) - 2 * (CG b r).nI = i := by simp [itemE]
    rw [hie] at e1 e2
    rcases hyy with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · left; exact e1
    · right; exact e2
  have hk : pKind (emb hb hr y) = 2 := by
    rw [pKind_emb, nPerm_CG] at *
    rw [if_neg (by omega), if_neg (by omega)]
  exact ((h12 y).c1 s hs).1 hk

/-- **(C2) gives allowed bound records.** -/
theorem allowed_dec (h12 : ∀ y, VChecks12G b (emb hb hr y) (pr y)) : (fOf hb hr pr).Allowed := by
  intro v
  set y := (CG b r).anchor v
  have hyv : (y : ℕ) < (keyData x C).n := v.2
  have hk := (pKind_emb_anchor hb hr hyv).1
  have ht : pTask (emb hb hr y) = v := by
    rw [pTask_emb]; unfold CopyData.task; rw [dif_pos (show (y : ℕ) < (CG b r).n from hyv)]; rfl
  obtain ⟨c2a, c2b⟩ := (h12 y).c2 hk
  rw [ht] at c2a c2b
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · change (pr y).bdm.map (Fin.cast DG_eq) = some j at hj
    obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.1 hj
    have := c2a j' hj'
    unfold CopyData.dig
    simp only [Fin.coe_cast]
    rw [← DG_eq (b := b) (r := r)]
    exact this
  · change (pr y).bdp.map (Fin.cast DG_eq) = some j at hj
    obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.1 hj
    have := c2b j' hj'
    unfold CopyData.dig
    simp only [Fin.coe_cast]
    rw [← DG_eq (b := b) (r := r)]
    exact this

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.primD_dec
#print axioms PaperII.Batch8.G.BijG.codesOK_dec
#print axioms PaperII.Batch8.G.BijG.dir_dec
#print axioms PaperII.Batch8.G.BijG.allowed_dec
