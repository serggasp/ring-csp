import PaperII.Proofs.Enc8BijGMainS06

/-! `enc:bijection` (Part G), vertex part: **the view of genuine records.** For a set `S'` of
vertices of `Γ(𝔟,𝔯)` and the genuine record words on its image `S`, `viewG S` is defined, its
graph consists of the images of the edges of `Γ(𝔟,𝔯)` with an end in `S'`, its tree graph of
those in `T`, the priorities of these edges are those of the frame `frD 𝔣`, the masses are the
masses of `V^pot(𝔟)`, the pins at `S` those of `frD 𝔣`, and the codes those of `(T, tc)`
(`viewG_gen`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

variable (S' : Finset (Fin (CG b r).nV)) {rw : PV x C b → List Bool}

lemma copy_mem (hT : T ∈ CopyData.STC (CG b r)) {e : Fin (CG b r).M1} (h : (CG b r).IsCopy e) : e ∈ T :=
  (Finset.mem_filter.1 hT).2.1 (by simp [CopyData.copyEdges, h])

lemma inTF_edge (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) (hg : GenW hb hr 𝔣 T tc S' rw)
    {a c : Fin (CG b r).nV} {e : Fin (CG b r).M1} (hn : NearE S' e)
    (he : s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) :
    inTF (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) (emb hb hr c) ↔ e ∈ T := by
  unfold inTF
  rw [isCopyF_edge S' hc hg hn he]
  by_cases hcp : (CG b r).IsCopy e
  · simp only [hcp, true_or, copy_mem hT hcp]
  · obtain ⟨s0, hf, -⟩ := fldF_edge S' hc hg hn he hcp
    simp only [hcp, false_or, hf, Option.some.injEq, exists_eq_left']
    simp [eiOf]

lemma adjF_symm (dd : (y : PV x C b) → Option (RecDG b y)) (z w : PV x C b) : adjF dd z w ↔ adjF dd w z := by
  unfold adjF; constructor <;> rintro ⟨s, h | h⟩ <;> exact ⟨s, by tauto⟩

lemma ne_of_edge {a c : Fin (CG b r).nV} {e : Fin (CG b r).M1}
    (he : s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) : emb hb hr a ≠ emb hb hr c := by
  rw [Ne, emb_eq_iff]
  rintro rfl
  rcases sym2_cases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact CG.ends_ne (CG b r) e (h1.symm.trans h2)
  · exact CG.ends_ne (CG b r) e (h2.symm.trans h1)

lemma anchorPins_eq (a : Fin (CG b r).nV) (ha : (a : ℕ) < (keyData x C).n) :
    anchorPins (b := b) (pTask (emb hb hr a)) (bdmOf 𝔣 a) (bdpOf 𝔣 a) = CopyData.pins 𝔣 a := by
  have ht : pTask (emb hb hr a) = ⟨a, ha⟩ := by
    rw [pTask_emb]; exact Fin.ext (task_lt' ha)
  rw [ht]
  have ha' : (a : ℕ) < (CG b r).n := ha
  unfold CopyData.pins
  rw [dif_pos ha']
  unfold anchorPins bdmOf bdpOf
  rw [dif_pos ha', dif_pos ha']
  have hD : DG x C = (CG b r).D := DG_eq
  have e1 : ∀ (o : Option (Fin (CG b r).D)) (h : (CG b r).D = DG x C),
      (o.map (Fin.cast h)).elim (DG x C + 1) (fun j => (j : ℕ) + 1) = o.elim ((CG b r).D + 1) (fun j => (j : ℕ) + 1) := by
    intro o h; rcases o with _ | j
    · simp [hD]
    · rfl
  have e2 : ∀ (o : Option (Fin (CG b r).D)) (h : (CG b r).D = DG x C) (bb : Bool),
      (o.map (Fin.cast h)).elim ∅ (fun j => {((j : ℕ) + 1, bb)}) =
        o.elim (∅ : Finset (ℕ × Bool)) (fun j => {((j : ℕ) + 1, bb)}) := by
    intro o h bb; rcases o with _ | j <;> rfl
  simp only []
  rw [e1, e1, e2, e2]
  simp only [hD]
  rfl

set_option maxHeartbeats 1600000 in
/-- **The view of genuine records.** -/
theorem viewG_gen (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) (hg : GenW hb hr 𝔣 T tc S' rw) :
    ∃ vw, viewG (Tr.sm (embO hb hr) S') rw = some vw ∧
      (∀ z w, vw.gr.Adj z w → ∃ a c, emb hb hr a = z ∧ emb hb hr c = w) ∧
      (∀ a c, vw.gr.Adj (emb hb hr a) (emb hb hr c) ↔
        ∃ e, NearE S' e ∧ s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) ∧
      (∀ a c, vw.grT.Adj (emb hb hr a) (emb hb hr c) ↔
        ∃ e ∈ T, NearE S' e ∧ s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) ∧
      (∀ e, NearE S' e →
        vw.fr.prio s(emb hb hr ((CG b r).ends e).1, emb hb hr ((CG b r).ends e).2) = prioD hb hr 𝔣 e) ∧
      vw.fr.mass = pMass ∧
      (∀ a ∈ S', vw.fr.pins (emb hb hr a) = (frD hb hr 𝔣).pins a) ∧
      (∀ e a c, NearE S' e → s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2) →
        vw.code (emb hb hr a) (emb hb hr c) = (eiOf 𝔣 T tc e).code) := by
  set dd := ddG (Tr.sm (embO hb hr) S') rw with hdd
  refine ⟨vwOf dd, viewG_eq _ _ (ddG_all S' hc hg), ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro z w h
    rw [vwOf, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact adjF_range S' hc hg h
    · obtain ⟨a, c, h1, h2⟩ := adjF_range S' hc hg h
      exact ⟨c, a, h2, h1⟩
  · intro a c
    rw [vwOf, SimpleGraph.fromRel_adj, adjF_symm dd (emb hb hr c), or_self, adjF_emb S' hc hg]
    constructor
    · exact fun h => h.2
    · rintro ⟨e, hn, he⟩
      exact ⟨ne_of_edge he, e, hn, he⟩
  · intro a c
    rw [vwOf, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · obtain ⟨e, hn, he⟩ := (adjF_emb S' hc hg a c).1 h1
        exact ⟨e, (inTF_edge S' hc hT hg hn he).1 h2, hn, he⟩
      · obtain ⟨e, hn, he⟩ := (adjF_emb S' hc hg c a).1 h1
        exact ⟨e, (inTF_edge S' hc hT hg hn he).1 h2, hn, sym_swap he⟩
    · rintro ⟨e, heT, hn, he⟩
      exact ⟨ne_of_edge he, Or.inl ⟨(adjF_emb S' hc hg a c).2 ⟨e, hn, he⟩,
        (inTF_edge S' hc hT hg hn he).2 heT⟩⟩
  · intro e hn
    show toLex (min (wtF dd _ _) (wtF dd _ _), min (rkF dd _ _) (rkF dd _ _)) = _
    rw [wtF_edge S' hc hg hn rfl, wtF_edge S' hc hg hn Sym2.eq_swap, rkF_edge S' hc hg hn rfl,
      rkF_edge S' hc hg hn Sym2.eq_swap, min_self, min_self]
    rfl
  · intro a ha
    show pinsF dd (emb hb hr a) = CopyData.pins 𝔣 a
    unfold pinsF
    rw [hdd, ddG_emb S' hc hg a, if_pos ha]
    simp only
    by_cases h0 : (a : ℕ) < (keyData x C).n
    · rw [if_pos ((pKind_emb_eq0 hb hr a).2 h0)]
      exact anchorPins_eq a h0
    · rw [if_neg (fun h => h0 ((pKind_emb_eq0 hb hr a).1 h)), fieldsAt_recD, if_neg (by simp [ESlot.kind])]
      have h0' : (CG b r).n ≤ (a : ℕ) := by have : (CG b r).n = (keyData x C).n := rfl; omega
      unfold CopyData.pins
      rw [dif_neg (by omega)]
      simp only [eiAt, CG.cedge, dif_pos h0', Option.map_some, Option.getD_some]
      have hi : 2 * (CG b r).nI ≤ 2 * (CG b r).nI + ((a : ℕ) - (CG b r).n) / 2 ∧
          2 * (CG b r).nI + ((a : ℕ) - (CG b r).n) / 2 < 3 * (CG b r).nI := by
        have := a.2; have := CopyData.nV_eq (CG b r); omega
      unfold eiOf pinBit
      simp only [dif_pos hi, Fin.coe_cast, headSide_emb]
      have e1 : 2 * (CG b r).nI + ((a : ℕ) - (CG b r).n) / 2 - 2 * (CG b r).nI = ((a : ℕ) - (CG b r).n) / 2 := by
        omega
      have hn : (CG b r).n = (keyData x C).n := rfl
      simp only [e1, hn]
      by_cases hp : ((a : ℕ) - (keyData x C).n) % 2 = 0
      · simp [hp, h0']
      · have hp1 : ((a : ℕ) - (keyData x C).n) % 2 = 1 := by omega
        simp [hp, hp1, h0', show (keyData x C).n ≤ (a : ℕ) by omega]
  · intro e a c hn he
    show (fldF dd _ _).bind _ = _
    by_cases hcp : (CG b r).IsCopy e
    · rw [fldF_copy S' hc hg he hcp]
      simp [eiOf, copy_mem hT hcp]
    · obtain ⟨s0, hf, -⟩ := fldF_edge S' hc hg hn he hcp
      rw [hf]
      by_cases heT : e ∈ T <;> simp [eiOf, heT]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.viewG_gen
