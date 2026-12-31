import PaperII.Proofs.Enc8BijGMainW06
import PaperII.Proofs.Enc8BijGMainVertDec

/-! `enc:bijection` (Part G), vertex part, records: **the neighbours read by a port cell.** A
relative name determines the neighbour of `z` in `Γ^pot(𝔟)` (`relName_inj`), so `decName` reads
back the name of a hosted port of the task of `z` adjacent to `z` (`decName_relName`). For the
vertex `emb y` of a port cell (a permanent port of `Γ(𝔟,𝔯)`), with the *copy* payload that the task
cell of its task sends when its present vertices are the images of the vertices of `Γ(𝔟,𝔯)` at the
task, the neighbours read by the port cell (`nbP`) are the images of the neighbours of `y` at the
slots (`nbP_eq`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

/-! ### Relative names of neighbours -/

/-- **A relative name determines the neighbour.** -/
theorem relName_inj {z w w' : PV x C b} (hw : (potGr b).Adj z w) (hw' : (potGr b).Adj z w')
    (h : relName z w = relName z w') : w = w' := by
  unfold relName at h
  obtain ⟨hc, ht⟩ := PaperII.Batch7.Proofs.RedIdCode.gamma_cancel _ _ _ _ h
  rw [hc] at ht
  set L := nbrCls z (pCls w')
  have hm : w ∈ L := by
    unfold L nbrCls; rw [mem_sort]; simp only [mem_filter, mem_univ, true_and]; exact ⟨hw, hc⟩
  have hm' : w' ∈ L := by
    unfold L nbrCls; rw [mem_sort]; simp only [mem_filter, mem_univ, true_and]; exact ⟨hw', trivial⟩
  have hp : L.length ≤ 2 ^ Nat.clog 2 L.length := Nat.le_pow_clog (by norm_num) _
  have h1 := List.idxOf_lt_length_iff.2 hm
  have h2 := List.idxOf_lt_length_iff.2 hm'
  have := Enc8CheckProg.natBits_inj (by omega) (by omega) ht
  rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]
  simp only [this]

lemma relName_ne_nil (z w : PV x C b) : relName z w ≠ [] := by
  unfold relName
  obtain ⟨m, hm, -⟩ := PaperII.Batch7.Proofs.RedIdCode.gamma_eq (pCls w)
  intro h
  have := congrArg List.length h
  rw [List.length_append, hm] at this
  simp at this

set_option maxHeartbeats 1000000 in
/-- **`decName` reads back a relative name** of a hosted port of the task adjacent to `z`. -/
theorem decName_relName {z w : PV x C b} (hw : (potGr b).Adj z w) (hk : pKind w = 2)
    (ht : pTask w = pTask z) : decName z (relName z w) = some w := by
  unfold decName
  rw [if_neg (relName_ne_nil z w)]
  have hex : ∃ y, (potGr b).Adj z y ∧ pKind y = 2 ∧ pTask y = pTask z ∧ relName z y = relName z w :=
    ⟨w, hw, hk, ht, rfl⟩
  rw [dif_pos hex]
  congr 1
  exact relName_inj hex.choose_spec.1 hw hex.choose_spec.2.2.2

/-! ### Previous and next entries in appended lists -/

section Append

variable {γ : Type*} [LinearOrder γ]

lemma prevL_append {l0 l1 : List γ} {a : γ} (ha : a ∈ l0) : prevL (l0 ++ l1) a = prevL l0 a := by
  unfold prevL
  rw [if_pos (List.mem_append_left _ ha), if_pos ha, List.idxOf_append_of_mem ha]
  have hl := List.idxOf_lt_length_iff.2 ha
  revert hl
  generalize l0.idxOf a = k
  intro hl
  cases k with
  | zero => rfl
  | succ k => simp only; rw [List.getElem?_append_left (by omega)]

lemma nextL_append_mid {l0 l1 : List γ} {a : γ} (ha : a ∈ l0) (hlt : l0.idxOf a + 1 < l0.length) :
    nextL (l0 ++ l1) a = nextL l0 a := by
  unfold nextL
  rw [if_pos (List.mem_append_left _ ha), if_pos ha, List.idxOf_append_of_mem ha,
    List.getElem?_append_left hlt]

lemma nextL_append_last {l0 l1 : List γ} {a : γ} (ha : a ∈ l0) (heq : l0.idxOf a + 1 = l0.length) :
    nextL (l0 ++ l1) a = l1.head? := by
  unfold nextL
  rw [if_pos (List.mem_append_left _ ha), List.idxOf_append_of_mem ha,
    List.getElem?_append_right (by omega), heq, Nat.sub_self, List.head?_eq_getElem?]

lemma nextL_append_right {l0 l1 : List γ} {a : γ} (ha : a ∈ l1) (hna : a ∉ l0) :
    nextL (l0 ++ l1) a = nextL l1 a := by
  unfold nextL
  rw [if_pos (List.mem_append_right _ ha), if_pos ha, List.idxOf_append_of_notMem hna,
    show l0.length + l1.idxOf a + 1 = l0.length + (l1.idxOf a + 1) by omega,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

lemma idxOf_last {l : List γ} (hn : l.Nodup) {a : γ} (h : l.getLast? = some a) :
    a ∈ l ∧ l.idxOf a + 1 = l.length := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 h
  have hna : a ∉ ys := by
    intro hm
    have := (List.nodup_append.1 hn).2.2 a hm a (List.mem_singleton_self a)
    exact this rfl
  refine ⟨List.mem_append_right _ (List.mem_singleton_self a), ?_⟩
  rw [List.idxOf_append_of_notMem hna, List.length_append]
  simp

lemma not_last {l : List γ} {a : γ} (ha : a ∈ l) (h : l.getLast? ≠ some a) :
    l.idxOf a + 1 < l.length := by
  have hl := List.idxOf_lt_length_iff.2 ha
  by_contra hc
  have he : l.idxOf a = l.length - 1 := by omega
  apply h
  rw [List.getLast?_eq_getElem?, ← he, List.getElem?_eq_getElem hl, List.getElem_idxOf hl]

end Append

/-! ### The port cell -/

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

/-- The *copy* payload of the task cell `δ_v` with vertex slots `vs`. -/
def copyPay {v : Fin (keyData x C).n} (vs : VS b v) : List Bool :=
  match (presH vs).head?, (permOf b v).getLast? with
  | some y, some w => relName w y
  | _, _ => []

lemma mem_permOf {v : Fin (keyData x C).n} {z : PV x C b} : z ∈ permOf b v ↔ pKind z = 1 ∧ pTask z = v := by
  unfold permOf; simp

lemma mem_presH {v : Fin (keyData x C).n} {vs : VS b v} {z : PV x C b} (h : z ∈ presH vs) :
    pKind z = 2 ∧ pTask z = v := by
  unfold presH at h; simp only [mem_sort, mem_filter, mem_univ, true_and] at h
  exact ⟨h.1, h.2.1.1⟩

lemma anchor_not_perm {v : Fin (keyData x C).n} {z : PV x C b} (h : z ∈ permOf b v) :
    z ∉ (anchorOf (b := b) (v : ℕ)).toList := by
  intro ha
  simp only [Option.mem_toList] at ha
  have := (pkey_of_pidx ha).1
  have hk : pKind z = 0 := by unfold pKind; rw [this]; rfl
  rw [(mem_permOf.1 h).1] at hk; cases hk

lemma emb_mate_perm {y : Fin (CG b r).nV} (h1 : (keyData x C).n ≤ (y : ℕ))
    (h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r') :
    pidx b [1, if pA (emb hb hr y) % 2 = 0 then pA (emb hb hr y) + 1 else pA (emb hb hr y) - 1,
      0, 0, 0, 0, 0] = some (emb hb hr (CG.mate (CG b r) y)) := by
  have hm := mate_val (r := r) h1
  have hA := (pKind_emb_perm hb hr h1 h2).2
  have m1 : (keyData x C).n ≤ ((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) := by rw [hm]; split_ifs <;> omega
  have m2 : (((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) - (keyData x C).n) / 2 < (keyData x C).r' := by
    rw [hm]; split_ifs <;> omega
  have hv : ((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) - (keyData x C).n =
      if ((y : ℕ) - (keyData x C).n) % 2 = 0 then
        ((y : ℕ) - (keyData x C).n) + 1 else ((y : ℕ) - (keyData x C).n) - 1 := by
    rw [hm]; split_ifs <;> omega
  rw [← pidx_emb hb hr, keyOf_perm _ m1 m2, hA, hv]

/-- **The neighbours read by a port cell are the images of the neighbours in `Γ(𝔟,𝔯)`.** -/
theorem nbP_eq {y : Fin (CG b r).nV} (h1 : (keyData x C).n ≤ (y : ℕ))
    (h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r') {v : Fin (keyData x C).n}
    (hyv : (CG b r).task y = v) {vs : VS b v}
    (hP : Pres hb hr vs) (s : ESlot) (hs : s ∈ slotsOf b (emb hb hr y)) :
    nbP (emb hb hr y) (some (copyPay vs)) s = nbE hb hr y s := by
  have hn : (CG b r).n = (keyData x C).n := rfl
  set z := emb hb hr y
  have hkz : pKind z = 1 := (pKind_emb_perm hb hr h1 h2).1
  have htz : pTask z = v := (task_of_emb hb hr).trans hyv
  have hzp : z ∈ permOf b v := mem_permOf.2 ⟨hkz, htz⟩
  have hch := chainOf_sorted vs
  have hpn : (permOf b v).Nodup := (Finset.sortedLT_sort _).pairwise.nodup
  have hza : z ∉ (anchorOf (b := b) (v : ℕ)).toList := anchor_not_perm hzp
  have hchain : chainOf vs = ((anchorOf (b := b) (v : ℕ)).toList ++ permOf b v) ++ presH vs := rfl
  unfold nbE
  cases s with
  | prevC =>
    simp only [nbP, CG.cnb]
    rw [htz, if_pos (show (CG b r).n ≤ (y : ℕ) by omega), Option.map_some, ← prevIn_chain hb hr hP hyv h1,
      prevIn_eq, prevIn_eq, hchain, prevL_append (List.mem_append_right _ hzp)]
  | nextC =>
    simp only [nbP, CG.cnb]
    rw [htz, ← nextIn_chain hb hr hP hyv, nextIn_eq (chainOf vs), hchain]
    by_cases hl : (permOf b v).getLast? = some z
    · rw [if_pos hl]
      obtain ⟨hzm, hidx⟩ := idxOf_last hpn hl
      have hidx' : ((anchorOf (b := b) (v : ℕ)).toList ++ permOf b v).idxOf z + 1 =
          ((anchorOf (b := b) (v : ℕ)).toList ++ permOf b v).length := by
        rw [List.idxOf_append_of_notMem hza, List.length_append]; omega
      rw [nextL_append_last (List.mem_append_right _ hzp) hidx']
      unfold copyPay
      rw [hl]
      cases hh : (presH vs).head? with
      | none =>
        simp only [Option.bind_some]
        unfold decName; rw [if_pos rfl]
      | some w =>
        simp only [Option.bind_some]
        have hwm : w ∈ presH vs := List.mem_of_mem_head? hh
        obtain ⟨hk2, hwt⟩ := mem_presH hwm
        -- `w` is the next vertex of the copy path, a neighbour of `z`
        have hnx : nextIn (chainOf vs) z = some w := by
          rw [nextIn_eq, hchain, nextL_append_last (List.mem_append_right _ hzp) hidx', hh]
        rw [nextIn_chain hb hr hP hyv] at hnx
        cases hn' : CG.nxt (CG b r) y with
        | none => rw [hn'] at hnx; cases hnx
        | some y' =>
          rw [hn'] at hnx
          simp only [Option.map_some, Option.some.injEq] at hnx
          have hadj : (potGr b).Adj z w := by
            rw [← hnx]
            refine emb_adj hb hr (T := univ) ?_
            exact (CG.gam_adj_iff_cnb (CG b r) y y').2 ⟨.nextC, hn'⟩
          exact decName_relName hadj hk2 (hwt.trans htz.symm)
    · rw [if_neg hl]
      have hlt := not_last hzp hl
      have hidx' : ((anchorOf (b := b) (v : ℕ)).toList ++ permOf b v).idxOf z + 1 <
          ((anchorOf (b := b) (v : ℕ)).toList ++ permOf b v).length := by
        rw [List.idxOf_append_of_notMem hza, List.length_append]; omega
      rw [nextL_append_mid (List.mem_append_right _ hzp) hidx', nextL_append_right hzp hza]
      rfl
  | item =>
    simp only [nbP, CG.cnb]
    rw [if_pos (show (CG b r).n ≤ (y : ℕ) by omega), Option.map_some]
    exact emb_mate_perm hb hr h1 h2
  | dumL =>
    exfalso; unfold slotsOf at hs; rw [if_neg (by omega)] at hs; simp at hs
  | dumR =>
    exfalso; unfold slotsOf at hs; rw [if_neg (by omega)] at hs; simp at hs

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.relName_inj
#print axioms PaperII.Batch8.G.BijG.nbP_eq
