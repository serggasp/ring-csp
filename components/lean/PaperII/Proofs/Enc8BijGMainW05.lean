import PaperII.Proofs.Enc8BijGMainW04
import PaperII.Proofs.Enc8CheckProg

/-! `enc:bijection` (Part G), vertex part, records: **the item slot of a hosted port read by a task
cell.** The `k`-th entry of a list in increasing `≺_i` order is the entry of local position `k`
(`sortedEntries_entryPos`). For the port `emb y` of a retained arc of `𝔯 ∈ 𝓡_𝔟` at the task cell of
its end, with the slots of `𝔯` at that task: if it is the issuer's port, the other end read on the
issuer's slots (`otherEnd`) is the other end of the arc, and the port named there (`otherPort`)
is the image of the other port of the arc; otherwise the issuer's port (`issuerOf`) is that image
(`item_host`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

/-! ### The `k`-th entry of a list -/

section Entries

variable {K : KeyData} {P : GParams}

lemma sortedEntries_pairwise (b : ExtBranch K) (i : ℕ) (L : Finset (Fin K.n)) :
    (sortedEntries (P := P) b i L).Pairwise (fun x y => ordT P b i x < ordT P b i y) := by
  have hsort := List.pairwise_mergeSort
    (le := fun x y : Fin K.n => decide (ordT P b i x ≤ ordT P b i y))
    (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
    (fun a b => by simp; omega) L.toList
  have hnd : (sortedEntries (P := P) b i L).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList L)
  have h2 : (sortedEntries (P := P) b i L).Pairwise
      (fun x y => decide (ordT P b i x ≤ ordT P b i y) = true ∧ x ≠ y) := hsort.and hnd
  refine h2.imp fun {x y} hxy => ?_
  obtain ⟨hle, hne⟩ := hxy
  have hle' : ordT P b i x ≤ ordT P b i y := by simpa using hle
  exact lt_of_le_of_ne hle' fun e => hne (ordT_inj b i e)

/-- **The entry of local position `k` is the `k`-th entry.** -/
lemma sortedEntries_entryPos (b : ExtBranch K) (i : ℕ) (L : Finset (Fin K.n)) {v : Fin K.n} (hv : v ∈ L) :
    (sortedEntries (P := P) b i L)[entryPos (P := P) b i L v - 1]? = some v := by
  set l := sortedEntries (P := P) b i L
  have hs := sortedEntries_pairwise (P := P) b i L
  have hvl : v ∈ l := Enc8CheckProg.mem_sortedEntries.2 hv
  set k := l.idxOf v
  have hk : k < l.length := List.idxOf_lt_length_iff.2 hvl
  have hz : l[k] = v := List.getElem_idxOf hk
  set p : Fin K.n → Bool := fun u => decide (ordT P b i u < ordT P b i v)
  have hcard : (L.filter fun u => ordT P b i u < ordT P b i v).card = l.countP p := by
    have hperm : l.Perm L.toList := List.mergeSort_perm _ _
    rw [hperm.countP_eq]
    rw [← Multiset.coe_countP, Finset.coe_toList, Multiset.countP_eq_card_filter]
    rfl
  have hcnt : l.countP p = k := by
    rw [← List.take_append_drop k l, List.countP_append]
    have h1 : (l.take k).countP p = k := by
      rw [List.countP_eq_length.2, List.length_take, min_eq_left hk.le]
      intro a ha
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 ha
      rw [List.length_take] at hm
      simp only [List.getElem_take, p, decide_eq_true_eq]
      rw [← hz]
      exact List.pairwise_iff_getElem.1 hs _ _ _ hk (by omega)
    have h2 : (l.drop k).countP p = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 ha
      rw [List.length_drop] at hm
      simp only [List.getElem_drop, p, decide_eq_true_eq, not_lt]
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp only [Nat.add_zero]; rw [hz]
      · rw [← hz]; exact (List.pairwise_iff_getElem.1 hs _ _ hk _ (by omega)).le
    omega
  have he : entryPos (P := P) b i L v - 1 = k := by
    unfold entryPos; rw [hcard, hcnt]; omega
  rw [he, List.getElem?_eq_getElem hk, hz]

end Entries

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

/-! ### The arc of a hosted port -/

lemma recs_parts (hr : r ∈ recs (P := params x) b) : InDom b r ∧ Direct b r := by
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  exact ⟨hr'.1, hr'.2.1⟩

lemma mate_val {y : Fin (CG b r).nV} (h1 : (keyData x C).n ≤ (y : ℕ)) :
    ((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) =
      if ((y : ℕ) - (keyData x C).n) % 2 = 0 then (y : ℕ) + 1 else (y : ℕ) - 1 := by
  unfold CG.mate; rw [dif_pos (show (CG b r).n ≤ (y : ℕ) from h1)]; rfl

lemma key_getD {l : List ℕ} {a0 a1 a2 a3 a4 a5 a6 : ℕ} (h : l = [a0, a1, a2, a3, a4, a5, a6]) :
    l.getD 1 0 = a1 ∧ l.getD 2 0 = a2 ∧ l.getD 3 0 = a3 ∧ l.getD 4 0 = a4 ∧ l.getD 6 0 = a6 := by
  subst h; simp

set_option maxHeartbeats 1600000 in
/-- **The item slot of a hosted port at its task cell.** -/
theorem item_host {y : Fin (CG b r).nV} (h1 : (keyData x C).n ≤ (y : ℕ))
    (h2 : (keyData x C).r' ≤ ((y : ℕ) - (keyData x C).n) / 2) :
    (if IsIssuerPort (emb hb hr y) then otherPort (fun i => r i ((CG b r).task y)) (emb hb hr y)
      else issuerOf (emb hb hr y)) = some (emb hb hr (CG.mate (CG b r) y)) := by
  obtain ⟨hI, hD⟩ := recs_parts hr
  obtain ⟨e, he, hk⟩ := pKind_emb_host hb hr h1 h2
  set s := ((y : ℕ) - (keyData x C).n) % 2 with hs_def
  set y' := CG.mate (CG b r) y
  have hy' := mate_val (r := r) h1
  have hy'1 : (keyData x C).n ≤ (y' : ℕ) := by rw [hy']; split_ifs <;> omega
  have hy'2 : ((y' : ℕ) - (keyData x C).n) / 2 = ((y : ℕ) - (keyData x C).n) / 2 := by
    rw [hy']; split_ifs <;> omega
  have hy's : ((y' : ℕ) - (keyData x C).n) % 2 = 1 - s := by rw [hy']; split_ifs <;> omega
  obtain ⟨e', he', hk'⟩ := pKind_emb_host hb hr hy'1 (by rw [hy'2]; exact h2)
  rw [hy'2, he] at he'
  cases he'
  rw [hy's] at hk'
  have hmem : e ∈ retained (P := params x) b r := mem_retList (List.mem_of_getElem? he)
  have ok := arcOK hb (keyData_noloop x C) hI hD hmem
  have hs01 : s = 0 ∨ s = 1 := by omega
  -- the other end and the key of the other port
  set other : Fin (keyData x C).n := if s = 0 then e.head else e.tail
  have hkey : potKey (2, e.lvl, ruleIdx e.rule, (e.issuer : ℕ), e.k, (other : ℕ)) =
      potKeyOf b r y' := by
    rw [← pkey_emb hb hr y', hk']
    unfold potKey
    simp only [if_true, List.cons.injEq, and_true, true_and]
    rcases hs01 with h0 | h0
    · simp only [other, h0, if_true]; rw [ok.sideH]; simp
    · simp only [other, h0, show (1 : ℕ) ≠ 0 from one_ne_zero, if_false]; rw [ok.sideT]; simp
  have hpidx : pidx b (potKey (2, e.lvl, ruleIdx e.rule, (e.issuer : ℕ), e.k, (other : ℕ))) =
      some (emb hb hr y') := by rw [hkey]; exact pidx_emb hb hr y'
  obtain ⟨g1, g2, g3, g4, g6⟩ := key_getD hk
  have hkI : kI (emb hb hr y) = e.lvl := g1
  have hkR : kR (emb hb hr y) = ruleIdx e.rule := g2
  have hkY : kY (emb hb hr y) = e.issuer := g3
  have hkK : kK (emb hb hr y) = e.k := g4
  have hiss : IsIssuerPort (emb hb hr y) ↔ (e.issuer : ℕ) = if s = 0 then (e.tail : ℕ) else e.head := by
    unfold IsIssuerPort
    have hk2 : pKind (emb hb hr y) = 2 := by unfold pKind; rw [hk]; rfl
    rw [hk2, g3, g6]; simp
  have htask : ((CG b r).task y : ℕ) = if s = 0 then (e.tail : ℕ) else e.head := task_host y h1 h2 he
  by_cases hI' : IsIssuerPort (emb hb hr y)
  · rw [if_pos hI']
    have hie := hiss.1 hI'
    -- the slots read are those of the issuer
    have hti : (CG b r).task y = e.issuer := Fin.ext (htask.trans hie.symm)
    rw [hti]
    unfold otherPort
    suffices hoe : otherEnd (b := b) (fun i => r i e.issuer) (emb hb hr y) = some other by
      rw [hoe, Option.bind_some, hkI, hkR, hkY, hkK]; exact hpidx
    unfold otherEnd
    rw [hkI, dif_pos ok.lvl, hkR, hkK]
    obtain ⟨i, hi⟩ := mem_retained hmem
    rcases mem_retainedAt hi with ⟨v, w, hw, rfl⟩ | ⟨u, v, hv, rfl⟩ | ⟨u, v, w, hv, hw, rfl⟩ |
      ⟨u, x', hx, rfl⟩
    · -- own: the issuer is the head
      have h0 : s = 1 := by
        rcases hs01 with h0 | h0
        · simp only [h0, if_true] at hie; exact absurd (Fin.ext hie.symm) ok.ne
        · exact h0
      simp only [ruleIdx, if_true, Fin.eta]
      simp only [other, h0, show (1 : ℕ) ≠ 0 from one_ne_zero, if_false]; exact hw
    · -- list: the issuer is the tail
      have h0 : s = 0 := by
        rcases hs01 with h0 | h0
        · exact h0
        · simp only [h0, show (1 : ℕ) ≠ 0 from one_ne_zero, if_false] at hie
          exact absurd (Fin.ext hie) ok.ne
      simp only [ruleIdx, Fin.eta]
      simp only [other, h0, if_true]
      exact sortedEntries_entryPos b i _ hv
    · -- guard: the issuer is the head
      have h0 : s = 1 := by
        rcases hs01 with h0 | h0
        · simp only [h0, if_true] at hie; exact absurd (Fin.ext hie.symm) ok.ne
        · exact h0
      simp only [ruleIdx, Fin.eta]
      simp only [other, h0, show (1 : ℕ) ≠ 0 from one_ne_zero, if_false]
      unfold entryK
      rw [sortedEntries_entryPos b i _ hv, Option.bind_some, (hD i u).2.2.2.2.2.2.2.1 v, if_pos hv]
      exact hw
    · -- thr: the issuer is the tail
      have h0 : s = 0 := by
        rcases hs01 with h0 | h0
        · exact h0
        · simp only [h0, show (1 : ℕ) ≠ 0 from one_ne_zero, if_false] at hie
          exact absurd (Fin.ext hie) ok.ne
      simp only [ruleIdx, if_true, Fin.eta]
      simp only [other, h0, if_true]; exact hx
  · rw [if_neg hI']
    have hne := mt hiss.2 hI'
    have hio : e.issuer = other := by
      rcases ok.iss with h | h <;> rcases hs01 with h0 | h0 <;>
        simp only [other, h0, if_true, show (1 : ℕ) ≠ 0 from one_ne_zero, if_false] at hne ⊢
      · exact absurd (by rw [h]) hne
      · exact h.symm
      · exact h.symm
      · exact absurd (by rw [h]) hne
    unfold issuerOf
    rw [hkI, hkR, hkY, hkK]
    conv_lhs => rw [show ((e.issuer : ℕ)) = (other : ℕ) from congrArg Fin.val hio]
    rw [← hio] at hpidx ⊢
    exact hpidx

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.sortedEntries_entryPos
#print axioms PaperII.Batch8.G.BijG.item_host
