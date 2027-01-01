import PaperII.Proofs.Enc8BijGMainS12

/-! `enc:bijection` (Part G), vertex part, onto: **the issuer's ports that the slots of `𝔯` name
are embedded.** Every retained arc of `𝔯` has its two ports in `Γ(𝔟,𝔯)` (`emb_of_ret`). An issuer's
port `z` (a potential hosted port whose issuer is its end) whose other end is read on the slots of
`𝔯` at its task (`otherEnd`) is the image of a vertex of `Γ(𝔟,𝔯)` (`emb_of_otherEnd`): the slot
entry read gives a retained arc of the identifier of `z`. Of the two ports of a retained arc exactly
one is the issuer's port (`iss_mate`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

/-- **The ports of a retained arc are embedded.** -/
lemma emb_of_ret {e : RArc (keyData x C).n} (he : e ∈ retained (P := params x) b r) (s : ℕ)
    (hs : s < 2) :
    ∃ y : Fin (CG b r).nV, pkey (emb hb hr y) = ([2, e.lvl, ruleIdx e.rule, (e.issuer : ℕ), e.k, s,
        if s = 0 then (e.tail : ℕ) else e.head] : List ℕ) := by
  have hm : e ∈ retList x C b r := by unfold retList; simpa using he
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 hm
  have h3 : (CG b r).nV = (keyData x C).n + 2 * ((keyData x C).r' + (retList x C b r).length) := by
    rw [CopyData.nV_eq, nI_eq, n_eq]
  refine ⟨⟨(keyData x C).n + 2 * ((keyData x C).r' + j) + s, by omega⟩, ?_⟩
  obtain ⟨e', he', hk⟩ := pKind_emb_host hb hr (y := ⟨(keyData x C).n + 2 * ((keyData x C).r' + j) + s,
    by omega⟩) (by simp only; omega) (by simp only; omega)
  simp only at he' hk
  have e1 : ((keyData x C).n + 2 * ((keyData x C).r' + j) + s - (keyData x C).n) / 2 - (keyData x C).r' = j := by
    omega
  have e2 : ((keyData x C).n + 2 * ((keyData x C).r' + j) + s - (keyData x C).n) % 2 = s := by omega
  rw [e1, List.getElem?_eq_getElem hj, hje] at he'
  cases he'
  rw [hk, e2]

/-- The code of a potential hosted port. -/
lemma pcode_kind2 {z : PV x C b} (hk : pKind z = 2) :
    ∃ (i ρ : ℕ) (y w : Fin (keyData x C).n) (k : ℕ), i < (params x).h ∧ ρ < 4 ∧ 1 ≤ k ∧
      pcode z = (2, i, ρ, (y : ℕ), k, (w : ℕ)) := by
  rcases Enc8PayloadG.mem_Vpot_cases (Enc8PayloadG.pcode_spec z).1 with ⟨v, -, he⟩ | ⟨p, -, he⟩ |
    ⟨i, hi, ρ, hρ, y, w, k, hk1, -, -, he⟩
  · have := Enc8PayloadG.pKind_eq z; rw [he] at this; omega
  · have := Enc8PayloadG.pKind_eq z; rw [he] at this; omega
  · exact ⟨i, ρ, y, w, k, hi, hρ, hk1, he⟩

lemma kfields_of_pcode {z : PV x C b} {i ρ y k w : ℕ} (hc : pcode z = (2, i, ρ, y, k, w)) :
    pkey z = [2, i, ρ, y, k, hostSide ρ y w, w] ∧ kI z = i ∧ kR z = ρ ∧ kY z = y ∧ kK z = k := by
  have hk : pKind z = 2 := by rw [Enc8PayloadG.pKind_eq, hc]
  have e := pkey_kind2 hk
  rw [hc] at e
  simp only at e
  refine ⟨e, ?_, ?_, ?_, ?_⟩ <;> simp [kI, kR, kY, kK, e]

lemma pTask_of_pcode {z : PV x C b} {i ρ y k w : ℕ} (hc : pcode z = (2, i, ρ, y, k, w)) :
    (pTask z : ℕ) = w := by
  have hk : pKind z = 2 := by rw [Enc8PayloadG.pKind_eq, hc]
  rw [Enc8PayloadG.pTask_eq (by omega), hc]
  simp [potTask]

lemma entryPos_of_entryK {i : Fin (params x).h} {u : Fin (keyData x C).n} {k : ℕ} {w : Fin (keyData x C).n}
    (hk : 1 ≤ k) (h : entryK b (fun i => r i u) i k = some w) :
    w ∈ (r i u).lst ∧ entryPos (P := params x) b i (r i u).lst w = k := by
  unfold entryK at h
  have hw : w ∈ (r i u).lst := by
    have := List.mem_of_getElem? h
    exact Enc8CheckProg.mem_sortedEntries.1 this
  refine ⟨hw, ?_⟩
  have h2 := sortedEntries_entryPos (P := params x) b i (r i u).lst hw
  have hnd : (sortedEntries (P := params x) b i (r i u).lst).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)
  have hpos : 1 ≤ entryPos (P := params x) b i (r i u).lst w := by unfold entryPos; omega
  have hlt : k - 1 < (sortedEntries (P := params x) b i (r i u).lst).length :=
    (List.getElem?_eq_some_iff.1 h).1
  have := (List.Nodup.getElem?_inj hlt hnd).1 (h.trans h2.symm)
  omega

/-- **An issuer's port with an other end on the slots of `𝔯` is embedded.** -/
theorem emb_of_otherEnd {z : PV x C b} (hI : IsIssuerPort z)
    (h : (otherEnd (b := b) (fun i => r i (pTask z)) z).isSome) : ∃ y, emb hb hr y = z := by
  obtain ⟨hD1, hD⟩ := recs_parts hr
  obtain ⟨i, ρ, Y, W, k, hi, hρ, hk1, hc⟩ := pcode_kind2 hI.1
  obtain ⟨hkey, hkI, hkR, hkY, hkK⟩ := kfields_of_pcode hc
  have hYW : (Y : ℕ) = W := by
    have := hI.2; rw [hkey] at this; simpa using this
  have hYW' : Y = W := Fin.ext hYW
  subst hYW'
  have htask : pTask z = Y := Fin.ext (pTask_of_pcode hc)
  rw [htask] at h
  unfold otherEnd at h
  rw [hkI, dif_pos hi, hkR, hkK] at h
  set ii : Fin (params x).h := ⟨i, hi⟩
  -- the arc and its side
  suffices H : ∃ e ∈ retained (P := params x) b r, ∃ s < 2, e.lvl = i ∧ ruleIdx e.rule = ρ ∧
      e.issuer = Y ∧ e.k = k ∧ s = hostSide ρ Y Y ∧ (if s = 0 then (e.tail : ℕ) else e.head) = Y by
    obtain ⟨e, he, s, hs, h1, h2, h3, h4, h5, h6⟩ := H
    obtain ⟨y, hy⟩ := emb_of_ret hb hr he s hs
    refine ⟨y, Enc8PayloadG.pkey_inj ?_⟩
    rw [hy, h6, hkey, h1, h2, h3, h4, h5]
  have hmem : ∀ e ∈ retainedAt (P := params x) b r ii, e ∈ retained (P := params x) b r := by
    intro e he; unfold retained; simp only [mem_biUnion, mem_univ, true_and]; exact ⟨ii, he⟩
  rcases (show ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 by omega) with rfl | rfl | rfl | rfl
  · -- own
    simp only at h
    split_ifs at h with hk
    swap; · simp at h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
    refine ⟨⟨i, .own, Y, 1, w, Y⟩, hmem _ ?_, 1, by omega, rfl, rfl, rfl, hk.symm, ?_, by simp⟩
    · unfold retainedAt; simp only [mem_union, mem_biUnion, mem_univ, true_and]
      left; left; left; exact ⟨Y, by rw [hw]; simp [ii]⟩
    · simp [hostSide]
  · -- list
    simp only at h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨hwl, hpos⟩ := entryPos_of_entryK (r := r) hk1 hw
    refine ⟨⟨i, .list, Y, k, Y, w⟩, hmem _ ?_, 0, by omega, rfl, rfl, rfl, rfl, ?_, by simp⟩
    · unfold retainedAt; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_image]
      left; left; right; exact ⟨Y, w, hwl, by rw [hpos]⟩
    · simp [hostSide]
  · -- guard
    simp only at h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
    rw [Option.bind_eq_some_iff] at hw
    obtain ⟨v, hv, hcp⟩ := hw
    obtain ⟨hvl, hpos⟩ := entryPos_of_entryK (r := r) hk1 hv
    have hown : (r ii v).own = some w := by
      rw [(hD ii Y).2.2.2.2.2.2.2.1 v, if_pos hvl] at hcp; exact hcp
    refine ⟨⟨i, .guard, Y, k, w, Y⟩, hmem _ ?_, 1, by omega, rfl, rfl, rfl, rfl, ?_, by simp⟩
    · unfold retainedAt; simp only [mem_union, mem_biUnion, mem_univ, true_and]
      left; right; exact ⟨Y, v, hvl, by rw [hown]; simp [ii, hpos]⟩
    · simp [hostSide]
  · -- thr
    simp only at h
    split_ifs at h with hk
    swap; · simp at h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
    refine ⟨⟨i, .thr, Y, 1, Y, w⟩, hmem _ ?_, 0, by omega, rfl, rfl, rfl, hk.symm, ?_, by simp⟩
    · unfold retainedAt; simp only [mem_union, mem_biUnion, mem_univ, true_and]
      right; exact ⟨Y, by rw [hw]; simp [ii]⟩
    · simp [hostSide]

/-- **Of the two ports of a retained arc exactly one is the issuer's port.** -/
theorem iss_mate {y : Fin (CG b r).nV} (h1 : (keyData x C).n ≤ (y : ℕ))
    (h2 : (keyData x C).r' ≤ ((y : ℕ) - (keyData x C).n) / 2) :
    IsIssuerPort (emb hb hr y) ↔ ¬ IsIssuerPort (emb hb hr (CG.mate (CG b r) y)) := by
  obtain ⟨hI, hD⟩ := recs_parts hr
  obtain ⟨e, he, hk⟩ := pKind_emb_host hb hr h1 h2
  set y' := CG.mate (CG b r) y
  have hy' := mate_val (r := r) h1
  have hy'1 : (keyData x C).n ≤ (y' : ℕ) := by rw [hy']; split_ifs <;> omega
  have hy'2 : ((y' : ℕ) - (keyData x C).n) / 2 = ((y : ℕ) - (keyData x C).n) / 2 := by
    rw [hy']; split_ifs <;> omega
  have hy's : ((y' : ℕ) - (keyData x C).n) % 2 = 1 - ((y : ℕ) - (keyData x C).n) % 2 := by
    rw [hy']; split_ifs <;> omega
  obtain ⟨e', he', hk'⟩ := pKind_emb_host hb hr hy'1 (by rw [hy'2]; exact h2)
  rw [hy'2, he] at he'
  cases he'
  have hmem : e ∈ retained (P := params x) b r := mem_retList (List.mem_of_getElem? he)
  have ok := arcOK hb (keyData_noloop x C) hI hD hmem
  have hT : (e.tail : ℕ) ≠ e.head := fun h => ok.ne (Fin.ext h)
  have hiss : (e.issuer : ℕ) = e.tail ∨ (e.issuer : ℕ) = e.head := by
    rcases ok.iss with h | h <;> [left; right] <;> rw [h]
  unfold IsIssuerPort
  rw [hk, hk', hy's]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  have hs : ((y : ℕ) - (keyData x C).n) % 2 = 0 ∨ ((y : ℕ) - (keyData x C).n) % 2 = 1 := by omega
  rcases hs with hs | hs <;> rw [hs] <;> simp only [pKind, hk, hk'] <;> simp <;> omega

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.emb_of_otherEnd
#print axioms PaperII.Batch8.G.BijG.iss_mate
