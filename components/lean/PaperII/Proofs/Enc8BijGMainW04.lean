import PaperII.Proofs.Enc8BijGMainW03

/-! `enc:bijection` (Part G), vertex part, records: **the copy path read by a task cell.** If the
present vertices of the task cell `δ_v` are the images of the vertices of `Γ(𝔟,𝔯)` at `v`
(`Pres`), then the copy path `chainOf` that the cell computes (anchor, permanent ports, present
hosted ports) is the image of the copy path of `v` in `Γ(𝔟,𝔯)` (all vertices of task `v`, in
increasing order; `chain_eq`). So the previous and next vertices that the cell reads at its
copy slots are the images of the predecessor and the successor in `Γ(𝔟,𝔯)` (`prevIn_chain`,
`nextIn_chain`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

/-! ### Anchors and permanent ports are embedded vertices -/

lemma nV_ge_perm (p : ℕ) (hp : p < 2 * (keyData x C).r') : (keyData x C).n + p < (CG b r).nV := by
  have h := CopyData.nV_eq (CG b r)
  have h2 : (CG b r).nI = (keyData x C).r' + (retList x C b r).length := nI_eq
  have h3 : (CG b r).n = (keyData x C).n := rfl
  omega

lemma nV_ge_anchor (v : ℕ) (hv : v < (keyData x C).n) : v < (CG b r).nV := by
  have h := CopyData.nV_eq (CG b r)
  have h3 : (CG b r).n = (keyData x C).n := rfl
  omega

/-- The anchor of `v` is `emb v`. -/
lemma anchorOf_eq (v : Fin (keyData x C).n) :
    anchorOf (b := b) (v : ℕ) = some (emb hb hr ⟨v, nV_ge_anchor v v.2⟩) := by
  unfold anchorOf
  have := pidx_emb hb hr ⟨v, nV_ge_anchor v v.2⟩
  rw [keyOf_anchor _ v.2] at this
  exact this

lemma pkey_eq_potKey (z : PV x C b) : pkey z = potKey (pcode z) := (Enc8PayloadG.pcode_spec z).2.symm

/-- A potential vertex of kind `0` is an embedded anchor. -/
lemma emb_of_kind0 {z : PV x C b} (hk : pKind z = 0) :
    ∃ y : Fin (CG b r).nV, (y : ℕ) < (keyData x C).n ∧ emb hb hr y = z := by
  obtain ⟨hc, -⟩ := Enc8PayloadG.pcode_spec z
  have hk' := Enc8PayloadG.pKind_eq z
  rcases Enc8PayloadG.mem_Vpot_cases hc with ⟨v, hv, he⟩ | ⟨p, hp, he⟩ | ⟨i, -, ρ, -, y, w, k, -, -, -, he⟩
  · refine ⟨⟨v, nV_ge_anchor v hv⟩, hv, Enc8PayloadG.pkey_inj ?_⟩
    rw [pkey_emb, keyOf_anchor _ hv, pkey_eq_potKey, he]; rfl
  · rw [he] at hk'; omega
  · rw [he] at hk'; omega

/-- A potential vertex of kind `1` is an embedded permanent port. -/
lemma emb_of_kind1 {z : PV x C b} (hk : pKind z = 1) :
    ∃ y : Fin (CG b r).nV, (keyData x C).n ≤ (y : ℕ) ∧ ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r' ∧
      emb hb hr y = z := by
  obtain ⟨hc, -⟩ := Enc8PayloadG.pcode_spec z
  have hk' := Enc8PayloadG.pKind_eq z
  rcases Enc8PayloadG.mem_Vpot_cases hc with ⟨v, hv, he⟩ | ⟨p, hp, he⟩ | ⟨i, -, ρ, -, y, w, k, -, -, -, he⟩
  · rw [he] at hk'; omega
  · refine ⟨⟨(keyData x C).n + p, nV_ge_perm p hp⟩, by simp, by simp; omega, Enc8PayloadG.pkey_inj ?_⟩
    rw [pkey_emb, keyOf_perm _ (by simp) (by simp; omega), pkey_eq_potKey, he]
    simp [potKey]
  · rw [he] at hk'; omega

/-! ### The copy path -/

/-- The copy path of `v` in `Γ(𝔟,𝔯)`: the vertices of task `v`, increasing. -/
def pathL (v : Fin (keyData x C).n) : List (Fin (CG b r).nV) :=
  (univ.filter fun y : Fin (CG b r).nV => (CG b r).task y = v).sort (· ≤ ·)

lemma mem_pathL {v : Fin (keyData x C).n} {y : Fin (CG b r).nV} : y ∈ pathL (b := b) (r := r) v ↔
    (CG b r).task y = v := by
  unfold pathL; simp

lemma pathL_sorted (v : Fin (keyData x C).n) : (pathL (b := b) (r := r) v).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

/-- The present vertices of a task cell are the embedded vertices at the task. -/
def Pres {v : Fin (keyData x C).n} (vs : VS b v) : Prop :=
  ∀ z : AtTask b v, (vs z).isSome ↔ ∃ y, emb hb hr y = z.1

lemma task_of_emb {y : Fin (CG b r).nV} : pTask (emb hb hr y) = (CG b r).task y := pTask_emb hb hr y

lemma task_lt' {y : Fin (CG b r).nV} (h : (y : ℕ) < (keyData x C).n) : ((CG b r).task y : ℕ) = y :=
  CG.task_lt (CG b r) h

/-- **Membership in the computed copy path.** -/
lemma mem_chainOf {v : Fin (keyData x C).n} {vs : VS b v} (hP : Pres hb hr vs) (z : PV x C b) :
    z ∈ chainOf vs ↔ ∃ y, (CG b r).task y = v ∧ emb hb hr y = z := by
  unfold chainOf presH permOf
  simp only [List.mem_append, Option.mem_toList, mem_sort, mem_filter, mem_univ, true_and]
  rw [anchorOf_eq hb hr v]
  constructor
  · rintro ((h | ⟨h1, h2⟩) | ⟨h1, ⟨h2, h3⟩, h4⟩)
    · refine ⟨_, ?_, Option.some.inj h⟩
      ext; exact task_lt' (y := ⟨v, nV_ge_anchor v v.2⟩) v.2
    · obtain ⟨y, -, -, rfl⟩ := emb_of_kind1 hb hr h1
      exact ⟨y, by rw [← task_of_emb hb hr]; exact h2, rfl⟩
    · obtain ⟨y, hy⟩ := (hP ⟨z, h2, h3⟩).1 h4
      exact ⟨y, by rw [← task_of_emb hb hr, hy]; exact h2, hy⟩
  · rintro ⟨y, hy, rfl⟩
    have hk := pKind_emb hb hr y
    by_cases h1 : (y : ℕ) < (keyData x C).n
    · left; left
      congr 1; apply (emb_inj hb hr).eq_iff.2; ext; simp only
      rw [← hy]; exact task_lt' h1
    by_cases h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r'
    · rw [if_neg h1, if_pos h2] at hk
      left; right; exact ⟨hk, by rw [task_of_emb]; exact hy⟩
    · rw [if_neg h1, if_neg h2] at hk
      right
      have ht : pTask (emb hb hr y) = v := by rw [task_of_emb]; exact hy
      exact ⟨hk, ⟨ht, by omega⟩, (hP ⟨_, ht, by omega⟩).2 ⟨y, rfl⟩⟩

/-- The computed copy path is increasing. -/
lemma chainOf_sorted {v : Fin (keyData x C).n} (vs : VS b v) : (chainOf vs).Pairwise (· < ·) := by
  unfold chainOf
  rw [List.pairwise_append, List.pairwise_append]
  have hp : (permOf b v).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hh : (presH vs).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have kp : ∀ z ∈ permOf b v, pKind z = 1 := fun z hz => by
    unfold permOf at hz; simp only [mem_sort, mem_filter, mem_univ, true_and] at hz; exact hz.1
  have kh : ∀ z ∈ presH vs, pKind z = 2 := fun z hz => by
    unfold presH at hz; simp only [mem_sort, mem_filter, mem_univ, true_and] at hz; exact hz.1
  have ka : ∀ z ∈ (anchorOf (b := b) (v : ℕ)).toList, pKind z = 0 := fun z hz => by
    simp only [Option.mem_toList] at hz
    have := (pkey_of_pidx hz).1
    unfold pKind; rw [this]; rfl
  refine ⟨⟨?_, hp, fun a ha c hc => lt_of_pKind_lt (by rw [ka a ha, kp c hc]; omega)⟩, hh, ?_⟩
  · cases h : anchorOf (b := b) (v : ℕ) <;> simp
  · intro a ha c hc
    rcases List.mem_append.1 ha with ha | ha
    · exact lt_of_pKind_lt (by rw [ka a ha, kh c hc]; omega)
    · exact lt_of_pKind_lt (by rw [kp a ha, kh c hc]; omega)

/-- **The computed copy path is the image of the copy path.** -/
theorem chain_eq {v : Fin (keyData x C).n} {vs : VS b v} (hP : Pres hb hr vs) :
    chainOf vs = (pathL (b := b) (r := r) v).map (emb hb hr) := by
  have s1 := chainOf_sorted vs
  have s2 : ((pathL (b := b) (r := r) v).map (emb hb hr)).Pairwise (· < ·) :=
    List.Pairwise.map _ (fun a c h => (emb_strictMono hb hr) h) (pathL_sorted v)
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (s1.imp le_of_lt) (s2.imp le_of_lt) ?_
  refine (List.perm_ext_iff_of_nodup s1.nodup s2.nodup).2 fun z => ?_
  rw [mem_chainOf hb hr hP]
  simp only [List.mem_map, mem_pathL]

/-! ### Predecessor and successor on the copy path -/

lemma anchor_le_pred (y : Fin (CG b r).nV) : (CG b r).anchor ((CG b r).task y) ≤ (CG b r).pred y := by
  unfold CopyData.pred
  simp only
  split_ifs with h
  · obtain ⟨y0, hy0⟩ := h
    have hm := max'_mem _ ⟨y0, hy0⟩
    simp only [mem_filter, mem_univ, true_and] at hm
    show ((CG b r).anchor ((CG b r).task y) : ℕ) ≤ _
    unfold CopyData.anchor; simp only
    have := ((CG b r).task y).2; omega
  · exact le_rfl

/-- The previous vertex on the copy path of a port is its predecessor. -/
lemma prevL_pathL {y : Fin (CG b r).nV} (hy : (keyData x C).n ≤ (y : ℕ)) :
    prevL (pathL (b := b) (r := r) ((CG b r).task y)) y = some ((CG b r).pred y) := by
  have hs := pathL_sorted (b := b) (r := r) ((CG b r).task y)
  have hmem : y ∈ pathL (b := b) (r := r) ((CG b r).task y) := mem_pathL.2 rfl
  have hps := CG.pred_spec (CG b r) y hy
  have hpm : (CG b r).pred y ∈ pathL (b := b) (r := r) ((CG b r).task y) := mem_pathL.2 hps.2
  cases h : prevL (pathL (b := b) (r := r) ((CG b r).task y)) y with
  | none => exact absurd hps.1 ((prevL_none hs hmem).1 h _ hpm)
  | some p =>
    obtain ⟨p1, p2, p3⟩ := prevL_some hs h
    have h1 : (CG b r).pred y ≤ p := p3 _ hpm hps.1
    have h2 : p ≤ (CG b r).pred y := by
      have hpt := mem_pathL.1 p1
      by_cases hpn : (keyData x C).n ≤ (p : ℕ)
      · exact (Enc8PotEmbed.pred_some (CG b r) y ⟨p, hpn, p2, hpt⟩).2.2.2 p hpn p2 hpt
      · simp only [not_le] at hpn
        have : p = (CG b r).anchor ((CG b r).task y) := by
          rw [← hpt]; exact (CG.anchor_task (CG b r) hpn).symm
        rw [this]; exact anchor_le_pred y
    exact congrArg some (le_antisymm h2 h1)

/-- The next vertex on the copy path is the successor `nxt`. -/
lemma nextL_pathL (y : Fin (CG b r).nV) :
    nextL (pathL (b := b) (r := r) ((CG b r).task y)) y = CG.nxt (CG b r) y := by
  have hs := pathL_sorted (b := b) (r := r) ((CG b r).task y)
  have hmem : y ∈ pathL (b := b) (r := r) ((CG b r).task y) := mem_pathL.2 rfl
  -- an entry above `y` is a port after `y`
  have hab : ∀ q ∈ pathL (b := b) (r := r) ((CG b r).task y), y < q → q ∈ CG.after (CG b r) y := by
    intro q hq hyq
    have hqt := mem_pathL.1 hq
    simp only [CG.after, mem_filter, mem_univ, true_and]
    refine ⟨?_, hyq, hqt⟩
    by_contra hqn
    simp only [not_le] at hqn
    have e1 : (CG b r).anchor ((CG b r).task q) = q := CG.anchor_task (CG b r) hqn
    rw [hqt] at e1
    by_cases hyn : (y : ℕ) < (keyData x C).n
    · have e2 : (CG b r).anchor ((CG b r).task y) = y := CG.anchor_task (CG b r) hyn
      have : q = y := e1.symm.trans e2
      rw [this] at hyq; exact lt_irrefl _ hyq
    · have hn : (CG b r).n = (keyData x C).n := rfl
      exact absurd hyq (not_lt.2 (Fin.le_def.2 (by omega)))
  cases hn : CG.nxt (CG b r) y with
  | none =>
    refine (nextL_none hs hmem).2 fun q hq hyq => ?_
    have hm := hab q hq hyq
    unfold CG.nxt at hn
    rw [dif_pos ⟨q, hm⟩] at hn; cases hn
  | some y' =>
    obtain ⟨n1, n2, n3, n4⟩ := CG.nxt_spec (CG b r) hn
    have hy'm : y' ∈ pathL (b := b) (r := r) ((CG b r).task y) := mem_pathL.2 n3
    cases h : nextL (pathL (b := b) (r := r) ((CG b r).task y)) y with
    | none => exact absurd n2 ((nextL_none hs hmem).1 h _ hy'm)
    | some p =>
      obtain ⟨p1, p2, p3⟩ := nextL_some hs h
      exact congrArg some (le_antisymm (p3 _ hy'm n2) (n4 _ (hab p p1 p2)))

/-- **The previous vertex read by the cell** at a port is the image of its predecessor. -/
theorem prevIn_chain {v : Fin (keyData x C).n} {vs : VS b v} (hP : Pres hb hr vs) {y : Fin (CG b r).nV}
    (hyv : (CG b r).task y = v) (hy : (keyData x C).n ≤ (y : ℕ)) :
    prevIn (chainOf vs) (emb hb hr y) = some (emb hb hr ((CG b r).pred y)) := by
  rw [chain_eq hb hr hP, prevIn_map' (emb_inj hb hr), ← hyv, prevL_pathL hy]; rfl

/-- **The next vertex read by the cell** is the image of the successor. -/
theorem nextIn_chain {v : Fin (keyData x C).n} {vs : VS b v} (hP : Pres hb hr vs) {y : Fin (CG b r).nV}
    (hyv : (CG b r).task y = v) :
    nextIn (chainOf vs) (emb hb hr y) = (CG.nxt (CG b r) y).map (emb hb hr) := by
  rw [chain_eq hb hr hP, nextIn_map' (emb_inj hb hr), ← hyv, nextL_pathL]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.chain_eq
#print axioms PaperII.Batch8.G.BijG.prevIn_chain
#print axioms PaperII.Batch8.G.BijG.nextIn_chain
