import PaperII.Proofs.Enc8BijGMainV04
import PaperII.Proofs.Enc8BijGMainV01

/-! `enc:bijection` (Part G), vertex part, records: **the edge slots of a general copy graph.**
Every vertex `y` of a copy graph `G` has the slots of `ESlot`: the previous and the next vertex of
the copy path of its task (`prevC`, `nextC`), the other port of its item (`item`), the anchors
`v - 1` and `v + 1` (`dumL`, `dumR`). `cnb y s` is the neighbour at the slot `s` (if the slot is
used) and `cedge y s` the edge of `G` joining them. Every edge `e` is listed at its first end at
the slot `eslot e` and at its second end at the dual slot, and these are the only slots listing
it (`cedge_eq_some`). So the neighbours at the slots are exactly the neighbours in `Γ`
(`gam_adj_iff_cnb`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.Enc8CopyGraph.CG

open Finset PaperII.Batch6 Enc8PotEmbed

open Classical

noncomputable section

variable (G : CopyData)

/-- The ports after `y` on the copy path of its task. -/
def after (y : Fin G.nV) : Finset (Fin G.nV) :=
  univ.filter fun y' => G.n ≤ (y' : ℕ) ∧ y < y' ∧ G.task y' = G.task y

/-- The next vertex of the copy path. -/
def nxt (y : Fin G.nV) : Option (Fin G.nV) :=
  if h : (after G y).Nonempty then some ((after G y).min' h) else none

/-- The other port of the item of a port (`y` itself for an anchor). -/
def mate (y : Fin G.nV) : Fin G.nV :=
  if h : G.n ≤ (y : ℕ) then
    ⟨if ((y : ℕ) - G.n) % 2 = 0 then (y : ℕ) + 1 else (y : ℕ) - 1, by
      have := y.2; have := G.nV_eq; split_ifs <;> omega⟩
  else y

/-- **The neighbour at a slot** (none if the slot is not used). -/
def cnb (y : Fin G.nV) : ESlot → Option (Fin G.nV)
  | .prevC => if G.n ≤ (y : ℕ) then some (G.pred y) else none
  | .nextC => nxt G y
  | .item => if G.n ≤ (y : ℕ) then some (mate G y) else none
  | .dumL => if h : (y : ℕ) < G.n ∧ 0 < (y : ℕ) then some ⟨(y : ℕ) - 1, by have := G.nV_eq; omega⟩
      else none
  | .dumR => if h : (y : ℕ) + 1 < G.n then some ⟨(y : ℕ) + 1, by have := G.nV_eq; omega⟩ else none

/-- **The edge at a slot.** -/
def cedge (y : Fin G.nV) : ESlot → Option (Fin G.M1)
  | .prevC => if h : G.n ≤ (y : ℕ) then
      some ⟨(y : ℕ) - G.n, by have := y.2; have := G.nV_eq; have := G.M1_eq; omega⟩ else none
  | .nextC => match nxt G y with
    | some y' => if h : G.n ≤ (y' : ℕ) then
        some ⟨(y' : ℕ) - G.n, by have := y'.2; have := G.nV_eq; have := G.M1_eq; omega⟩ else none
    | none => none
  | .item => if h : G.n ≤ (y : ℕ) then
      some ⟨2 * G.nI + ((y : ℕ) - G.n) / 2, by have := y.2; have := G.nV_eq; have := G.M1_eq; omega⟩
      else none
  | .dumL => if h : (y : ℕ) < G.n ∧ 0 < (y : ℕ) then
      some ⟨3 * G.nI + ((y : ℕ) - 1), by have := G.M1_eq; omega⟩ else none
  | .dumR => if h : (y : ℕ) + 1 < G.n then
      some ⟨3 * G.nI + (y : ℕ), by have := G.M1_eq; omega⟩ else none

/-- The slot of an edge at its first end. -/
def eslot (e : Fin G.M1) : ESlot :=
  if (e : ℕ) < 2 * G.nI then .nextC else if (e : ℕ) < 3 * G.nI then .item else .dumR

/-! ### The next vertex of the copy path -/

lemma nxt_spec {y y' : Fin G.nV} (h : nxt G y = some y') :
    G.n ≤ (y' : ℕ) ∧ y < y' ∧ G.task y' = G.task y ∧ ∀ y'' ∈ after G y, y' ≤ y'' := by
  unfold nxt at h
  split_ifs at h with hn
  cases h
  have hm := min'_mem _ hn
  simp only [after, mem_filter, mem_univ, true_and] at hm
  exact ⟨hm.1, hm.2.1, hm.2.2, fun y'' hy => min'_le _ _ hy⟩

lemma task_lt {y : Fin G.nV} (h : (y : ℕ) < G.n) : (G.task y : ℕ) = y := by
  unfold CopyData.task; rw [dif_pos h]

lemma anchor_task {y : Fin G.nV} (h : (y : ℕ) < G.n) : G.anchor (G.task y) = y := by
  ext; unfold CopyData.anchor; simp only; exact task_lt G h

/-- The next vertex of `y` has `y` as predecessor. -/
lemma pred_nxt {y y' : Fin G.nV} (h : nxt G y = some y') : G.pred y' = y := by
  obtain ⟨h1, h2, h3, h4⟩ := nxt_spec G h
  by_cases hy : G.n ≤ (y : ℕ)
  · obtain ⟨p1, p2, p3, p4⟩ := pred_some G y' ⟨y, hy, h2, h3.symm⟩
    have hle : y ≤ G.pred y' := p4 y hy h2 h3.symm
    rcases lt_or_eq_of_le hle with hl | he
    · have hm : G.pred y' ∈ after G y := by
        simp only [after, mem_filter, mem_univ, true_and]
        exact ⟨p1, hl, p3.trans h3⟩
      have := h4 _ hm
      exact absurd p2 (not_lt.2 this)
    · exact he.symm
  · simp only [not_le] at hy
    have hno : ¬ ∃ y'' : Fin G.nV, G.n ≤ y'' ∧ y'' < y' ∧ G.task y'' = G.task y' := by
      rintro ⟨y'', a1, a2, a3⟩
      have hm : y'' ∈ after G y := by
        simp only [after, mem_filter, mem_univ, true_and]
        exact ⟨a1, Fin.lt_def.2 (by omega), a3.trans h3⟩
      exact absurd a2 (not_lt.2 (h4 _ hm))
    rw [pred_none G y' hno, h3]
    exact anchor_task G hy

/-- The next vertex of the predecessor of a port is the port. -/
lemma nxt_pred {y' : Fin G.nV} (h : G.n ≤ (y' : ℕ)) : nxt G (G.pred y') = some y' := by
  obtain ⟨p1, p2⟩ := pred_spec G y' h
  have hm : y' ∈ after G (G.pred y') := by
    simp only [after, mem_filter, mem_univ, true_and]; exact ⟨h, p1, p2.symm⟩
  have hn : (after G (G.pred y')).Nonempty := ⟨y', hm⟩
  unfold nxt; rw [dif_pos hn]
  congr 1
  refine le_antisymm (min'_le _ _ hm) ?_
  by_contra hlt
  simp only [not_le] at hlt
  set m := (after G (G.pred y')).min' hn
  have hmm := min'_mem _ hn
  simp only [after, mem_filter, mem_univ, true_and] at hmm
  obtain ⟨q1, q2, q3⟩ := hmm
  obtain ⟨-, -, -, q4⟩ := pred_some G y' ⟨m, q1, hlt, q3.trans p2⟩
  exact absurd (q4 m q1 hlt (q3.trans p2)) (not_le.2 q2)

/-! ### Edges at slots -/

lemma cnb_isSome (y : Fin G.nV) (s : ESlot) : (cnb G y s).isSome = (cedge G y s).isSome := by
  cases s <;> simp only [cnb, cedge]
  · split_ifs <;> rfl
  · cases h : nxt G y with
    | none => rfl
    | some y' => simp only [Option.isSome_some]; rw [dif_pos (nxt_spec G h).1]; rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl

/-- The first end of an edge lists it at `eslot e`, the second end at the dual slot. -/
theorem cedge_ends (e : Fin G.M1) :
    cnb G (G.ends e).1 (eslot G e) = some (G.ends e).2 ∧
    cnb G (G.ends e).2 (eslot G e).dual = some (G.ends e).1 ∧
    cedge G (G.ends e).1 (eslot G e) = some e ∧ cedge G (G.ends e).2 (eslot G e).dual = some e := by
  by_cases h1 : (e : ℕ) < 2 * G.nI
  · have hs : eslot G e = .nextC := by unfold eslot; rw [if_pos h1]
    rw [hs]
    have hE := ends_copy G e h1
    set y' : Fin G.nV := ⟨G.n + e, by have := G.nV_eq; omega⟩
    have hy' : G.n ≤ (y' : ℕ) := by simp [y']
    rw [hE]
    simp only [ESlot.dual, cnb, cedge, nxt_pred G hy', if_pos hy', dif_pos hy']
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl | (congr 1; ext; simp [y'])
  by_cases h2 : (e : ℕ) < 3 * G.nI
  · have hs : eslot G e = .item := by unfold eslot; rw [if_neg h1, if_pos h2]
    rw [hs]
    obtain ⟨e1, e2⟩ := ends_item G e (by omega) h2
    have a1 : G.n ≤ ((G.ends e).1 : ℕ) := by omega
    have a2 : G.n ≤ ((G.ends e).2 : ℕ) := by omega
    simp only [ESlot.dual, cnb, cedge, if_pos a1, if_pos a2, dif_pos a1, dif_pos a2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1
    · ext; unfold mate; rw [dif_pos a1]; simp only; rw [if_pos (by omega)]; omega
    · ext; unfold mate; rw [dif_pos a2]; simp only; rw [if_neg (by omega)]; omega
    · ext; simp only; omega
    · ext; simp only; omega
  · have hs : eslot G e = .dumR := by unfold eslot; rw [if_neg h1, if_neg h2]
    rw [hs]
    obtain ⟨e1, e2⟩ := ends_dummy G e (by omega)
    have he := e.2
    have hM := G.M1_eq
    have a1 : ((G.ends e).1 : ℕ) + 1 < G.n := by omega
    have a2 : ((G.ends e).2 : ℕ) < G.n ∧ 0 < ((G.ends e).2 : ℕ) := by omega
    simp only [ESlot.dual, cnb, cedge, dif_pos a1, dif_pos a2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> ext <;> simp only <;> omega

/-- **The slots listing an edge**: an edge is listed exactly at its first end at `eslot e` and at
its second end at the dual slot. -/
theorem cedge_eq_some {y : Fin G.nV} {s : ESlot} {e : Fin G.M1} (h : cedge G y s = some e) :
    (y = (G.ends e).1 ∧ s = eslot G e) ∨ (y = (G.ends e).2 ∧ s = (eslot G e).dual) := by
  have hM := G.M1_eq
  have hV := G.nV_eq
  cases s with
  | prevC =>
    simp only [cedge] at h
    split_ifs at h with hy
    cases h
    right
    have hc : ((y : ℕ) - G.n) < 2 * G.nI := by have := y.2; omega
    refine ⟨?_, ?_⟩
    · ext; rw [(copy_eq_of_hi _ hc).1]; simp only; omega
    · unfold eslot; simp only [if_pos hc]; rfl
  | nextC =>
    simp only [cedge] at h
    cases hn : nxt G y with
    | none => rw [hn] at h; cases h
    | some y' =>
      rw [hn] at h
      simp only at h
      split_ifs at h with hy
      cases h
      left
      have hc : ((y' : ℕ) - G.n) < 2 * G.nI := by have := y'.2; omega
      refine ⟨?_, ?_⟩
      · rw [ends_copy G _ hc]
        simp only
        rw [← pred_nxt G hn]
        congr 1; ext; simp only; omega
      · unfold eslot; simp only [if_pos hc]
  | item =>
    simp only [cedge] at h
    split_ifs at h with hy
    cases h
    have hi1 : ¬ (2 * G.nI + ((y : ℕ) - G.n) / 2 < 2 * G.nI) := by omega
    have hi2 : 2 * G.nI + ((y : ℕ) - G.n) / 2 < 3 * G.nI := by have := y.2; omega
    obtain ⟨e1, e2⟩ := ends_item G ⟨2 * G.nI + ((y : ℕ) - G.n) / 2, by have := y.2; omega⟩
      (by simp) hi2
    have hs : eslot G ⟨2 * G.nI + ((y : ℕ) - G.n) / 2, by have := y.2; omega⟩ = .item := by
      unfold eslot; simp only [if_neg hi1, if_pos hi2]
    rw [hs]
    simp only at e1 e2
    rcases Nat.mod_two_eq_zero_or_one ((y : ℕ) - G.n) with hp | hp
    · left; exact ⟨by ext; rw [e1]; omega, rfl⟩
    · right; exact ⟨by ext; rw [e2]; omega, rfl⟩
  | dumL =>
    simp only [cedge] at h
    split_ifs at h with hy
    cases h
    right
    obtain ⟨e1, e2⟩ := ends_dummy G ⟨3 * G.nI + ((y : ℕ) - 1), by omega⟩ (by simp)
    simp only at e1 e2
    refine ⟨by ext; rw [e2]; omega, ?_⟩
    unfold eslot; simp only [if_neg (show ¬ 3 * G.nI + ((y : ℕ) - 1) < 2 * G.nI by omega),
      if_neg (show ¬ 3 * G.nI + ((y : ℕ) - 1) < 3 * G.nI by omega)]; rfl
  | dumR =>
    simp only [cedge] at h
    split_ifs at h with hy
    cases h
    left
    obtain ⟨e1, e2⟩ := ends_dummy G ⟨3 * G.nI + (y : ℕ), by omega⟩ (by simp)
    simp only at e1 e2
    refine ⟨by ext; rw [e1]; omega, ?_⟩
    unfold eslot; simp only [if_neg (show ¬ 3 * G.nI + (y : ℕ) < 2 * G.nI by omega),
      if_neg (show ¬ 3 * G.nI + (y : ℕ) < 3 * G.nI by omega)]

/-- The neighbour at a slot is the other end of the edge at the slot. -/
theorem cnb_of_cedge {y : Fin G.nV} {s : ESlot} {e : Fin G.M1} (h : cedge G y s = some e) :
    (y = (G.ends e).1 ∧ cnb G y s = some (G.ends e).2) ∨
      (y = (G.ends e).2 ∧ cnb G y s = some (G.ends e).1) := by
  rcases cedge_eq_some G h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, (cedge_ends G e).1⟩
  · exact Or.inr ⟨rfl, (cedge_ends G e).2.1⟩

lemma cedge_of_cnb {y c : Fin G.nV} {s : ESlot} (h : cnb G y s = some c) :
    ∃ e, cedge G y s = some e ∧
      ((y = (G.ends e).1 ∧ c = (G.ends e).2) ∨ (y = (G.ends e).2 ∧ c = (G.ends e).1)) := by
  have hs : (cedge G y s).isSome := by rw [← cnb_isSome, h]; rfl
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hs
  refine ⟨e, he, ?_⟩
  rcases cnb_of_cedge G he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h] at h2; cases h2; exact Or.inl ⟨h1, rfl⟩
  · rw [h] at h2; cases h2; exact Or.inr ⟨h1, rfl⟩

/-- **The neighbours at the slots are the neighbours in `Γ`.** -/
theorem gam_adj_iff_cnb (y c : Fin G.nV) : (Gam G).Adj y c ↔ ∃ s, cnb G y s = some c := by
  rw [gam_adj]
  constructor
  · rintro ⟨-, e, he | he⟩
    · refine ⟨eslot G e, ?_⟩
      have := (cedge_ends G e).1
      rw [he] at this; exact this
    · refine ⟨(eslot G e).dual, ?_⟩
      have := (cedge_ends G e).2.1
      rw [he] at this; exact this
  · rintro ⟨s, hs⟩
    obtain ⟨e, -, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ := cedge_of_cnb G hs
    · refine ⟨?_, e, Or.inl (by rw [h1, h2])⟩
      rw [h1, h2]; exact ends_ne G e
    · refine ⟨?_, e, Or.inr (by rw [h1, h2])⟩
      rw [h1, h2]; exact (ends_ne G e).symm

/-- The neighbour at a slot is adjacent in the graph of any edge set containing the edge. -/
lemma gr_adj_of_cedge {T : Finset (Fin G.M1)} {y c : Fin G.nV} {s : ESlot} {e : Fin G.M1}
    (he : cedge G y s = some e) (hc : cnb G y s = some c) (hT : e ∈ T) : (G.gr T).Adj y c := by
  have hadj := gr_adj_ends G hT
  rcases cnb_of_cedge G he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hc] at h2; cases h2; rw [h1]; exact hadj
  · rw [hc] at h2; cases h2; rw [h1]; exact hadj.symm

/-- Distinct slots of a vertex carry distinct edges. -/
lemma cedge_inj {y : Fin G.nV} {s s' : ESlot} {e : Fin G.M1} (h : cedge G y s = some e)
    (h' : cedge G y s' = some e) : s = s' := by
  have hne := ends_ne G e
  rcases cedge_eq_some G h with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  rcases cedge_eq_some G h' with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · rw [a2, b2]
  · exact absurd (a1.symm.trans b1) hne
  · exact absurd (b1.symm.trans a1) hne
  · rw [a2, b2]

end

end PaperII.Batch8.G.Enc8CopyGraph.CG

#print axioms PaperII.Batch8.G.Enc8CopyGraph.CG.cedge_eq_some
#print axioms PaperII.Batch8.G.Enc8CopyGraph.CG.gam_adj_iff_cnb
