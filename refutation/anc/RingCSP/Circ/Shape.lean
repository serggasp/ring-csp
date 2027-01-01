module

public import RingCSP.Circ.Defs
public import RingCSP.Group2.G2Defs

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits Groundwork RingCSPSpecGroup2 RingCSP.Unif RingCSP.Value
variable {α : Type}

theorem M4_sum_ind {α : Type} (L : List α) (p : α → Prop) [DecidablePred p] :
    (L.map fun a => if p a then 1 else 0).sum = L.countP (fun a => decide (p a)) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : p a <;> simp [List.countP_cons, h, ih, Nat.add_comm]

theorem M4_cover (g : ℕ → ℕ) : ∀ (L : List ℕ), L.Pairwise (· < ·) → ∀ s, s < (L.map g).sum →
    ∃ i ∈ L, ((L.filter fun i' => decide (i' < i)).map g).sum ≤ s ∧
      s < ((L.filter fun i' => decide (i' < i)).map g).sum + g i
  | [], _, s, hs => by simp at hs
  | a :: L, hP, s, hs => by
    rw [List.pairwise_cons] at hP
    rw [List.map_cons, List.sum_cons] at hs
    by_cases h : s < g a
    · refine ⟨a, List.mem_cons_self, ?_⟩
      have hf : (a :: L).filter (fun i' => decide (i' < a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · simp
        · have := hP.1 b hb
          simp only [decide_eq_true_eq]
          omega
      simp only [hf, List.map_nil, List.sum_nil]
      omega
    · obtain ⟨i, hi, h1, h2⟩ := M4_cover g L hP.2 (s - g a) (by omega)
      have hai : a < i := hP.1 i hi
      have e : (a :: L).filter (fun i' => decide (i' < i)) =
          a :: L.filter (fun i' => decide (i' < i)) :=
        List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega)
      refine ⟨i, List.mem_cons_of_mem _ hi, ?_, ?_⟩
      · rw [e]
        simp only [List.map_cons, List.sum_cons]
        omega
      · rw [e]
        simp only [List.map_cons, List.sum_cons]
        omega

theorem M4_pre_add_le (g : ℕ → ℕ) : ∀ (L : List ℕ), L.Pairwise (· < ·) → ∀ i ∈ L,
    ((L.filter fun i' => decide (i' < i)).map g).sum + g i ≤ (L.map g).sum
  | [], _, i, hi => by simp at hi
  | a :: L, hP, i, hi => by
    rw [List.pairwise_cons] at hP
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hi with hia | hiL
    · have hf : (a :: L).filter (fun i' => decide (i' < i)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        rcases List.mem_cons.1 hb with h | h
        · subst h; simp [hia]
        · have := hP.1 b h
          simp only [decide_eq_true_eq]
          omega
      rw [hf, hia]
      simp
    · have hai : a < i := hP.1 i hiL
      have e : (a :: L).filter (fun i' => decide (i' < i)) =
          a :: L.filter (fun i' => decide (i' < i)) :=
        List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega)
      rw [e]
      have := M4_pre_add_le g L hP.2 i hiL
      simp only [List.map_cons, List.sum_cons]
      omega

theorem M4_pre_mono (g : ℕ → ℕ) : ∀ (L : List ℕ), L.Pairwise (· < ·) → ∀ i ∈ L, ∀ i' ∈ L,
    i < i' → ((L.filter fun j => decide (j < i)).map g).sum + g i ≤
      ((L.filter fun j => decide (j < i')).map g).sum
  | [], _, i, hi, _, _, _ => by simp at hi
  | a :: L, hP, i, hi, i', hi', hii' => by
    rw [List.pairwise_cons] at hP
    have hall : ∀ b ∈ L, a < b := hP.1
    rcases List.mem_cons.1 hi with hia | hiL
    · have hi'L : i' ∈ L := by
        rcases List.mem_cons.1 hi' with h' | h'
        · omega
        · exact h'
      have hf : (a :: L).filter (fun j => decide (j < i)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        rcases List.mem_cons.1 hb with h | h
        · subst h; simp [hia]
        · have := hall b h
          simp only [decide_eq_true_eq]
          omega
      have e : (a :: L).filter (fun j => decide (j < i')) =
          a :: L.filter (fun j => decide (j < i')) :=
        List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega)
      rw [hf, e]
      simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]
      rw [hia]
      omega
    · rcases List.mem_cons.1 hi' with hia' | hiL'
      · have := hall i hiL
        omega
      · have hai : a < i := hall i hiL
        have hai' : a < i' := hall i' hiL'
        have e1 : (a :: L).filter (fun j => decide (j < i)) =
            a :: L.filter (fun j => decide (j < i)) :=
          List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega)
        have e2 : (a :: L).filter (fun j => decide (j < i')) =
            a :: L.filter (fun j => decide (j < i')) :=
          List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega)
        rw [e1, e2]
        simp only [List.map_cons, List.sum_cons]
        have := M4_pre_mono g L hP.2 i hiL i' hiL' hii'
        omega

theorem M4_sorted_lt (l : List ℕ) : (l.dedup.mergeSort fun a b => decide (a ≤ b)).Pairwise (· < ·) := by
  have h1 : (l.dedup.mergeSort fun a b => decide (a ≤ b)).Pairwise (fun a b => a ≤ b) := by
    have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (by intro a b c; simp only [decide_eq_true_eq]; omega)
      (by intro a b; simp only [decide_eq_true_eq, Bool.or_eq_true]; omega) l.dedup
    simpa using this
  have h2 : (l.dedup.mergeSort fun a b => decide (a ≤ b)).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_dedup l)
  exact (h1.and h2).imp fun ⟨h, hn⟩ => lt_of_le_of_ne h hn

theorem M4_mem_actQ {α : Type} (C : Circ α) (i : ℕ) :
    i ∈ actQ C ↔ ∃ g ∈ C.gates, i ∈ g.qubits := by
  unfold actQ
  simp [List.mem_mergeSort, List.mem_dedup, List.mem_flatMap]

theorem M4_gateAt_mem {α : Type} (C : Circ α) (j : ℕ) (hj : j < C.gates.length) :
    gateAt C j ∈ C.gates := by
  unfold gateAt
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

theorem M4_mem_occList {α : Type} (C : Circ α) (i j : ℕ) :
    j ∈ occList C i ↔ j < C.gates.length ∧ i ∈ (gateAt C j).qubits := by
  unfold occList
  simp

theorem M4_tcnt_pos {α : Type} (C : Circ α) (i : ℕ) (hi : i ∈ actQ C) : 0 < tcnt C i := by
  obtain ⟨g, hg, hiq⟩ := (M4_mem_actQ C i).1 hi
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  unfold tcnt
  apply List.length_pos_of_mem (a := j)
  rw [M4_mem_occList]
  refine ⟨hj, ?_⟩
  unfold gateAt
  rw [List.getD_eq_getElem _ _ hj]
  exact hiq

theorem M4_actQ_lt {α : Type} (C : Circ α) : (actQ C).Pairwise (· < ·) := M4_sorted_lt _

theorem M4_actQ_nodup {α : Type} (C : Circ α) : (actQ C).Nodup := (M4_sorted_lt _).imp ne_of_lt

theorem M4_block_end {α : Type} (C : Circ α) (i : ℕ) (hi : i ∈ actQ C) :
    segBase C i + tcnt C i < nSeg C := by
  have h : (((actQ C).filter (fun j => decide (j < i))).map (fun j => tcnt C j + 1)).sum
      + (tcnt C i + 1) ≤ ((actQ C).map fun j => tcnt C j + 1).sum :=
    M4_pre_add_le (fun j => tcnt C j + 1) (actQ C) (M4_actQ_lt C) i hi
  unfold segBase nSeg
  omega

theorem M4_cover_seg {α : Type} (C : Circ α) (s : ℕ) (hs : s < nSeg C) :
    ∃ i ∈ actQ C, segBase C i ≤ s ∧ s ≤ segBase C i + tcnt C i := by
  have hs' : s < ((actQ C).map fun j => tcnt C j + 1).sum := hs
  obtain ⟨i, hi, h1, h2⟩ := M4_cover (fun j => tcnt C j + 1) (actQ C) (M4_actQ_lt C) s hs'
  refine ⟨i, hi, h1, ?_⟩
  have h2' : s < segBase C i + (tcnt C i + 1) := h2
  omega

theorem M4_uniq_seg {α : Type} (C : Circ α) {i i' s : ℕ} (hi : i ∈ actQ C) (hi' : i' ∈ actQ C)
    (h1 : segBase C i ≤ s) (h2 : s ≤ segBase C i + tcnt C i)
    (h1' : segBase C i' ≤ s) (h2' : s ≤ segBase C i' + tcnt C i') : i = i' := by
  rcases lt_trichotomy i i' with h | h | h
  · have key : segBase C i + tcnt C i + 1 ≤ segBase C i' :=
      M4_pre_mono (fun j => tcnt C j + 1) (actQ C) (M4_actQ_lt C) i hi i' hi' h
    omega
  · exact h
  · have key : segBase C i' + tcnt C i' + 1 ≤ segBase C i :=
      M4_pre_mono (fun j => tcnt C j + 1) (actQ C) (M4_actQ_lt C) i' hi' i hi h
    omega

theorem M4_inSeg_block {α : Type} (C : Circ α) (j q : ℕ) (hj : j ∈ occList C q) :
    segBase C q ≤ inSeg C j q ∧ inSeg C j q + 1 ≤ segBase C q + tcnt C q := by
  unfold inSeg tcnt
  have := List.idxOf_lt_length_iff.2 hj
  constructor <;> omega

theorem M4_gate_mem_iff {α : Type} (C : Circ α) (i0 s : ℕ) (hi0 : i0 ∈ actQ C)
    (h1 : segBase C i0 ≤ s) (h2 : s ≤ segBase C i0 + tcnt C i0) (j : ℕ)
    (hj : j < C.gates.length) :
    s ∈ gateScope C j ↔ (i0 ∈ (gateAt C j).qubits ∧ (s = inSeg C j i0 ∨ s = outSeg C j i0)) := by
  unfold gateScope
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨q, hq, hqs⟩ | ⟨q, hq, hqs⟩)
    · have hqa : q ∈ actQ C := (M4_mem_actQ C q).2 ⟨gateAt C j, M4_gateAt_mem C j hj, hq⟩
      have hjo : j ∈ occList C q := (M4_mem_occList C q j).2 ⟨hj, hq⟩
      have hb := M4_inSeg_block C j q hjo
      have := M4_uniq_seg C (s := s) hqa hi0 (by omega) (by omega) h1 h2
      subst this
      exact ⟨hq, Or.inl hqs.symm⟩
    · have hqa : q ∈ actQ C := (M4_mem_actQ C q).2 ⟨gateAt C j, M4_gateAt_mem C j hj, hq⟩
      have hjo : j ∈ occList C q := (M4_mem_occList C q j).2 ⟨hj, hq⟩
      have hb := M4_inSeg_block C j q hjo
      have e : outSeg C j q = inSeg C j q + 1 := rfl
      have := M4_uniq_seg C (s := s) hqa hi0 (by omega) (by omega) h1 h2
      subst this
      exact ⟨hq, Or.inr hqs.symm⟩
  · rintro ⟨hq, hs⟩
    rcases hs with hs | hs
    · exact Or.inl ⟨i0, hq, hs.symm⟩
    · exact Or.inr ⟨i0, hq, hs.symm⟩

theorem M4_sum_range_getD {α : Type} (L : List α) (F : α → ℕ) (d : α) :
    ∑ k ∈ Finset.range L.length, F (L.getD k d) = (L.map F).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons, ih]
    omega

theorem M4_countP_congr' {β : Type} (L : List β) (p q : β → Bool) (h : ∀ x ∈ L, p x = q x) :
    L.countP p = L.countP q := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.countP_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem M4_mem_scope {α : Type} (C : Circ α) (c : Fin (cShape C).m) (x : Fin (cShape C).n) :
    x ∈ (cShape C).scope c ↔ x.val ∈ (cScopes C).getD c.val [] := by
  simp only [cShape, shapeOfSD, cSD, SData.scope]
  refine List.mem_toFinset.trans (List.mem_filter.trans ?_)
  constructor
  · rintro ⟨_, h⟩
    simpa using h
  · intro h
    exact ⟨List.mem_finRange x, by simpa using h⟩

theorem M4_sum_fin_list (L : List (List ℕ)) (x : ℕ) :
    ∑ c : Fin L.length, (if x ∈ L.getD c.val [] then 1 else 0) =
      L.countP (fun l => decide (x ∈ l)) := by
  have h1 := Fin.sum_univ_eq_sum_range (fun k => if x ∈ L.getD k [] then 1 else 0) L.length
  have h2 := M4_sum_range_getD L (fun l => if x ∈ l then 1 else 0) []
  have h3 := M4_sum_ind L (fun l => x ∈ l)
  exact h1.trans (h2.trans h3)

theorem M4_card_scope {α : Type} (C : Circ α) (x : Fin (cShape C).n) :
    (Finset.univ.filter fun c : Fin (cShape C).m => x ∈ (cShape C).scope c).card =
      (cScopes C).countP (fun L => decide (x.val ∈ L)) := by
  rw [Finset.card_filter]
  have h := M4_sum_fin_list (cScopes C) x.val
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro c _
  simp only [M4_mem_scope]

theorem M4_countP_split {α : Type} (C : Circ α) (s : ℕ) :
    (cScopes C).countP (fun L => decide (s ∈ L)) =
      (keptG C).countP (fun j => decide (s ∈ gateScope C j)) +
      (actQ C).countP (fun i => decide (segBase C i = s)) +
      (actQ C).countP (fun i => decide (segBase C i + tcnt C i = s)) := by
  have h1 : ((keptG C).map (gateScope C)).countP (fun L => decide (s ∈ L)) =
      (keptG C).countP (fun j => decide (s ∈ gateScope C j)) := by
    rw [List.countP_map]; rfl
  have h2 : ((actQ C).map fun i => [segBase C i]).countP (fun L => decide (s ∈ L)) =
      (actQ C).countP (fun i => decide (segBase C i = s)) := by
    rw [List.countP_map]
    apply M4_countP_congr'
    intro i _
    simp [eq_comm]
  have h3 : ((actQ C).map fun i => [segBase C i + tcnt C i]).countP (fun L => decide (s ∈ L)) =
      (actQ C).countP (fun i => decide (segBase C i + tcnt C i = s)) := by
    rw [List.countP_map]
    apply M4_countP_congr'
    intro i _
    simp [eq_comm]
  unfold cScopes
  rw [List.countP_append, List.countP_append, h1, h2, h3]

theorem M4_count_range (t r : ℕ) :
    (List.range t).countP (fun p => decide (r = p ∨ r = p + 1)) =
      (if r < t then 1 else 0) + (if 1 ≤ r ∧ r ≤ t then 1 else 0) := by
  induction t with
  | zero => simp only [List.range_zero, List.countP_nil]; split_ifs <;> omega
  | succ t ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil]
    split_ifs <;> simp_all <;> omega

theorem M4_countP_point {β : Type} (L : List β) (hnd : L.Nodup) (P : β → Prop) [DecidablePred P]
    (i0 : β) (hi0 : i0 ∈ L) (hP : ∀ y ∈ L, P y ↔ y = i0) :
    L.countP (fun y => decide (P y)) = 1 := by
  induction L with
  | nil => simp at hi0
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    by_cases ha : a = i0
    · subst ha
      have hz : L.countP (fun y => decide (P y)) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy hPy
        have hPy' : P y := of_decide_eq_true hPy
        have hyi : y = a := (hP y (List.mem_cons_of_mem _ hy)).1 hPy'
        rw [hyi] at hy
        exact hnd.1 hy
      rw [List.countP_cons_of_pos (by simpa using (hP a List.mem_cons_self).2 rfl), hz]
    · have hi0L : i0 ∈ L := by
        rcases List.mem_cons.1 hi0 with h | h
        · exact absurd h.symm ha
        · exact h
      have hPa : ¬ P a := fun h => ha ((hP a List.mem_cons_self).1 h)
      rw [List.countP_cons_of_neg (by simpa using hPa)]
      exact ih hnd.2 hi0L (fun y hy => hP y (List.mem_cons_of_mem _ hy))

theorem M4_countP_none {β : Type} (L : List β) (P : β → Prop) [DecidablePred P]
    (hP : ∀ y ∈ L, ¬ P y) : L.countP (fun y => decide (P y)) = 0 := by
  rw [List.countP_eq_zero]
  intro y hy
  simpa using hP y hy

theorem M4_countP_filter_of_imp {β : Type} (L : List β) (Q P : β → Bool)
    (h : ∀ x ∈ L, Q x = true → P x = true) : L.countP Q = (L.filter P).countP Q := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hq : Q a = true
    · have hp := h a List.mem_cons_self hq
      simp [List.countP_cons, List.filter_cons, hq, hp, ih']
    · by_cases hp : P a = true
      · simp [List.countP_cons, List.filter_cons, hq, hp, ih']
      · simp [List.countP_cons, List.filter_cons, hq, hp, ih']

theorem M4_occ_nodup {α : Type} (C : Circ α) (i : ℕ) : (occList C i).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem M4_idxOf_perm {α : Type} (C : Circ α) (i : ℕ) :
    ((occList C i).map (occList C i).idxOf).Perm (List.range (tcnt C i)) := by
  have hnd := M4_occ_nodup C i
  rw [List.perm_ext_iff_of_nodup]
  · intro a
    unfold tcnt
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      exact List.mem_range.2 (List.idxOf_lt_length_iff.2 hj)
    · intro h
      have ha : a < (occList C i).length := List.mem_range.1 h
      exact List.mem_map.2 ⟨(occList C i)[a], List.getElem_mem ha, List.Nodup.idxOf_getElem hnd a ha⟩
  · exact List.Nodup.map_on (fun x hx y _ hxy => (List.idxOf_inj hx).1 hxy) hnd
  · exact List.nodup_range

theorem M4_countG {α : Type} (C : Circ α) (i0 s : ℕ) (hi0 : i0 ∈ actQ C)
    (h1 : segBase C i0 ≤ s) (h2 : s ≤ segBase C i0 + tcnt C i0) :
    (keptG C).countP (fun j => decide (s ∈ gateScope C j)) =
      (if s - segBase C i0 < tcnt C i0 then 1 else 0) +
      (if 1 ≤ s - segBase C i0 ∧ s - segBase C i0 ≤ tcnt C i0 then 1 else 0) := by
  have hlt : ∀ j ∈ keptG C, j < C.gates.length := fun j hj =>
    List.mem_range.1 (List.mem_filter.1 hj).1
  have s1 : (keptG C).countP (fun j => decide (s ∈ gateScope C j)) =
      (keptG C).countP (fun j => decide (i0 ∈ (gateAt C j).qubits ∧
        (s = inSeg C j i0 ∨ s = outSeg C j i0))) := by
    apply M4_countP_congr'
    intro j hj
    rw [decide_eq_decide]
    exact M4_gate_mem_iff C i0 s hi0 h1 h2 j (hlt j hj)
  have s2 : (keptG C).countP (fun j => decide (i0 ∈ (gateAt C j).qubits ∧
        (s = inSeg C j i0 ∨ s = outSeg C j i0))) =
      (occList C i0).countP (fun j => decide (i0 ∈ (gateAt C j).qubits ∧
        (s = inSeg C j i0 ∨ s = outSeg C j i0))) := by
    rw [M4_countP_filter_of_imp (keptG C) _ (fun j => (gateAt C j).qubits.contains i0)]
    · congr 1
      unfold keptG occList
      rw [List.filter_filter]
      apply List.filter_congr
      intro j _
      cases hc : (gateAt C j).qubits.contains i0 with
      | false => simp
      | true =>
        have hne : (gateAt C j).qubits ≠ [] := by
          intro h
          rw [h] at hc
          simp at hc
        simp [List.isEmpty_iff, hne]
    · intro j _ hQ
      have hm : i0 ∈ (gateAt C j).qubits := (of_decide_eq_true hQ).1
      simpa using hm
  have s3 : (occList C i0).countP (fun j => decide (i0 ∈ (gateAt C j).qubits ∧
        (s = inSeg C j i0 ∨ s = outSeg C j i0))) =
      (occList C i0).countP (fun j => decide ((s - segBase C i0) = (occList C i0).idxOf j ∨
        (s - segBase C i0) = (occList C i0).idxOf j + 1)) := by
    apply M4_countP_congr'
    intro j hj
    have hq : i0 ∈ (gateAt C j).qubits := ((M4_mem_occList C i0 j).1 hj).2
    rw [decide_eq_decide]
    have hin : inSeg C j i0 = segBase C i0 + (occList C i0).idxOf j := rfl
    have hout : outSeg C j i0 = segBase C i0 + (occList C i0).idxOf j + 1 := rfl
    simp only [hq, true_and]
    constructor <;> intro h <;> omega
  have s4 : (occList C i0).countP (fun j => decide ((s - segBase C i0) = (occList C i0).idxOf j ∨
        (s - segBase C i0) = (occList C i0).idxOf j + 1)) =
      (List.range (tcnt C i0)).countP (fun p => decide ((s - segBase C i0) = p ∨
        (s - segBase C i0) = p + 1)) := by
    have hp := (M4_idxOf_perm C i0).countP_eq
      (fun p => decide ((s - segBase C i0) = p ∨ (s - segBase C i0) = p + 1))
    rw [List.countP_map] at hp
    exact hp
  rw [s1, s2, s3, s4]
  exact M4_count_range _ _

theorem M4_countA {α : Type} (C : Circ α) (i0 s : ℕ) (hi0 : i0 ∈ actQ C)
    (h1 : segBase C i0 ≤ s) (h2 : s ≤ segBase C i0 + tcnt C i0) :
    (actQ C).countP (fun i => decide (segBase C i = s)) =
      if s = segBase C i0 then 1 else 0 := by
  split_ifs with hs
  · exact M4_countP_point (actQ C) (M4_actQ_nodup C) (fun y => segBase C y = s) i0 hi0
      (fun y hy => ⟨fun h => by
          have := M4_uniq_seg C (s := s) hy hi0 (by omega) (by omega) h1 h2
          exact this,
        fun h => by subst h; exact hs.symm⟩)
  · apply M4_countP_none
    intro y hy hyes
    have := M4_uniq_seg C (s := s) hy hi0 (by omega) (by omega) h1 h2
    subst this
    exact hs hyes.symm

theorem M4_countB {α : Type} (C : Circ α) (i0 s : ℕ) (hi0 : i0 ∈ actQ C)
    (h1 : segBase C i0 ≤ s) (h2 : s ≤ segBase C i0 + tcnt C i0) :
    (actQ C).countP (fun i => decide (segBase C i + tcnt C i = s)) =
      if s = segBase C i0 + tcnt C i0 then 1 else 0 := by
  split_ifs with hs
  · exact M4_countP_point (actQ C) (M4_actQ_nodup C) (fun y => segBase C y + tcnt C y = s) i0 hi0
      (fun y hy => ⟨fun h => by
          have := M4_uniq_seg C (s := s) hy hi0 (by omega) (by omega) h1 h2
          exact this,
        fun h => by subst h; exact hs.symm⟩)
  · apply M4_countP_none
    intro y hy hyes
    have := M4_uniq_seg C (s := s) hy hi0 (by omega) (by omega) h1 h2
    subst this
    exact hs hyes.symm

theorem M4_cover_seg_readTwice {α : Type} (C : Circ α) (x : ℕ) (hx : x < nSeg C) :
    ∃ i0 ∈ actQ C, segBase C i0 ≤ x ∧ x ≤ segBase C i0 + tcnt C i0 :=
  M4_cover_seg C x hx

theorem M4_gate_elem_lt {α : Type} (C : Circ α) (j : ℕ) (hj : j < C.gates.length) (v : ℕ)
    (hv : v ∈ gateScope C j) : v < nSeg C := by
  unfold gateScope at hv
  simp only [List.mem_append, List.mem_map] at hv
  rcases hv with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · have hqa : q ∈ actQ C := (M4_mem_actQ C q).2 ⟨gateAt C j, M4_gateAt_mem C j hj, hq⟩
    have hjo : j ∈ occList C q := (M4_mem_occList C q j).2 ⟨hj, hq⟩
    have hb := M4_inSeg_block C j q hjo
    have := M4_block_end C q hqa
    omega
  · have hqa : q ∈ actQ C := (M4_mem_actQ C q).2 ⟨gateAt C j, M4_gateAt_mem C j hj, hq⟩
    have hjo : j ∈ occList C q := (M4_mem_occList C q j).2 ⟨hj, hq⟩
    have hb := M4_inSeg_block C j q hjo
    have := M4_block_end C q hqa
    have e : outSeg C j q = inSeg C j q + 1 := rfl
    omega

theorem M4_gate_len {α : Type} (C : Circ α) (k : ℕ) (hk : C.ArityLE k) (j : ℕ)
    (hj : j < C.gates.length) : (gateScope C j).length ≤ 2 * k := by
  unfold gateScope
  simp only [List.length_append, List.length_map]
  have := hk _ (M4_gateAt_mem C j hj)
  change (gateAt C j).qubits.length ≤ k at this
  omega

theorem M4_cScope_ne_lt {α : Type} (C : Circ α) :
    ∀ L ∈ cScopes C, L ≠ [] ∧ ∀ v ∈ L, v < nSeg C := by
  intro L hL
  simp only [cScopes, List.mem_append, List.mem_map] at hL
  rcases hL with (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · have hjm : j < C.gates.length := List.mem_range.1 (List.mem_filter.1 hj).1
    have hq : (gateAt C j).qubits ≠ [] := by
      intro h
      have h2 := (List.mem_filter.1 hj).2
      simp [h] at h2
    obtain ⟨q, hqm⟩ := List.exists_mem_of_ne_nil _ hq
    refine ⟨?_, fun v hv => M4_gate_elem_lt C j hjm v hv⟩
    intro h
    have hmem : inSeg C j q ∈ gateScope C j := by
      unfold gateScope
      exact List.mem_append_left _ (List.mem_map_of_mem hqm)
    rw [h] at hmem
    exact List.not_mem_nil hmem
  · have hb := M4_block_end C i hi
    refine ⟨List.cons_ne_nil _ _, fun v hv => ?_⟩
    rw [List.mem_singleton] at hv
    subst hv
    omega
  · have hb := M4_block_end C i hi
    refine ⟨List.cons_ne_nil _ _, fun v hv => ?_⟩
    rw [List.mem_singleton] at hv
    subst hv
    omega

theorem M4_cScope_len {α : Type} (C : Circ α) (k : ℕ) (hk : C.ArityLE k) (h1 : 1 ≤ k) :
    ∀ L ∈ cScopes C, L.length ≤ 2 * k := by
  intro L hL
  simp only [cScopes, List.mem_append, List.mem_map] at hL
  rcases hL with (⟨j, hj, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
  · exact M4_gate_len C k hk j (List.mem_range.1 (List.mem_filter.1 hj).1)
  · simp only [List.length_singleton]; omega
  · simp only [List.length_singleton]; omega

theorem M4_getD_mem {β : Type} (L : List β) (c : ℕ) (hc : c < L.length) (d : β) :
    L.getD c d ∈ L := by
  rw [List.getD_eq_getElem _ _ hc]
  exact List.getElem_mem hc

theorem M4_list_range_sum (g : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map g).sum = ∑ j ∈ Finset.range m, g j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem M4_sum_ind_bool {α : Type} (L : List α) (q : α → Bool) :
    (L.map fun a => if q a then 1 else 0).sum = L.countP q := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : q a = true <;> simp [List.countP_cons, h, ih, Nat.add_comm]

theorem M4_tcnt_eq_sum {α : Type} (C : Circ α) (i : ℕ) :
    tcnt C i = ∑ j ∈ Finset.range C.gates.length,
      if (gateAt C j).qubits.contains i then 1 else 0 := by
  unfold tcnt occList
  rw [← List.countP_eq_length_filter, ← M4_sum_ind_bool, M4_list_range_sum]

theorem M4_dom {α : Type} (C : Circ α) (x : Fin (cShape C).n) : (cShape C).dom x = 2 := by
  have hx : x.val < nSeg C := x.isLt
  show max 1 ((List.replicate (nSeg C) 2).getD x.val 1) = 2
  simp [List.getD_eq_getElem?_getD, hx]

theorem M4_filter_scope {α : Type} (C : Circ α) (c : Fin (cShape C).m) :
    (Finset.univ.filter fun x : Fin (cShape C).n => x ∈ (cShape C).scope c) = (cShape C).scope c := by
  ext x
  simp

theorem M4_hw {α : Type} (C : Circ α) (x : Fin (cShape C).n) : (cShape C).width x = 1 := by
  unfold Shape.width
  rw [M4_dom C x]
  norm_num

theorem M4_cwidth_eq {α : Type} (C : Circ α) (c : Fin (cShape C).m) :
    (cShape C).cwidth c = ((Finset.univ.filter fun x => x ∈ (cShape C).scope c).card : ℝ) := by
  unfold Shape.cwidth
  rw [M4_filter_scope C c]
  simp [M4_hw C]

theorem M4_card_le {α : Type} (C : Circ α) (c : Fin (cShape C).m) :
    (Finset.univ.filter fun x => x ∈ (cShape C).scope c).card ≤
      ((cScopes C).getD c.val []).length := by
  have hc : c.val < (cScopes C).length := c.isLt
  calc (Finset.univ.filter fun x => x ∈ (cShape C).scope c).card
      ≤ (((cScopes C).getD c.val []).toFinset).card := by
        apply Finset.card_le_card_of_injOn (fun x : Fin (cShape C).n => x.val)
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          exact Finset.mem_coe.2 (List.mem_toFinset.2 ((M4_mem_scope C c x).1 hx.2))
        · intro x _ y _ h
          exact Fin.ext h
    _ ≤ ((cScopes C).getD c.val []).length := List.toFinset_card_le _

theorem M4_scope_nonempty {α : Type} (C : Circ α) (c : Fin (cShape C).m) :
    (cShape C).scope c |>.Nonempty := by
  have hc : c.val < (cScopes C).length := c.isLt
  have hne := M4_cScope_ne_lt C _ (M4_getD_mem (cScopes C) c.val hc [])
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne.1
  have hvn := hne.2 v hv
  exact ⟨⟨v, hvn⟩, (M4_mem_scope C c ⟨v, hvn⟩).2 hv⟩

theorem M4_readTwice {α : Type} (C : Circ α) : ReadTwice (cShape C) := by
  intro x
  have hx : x.val < nSeg C := x.isLt
  obtain ⟨i0, hi0, h1, h2⟩ := M4_cover_seg C x.val hx
  rw [M4_card_scope, M4_countP_split, M4_countG C i0 x.val hi0 h1 h2,
    M4_countA C i0 x.val hi0 h1 h2, M4_countB C i0 x.val hi0 h1 h2]
  have ht := M4_tcnt_pos C i0 hi0
  split_ifs <;> omega

theorem M4_count_le (A : Finset ℕ) (qs : List ℕ) :
    ∑ i ∈ A, (if qs.contains i then 1 else 0) ≤ qs.length := by
  rw [← Finset.card_filter]
  refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le qs)
  intro x hx
  rw [Finset.mem_filter] at hx
  rw [List.mem_toFinset]
  simpa using hx.2

theorem M4_nSeg_le {α : Type} (C : Circ α) (k : ℕ) (hk : C.ArityLE k) :
    nSeg C ≤ 2 * k * C.m := by
  have hnseg : nSeg C = ∑ i ∈ (actQ C).toFinset, (tcnt C i + 1) := by
    unfold nSeg
    exact (List.sum_toFinset _ (M4_actQ_nodup C)).symm
  have hsum : ∑ i ∈ (actQ C).toFinset, tcnt C i ≤ k * C.m := by
    have e : ∑ i ∈ (actQ C).toFinset, tcnt C i =
        ∑ i ∈ (actQ C).toFinset, ∑ j ∈ Finset.range C.gates.length,
          (if (gateAt C j).qubits.contains i then 1 else 0) :=
      Finset.sum_congr rfl (fun i _ => M4_tcnt_eq_sum C i)
    rw [e, Finset.sum_comm]
    calc ∑ j ∈ Finset.range C.gates.length, ∑ i ∈ (actQ C).toFinset,
          (if (gateAt C j).qubits.contains i then 1 else 0)
        ≤ ∑ j ∈ Finset.range C.gates.length, (gateAt C j).qubits.length :=
          Finset.sum_le_sum (fun j _ => M4_count_le _ _)
      _ ≤ ∑ j ∈ Finset.range C.gates.length, k := Finset.sum_le_sum (fun j hj => by
          have hjm := Finset.mem_range.1 hj
          have := hk _ (M4_gateAt_mem C j hjm)
          change (gateAt C j).qubits.length ≤ k at this
          exact this)
      _ = k * C.gates.length := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
  have hle : ∑ i ∈ (actQ C).toFinset, (tcnt C i + 1) ≤ ∑ i ∈ (actQ C).toFinset, 2 * tcnt C i := by
    apply Finset.sum_le_sum
    intro i hi
    have := M4_tcnt_pos C i (List.mem_toFinset.1 hi)
    omega
  rw [← Finset.mul_sum] at hle
  rw [hnseg]
  calc ∑ i ∈ (actQ C).toFinset, (tcnt C i + 1)
      ≤ 2 * ∑ i ∈ (actQ C).toFinset, tcnt C i := hle
    _ ≤ 2 * (k * C.gates.length) := Nat.mul_le_mul_left 2 hsum
    _ = 2 * k * C.gates.length := by ring

theorem cShape_n (C : Circ α) : (cShape C).n = nSeg C := rfl

theorem cShape_m (C : Circ α) : (cShape C).m = (cScopes C).length := rfl

theorem cShape_dom (C : Circ α) (x : Fin (cShape C).n) : (cShape C).dom x = 2 :=
  M4_dom C x

theorem cShape_reduced {R : Type} [CommRing R] (C : Circ R) (hC : C.Shape) (h : actQ C ≠ []) :
    (cShape C).Reduced := by
  have hpos : 0 < (actQ C).length := List.length_pos_iff.2 h
  have hm : 0 < (cScopes C).length := by
    unfold cScopes
    simp only [List.length_append, List.length_map]
    omega
  refine ⟨hm, fun c => M4_scope_nonempty C c, fun x => le_of_eq (cShape_dom C x).symm, fun x => ?_⟩
  have hcard := M4_readTwice C x
  have hpos2 : 0 < (Finset.univ.filter fun c : Fin (cShape C).m =>
      x ∈ (cShape C).scope c).card := by
    rw [hcard]
    norm_num
  obtain ⟨c, hc⟩ := Finset.card_pos.1 hpos2
  exact ⟨c, (Finset.mem_filter.1 hc).2⟩

theorem cShape_readTwice {R : Type} [CommRing R] (C : Circ R) (hC : C.Shape) :
    ReadTwice (cShape C) :=
  M4_readTwice C

theorem nSeg_le {R : Type} [CommRing R] (C : Circ R) (k : ℕ) (hC : C.Shape) (hk : C.ArityLE k)
    (h1 : 1 ≤ k) : nSeg C ≤ 2 * k * C.m :=
  M4_nSeg_le C k hk

theorem cShape_totalWidth_le {R : Type} [CommRing R] (C : Circ R) (k : ℕ) (hC : C.Shape)
    (hk : C.ArityLE k) (h1 : 1 ≤ k) : (cShape C).totalWidth ≤ 4 * (k : ℝ) * C.m := by
  unfold Shape.totalWidth
  simp only [M4_cwidth_eq]
  have hswap : ∑ c : Fin (cShape C).m,
      ((Finset.univ.filter fun x => x ∈ (cShape C).scope c).card : ℝ) =
      ∑ x : Fin (cShape C).n,
      ((Finset.univ.filter fun c => x ∈ (cShape C).scope c).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  rw [hswap]
  have h2 : ∀ x : Fin (cShape C).n,
      ((Finset.univ.filter fun c => x ∈ (cShape C).scope c).card : ℝ) = 2 :=
    fun x => by rw [M4_readTwice C x]; norm_num
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb : nSeg C ≤ 2 * k * C.m := M4_nSeg_le C k hk
  have hb' : (nSeg C : ℝ) ≤ 2 * k * C.m := by exact_mod_cast hb
  have hn : ((cShape C).n : ℝ) = (nSeg C : ℝ) := rfl
  rw [hn]
  linarith

theorem cShape_maxWidth_le {R : Type} [CommRing R] (C : Circ R) (k : ℕ) (hC : C.Shape)
    (hk : C.ArityLE k) (h1 : 1 ≤ k) (h : actQ C ≠ []) :
    1 ≤ (cShape C).maxWidth ∧ (cShape C).maxWidth ≤ 2 * (k : ℝ) := by
  have hpos : 0 < (actQ C).length := List.length_pos_iff.2 h
  have hm : 0 < (cScopes C).length := by
    unfold cScopes
    simp only [List.length_append, List.length_map]
    omega
  have : Nonempty (Fin (cShape C).m) := ⟨⟨0, hm⟩⟩
  have hcw_le : ∀ c : Fin (cShape C).m, (cShape C).cwidth c ≤ 2 * (k : ℝ) := by
    intro c
    rw [M4_cwidth_eq]
    have hc : c.val < (cScopes C).length := c.isLt
    have h3 := M4_card_le C c
    have h4 := M4_cScope_len C k hk h1 _ (M4_getD_mem (cScopes C) c.val hc [])
    have h3' : ((Finset.univ.filter fun x => x ∈ (cShape C).scope c).card : ℝ) ≤
        (((cScopes C).getD c.val []).length : ℝ) := by exact_mod_cast h3
    have h4' : (((cScopes C).getD c.val []).length : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h4
    linarith
  have hmax : (cShape C).maxWidth ≤ 2 * (k : ℝ) := by
    unfold Shape.maxWidth
    exact ciSup_le hcw_le
  refine ⟨?_, hmax⟩
  have hc0 : (1 : ℝ) ≤ (cShape C).cwidth ⟨0, hm⟩ := by
    rw [M4_cwidth_eq]
    have hne := M4_scope_nonempty C ⟨0, hm⟩
    have hpos3 : 0 < (Finset.univ.filter fun x => x ∈ (cShape C).scope ⟨0, hm⟩).card := by
      rw [M4_filter_scope C ⟨0, hm⟩]
      exact Finset.card_pos.2 hne
    exact_mod_cast hpos3
  have hle : (cShape C).cwidth ⟨0, hm⟩ ≤ (cShape C).maxWidth := by
    unfold Shape.maxWidth
    exact le_ciSup (Finite.bddAbove_range _) (⟨0, hm⟩ : Fin (cShape C).m)
  linarith

end RingCSP.Circ
