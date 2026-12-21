module

public import RingCSP.Cont.YDefs

@[expose] public section

namespace RingCSP.Cont.Y

open Finset RingCSPSpecCont RingCSP.Cont

theorem yOther_lt {n r j : ℕ} (_hr : r < n) (h1 : 1 ≤ j) (hj : j < n) :
    yOther r j < n ∧ yOther r j ≠ r := by
  unfold yOther; split_ifs <;> omega

theorem getD_le_vwSum (I : VDigraph) (u : ℕ) : I.vw.getD u 0 ≤ vwSum I := by
  unfold vwSum
  by_cases h : u < I.vw.length
  · rw [List.getD_eq_getElem _ _ h]; exact List.le_sum_of_mem (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

theorem yArcWt_le (I : VDigraph) (mode : YMode) {w : ℕ} (hw : w ≤ I.G.W) :
    yArcWt I mode w ≤ yW I := by
  unfold yArcWt yW
  cases mode
  · exact Nat.zero_le _
  · nlinarith
  · exact Nat.mul_le_mul_left _ (by omega)

theorem yDetWt_le (I : VDigraph) (mode : YMode) (u : ℕ) : yDetWt I mode u ≤ yW I := by
  have := getD_le_vwSum I u
  unfold yDetWt yW
  cases mode
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  all_goals nlinarith

theorem mem_yD_arcs (I : VDigraph) {mode : YMode} {r : ℕ} {ab : Bool} {A : Finset ℕ} {x y w : ℕ} :
    (x, y, w) ∈ (yD I mode r ab A).arcs ↔
      (∃ u < I.G.n, u ≠ r ∧ x = 2 * u ∧ y = 2 * u + 1 ∧ w = 0) ∨
      (∃ i < I.G.arcs.length, i ∈ A ∧ x = 2 * (I.G.arcs.getD i (0, 0, 0)).1 + 1 ∧
        y = 2 * (I.G.arcs.getD i (0, 0, 0)).2.1 ∧ w = yArcWt I mode (I.G.arcs.getD i (0, 0, 0)).2.2) ∨
      (x = 2 * r ∧ y = 2 * I.G.n ∧ w = 0) ∨
      (x = 2 * I.G.n + (I.G.n - 1) ∧ y = 2 * r + 1 ∧ w = 0) ∨
      (∃ j, 1 ≤ j ∧ j < I.G.n ∧
        ((x = 2 * I.G.n + (j - 1) ∧ y = 2 * yOther r j ∧ w = yDetWt I mode (yOther r j)) ∨
         (x = 2 * yOther r j + 1 ∧ y = 2 * I.G.n + j ∧ w = 0) ∨
         ((ab = true ∨ r < yOther r j) ∧ x = 2 * I.G.n + (j - 1) ∧ y = 2 * I.G.n + j ∧ w = 0))) := by
  unfold yD
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, List.mem_flatMap,
    List.mem_range'_1, List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, decide_eq_true_eq,
    List.mem_ite_nil_right, Bool.or_eq_true, or_false]
  constructor
  · rintro (((⟨u, ⟨h1, h2⟩, rfl, rfl, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl, rfl, rfl⟩) | h | h) |
      ⟨j, ⟨h1, h2⟩, (h | h) | ⟨h3, h⟩⟩)
    · exact Or.inl ⟨u, h1, h2, rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨i, h1, h2, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, h1, by omega, Or.inl h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, h1, by omega, Or.inr (Or.inl h)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, h1, by omega, Or.inr (Or.inr ⟨by simpa using h3, h⟩)⟩)))
  · rintro (⟨u, h1, h2, rfl, rfl, rfl⟩ | ⟨i, h1, h2, rfl, rfl, rfl⟩ | h | h |
      ⟨j, h1, h2, h | h | ⟨h3, h⟩⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨u, ⟨h1, h2⟩, rfl, rfl, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, ⟨h1, h2⟩, rfl, rfl, rfl⟩))
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr ⟨j, ⟨h1, by omega⟩, Or.inl (Or.inl h)⟩
    · exact Or.inr ⟨j, ⟨h1, by omega⟩, Or.inl (Or.inr h)⟩
    · exact Or.inr ⟨j, ⟨h1, by omega⟩, Or.inr ⟨by simpa using h3, by simpa using h⟩⟩

/-- The pairs `(tail, head)` of the arcs of `D_r` are distinct. -/
theorem yD_nodup (I : VDigraph) (hwf : I.WellFormed) (mode : YMode) (r : ℕ) (hr : r < I.G.n)
    (ab : Bool) (A : Finset ℕ) :
    ((yD I mode r ab A).arcs.map fun a => (a.1, a.2.1)).Nodup := by
  have hG : ∀ i < I.G.arcs.length, (I.G.arcs.getD i (0, 0, 0)).1 < I.G.n ∧
      (I.G.arcs.getD i (0, 0, 0)).2.1 < I.G.n := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    have := hwf.1.1 _ (List.getElem_mem hi)
    exact ⟨this.1, this.2.1⟩
  have hO := fun j (h1 : 1 ≤ j) (hj : j < I.G.n) => yOther_lt hr h1 hj
  unfold yD
  simp only [List.map_append, List.map_map, List.map_flatMap, List.map_cons, List.map_nil,
    Function.comp_def]
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · refine (List.nodup_range.filter _).map ?_
    intro a b h; simp only [Prod.mk.injEq] at h; omega
  · refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
    intro x hx y hy hxy
    simp only [List.mem_filter, List.mem_range] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have hnd := hwf.1.2
    rw [List.nodup_iff_injective_get] at hnd
    have := @hnd ⟨x, by simpa using hx.1⟩ ⟨y, by simpa using hy.1⟩ (by
      simp only [List.get_eq_getElem, List.getElem_map]
      rw [List.getD_eq_getElem _ _ hx.1, List.getD_eq_getElem _ _ hy.1] at hxy
      rw [Prod.mk.injEq]; omega)
    simpa using this
  · intro a ha b hb
    simp only [List.mem_map, List.mem_filter, List.mem_range] at ha hb
    obtain ⟨u, -, rfl⟩ := ha
    obtain ⟨i, -, rfl⟩ := hb
    simp only [ne_eq, Prod.mk.injEq]; omega
  · simp only [List.nodup_cons, List.mem_cons, or_false, Prod.mk.injEq,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    omega
  · intro a ha b hb
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, List.mem_cons,
      List.mem_nil_iff, or_false] at ha hb
    rcases ha with ⟨u, hu, rfl⟩ | ⟨i, ⟨hi, -⟩, rfl⟩ <;>
      rcases hb with rfl | rfl <;> simp only [ne_eq, Prod.mk.injEq] <;> omega
  · rw [List.nodup_flatMap]
    refine ⟨fun j hj => ?_, ?_⟩
    · simp only [List.mem_range'_1] at hj
      have := hO j hj.1 (by omega)
      split <;> simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, or_false, Prod.mk.injEq,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] <;> omega
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range' (s := 1) (n := I.G.n - 1))
      intro j j' hj hj' hne
      simp only [List.mem_range'_1] at hj hj'
      have h1 := hO j hj.1 (by omega)
      have h2 := hO j' hj'.1 (by omega)
      rw [Function.onFun, List.disjoint_left]
      intro p hp hp'
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map,
        List.mem_ite_nil_right] at hp hp'
      rcases hp with (rfl | rfl) | ⟨q, ⟨-, hq⟩, rfl⟩ <;>
        rcases hp' with (h | h) | ⟨q', ⟨-, hq'⟩, h⟩ <;>
        (try subst hq) <;> (try subst hq') <;> simp only [Prod.mk.injEq] at h <;> omega
  · intro a ha b hb
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, List.mem_cons,
      List.mem_nil_iff, or_false, List.mem_flatMap, List.mem_range'_1, List.mem_ite_nil_right] at ha hb
    obtain ⟨j, hj, hb⟩ := hb
    have h1 := hO j hj.1 (by omega)
    rcases ha with (⟨u, hu, rfl⟩ | ⟨i, ⟨hi, -⟩, rfl⟩) | rfl | rfl <;>
      rcases hb with (rfl | rfl) | ⟨q, ⟨-, hq⟩, rfl⟩ <;> (try subst hq) <;>
      simp only [ne_eq, Prod.mk.injEq] <;> first | omega | (have := hG i hi; omega)

theorem yD_wf (I : VDigraph) (hwf : I.WellFormed) (mode : YMode) (r : ℕ) (hr : r < I.G.n)
    (ab : Bool) (A : Finset ℕ) :
    (yD I mode r ab A).WellFormed ∧ (yD I mode r ab A).n = 3 * I.G.n ∧
      (yD I mode r ab A).arcs.length ≤ 4 * I.G.n + A.card ∧
      yW I ≤ (I.G.n * I.G.W + 1) * (I.G.W + 1) := by
  refine ⟨⟨?_, yD_nodup I hwf mode r hr ab A⟩, rfl, ?_⟩
  · rintro ⟨x, y, w⟩ ha
    rw [mem_yD_arcs] at ha
    show x < 3 * I.G.n ∧ y < 3 * I.G.n ∧ x ≠ y ∧ w ≤ yW I
    have hW1 : 1 ≤ yW I := by unfold yW; exact Nat.mul_pos (by omega) (by omega)
    rcases ha with ⟨u, hu, -, rfl, rfl, rfl⟩ | ⟨i, hi, -, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨j, h1, hj, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩⟩
    · omega
    · rw [List.getD_eq_getElem _ _ hi]
      have := hwf.1.1 _ (List.getElem_mem hi)
      exact ⟨by omega, by omega, by omega, yArcWt_le I mode this.2.2.2⟩
    · omega
    · omega
    · have := yOther_lt hr h1 hj
      exact ⟨by omega, by omega, by omega, yDetWt_le I mode _⟩
    · have := yOther_lt hr h1 hj
      omega
    · omega
  · constructor
    · unfold yD
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
        List.length_flatMap]
      have h1 := List.length_filter_le (fun x => decide (x ≠ r)) (List.range I.G.n)
      rw [List.length_range] at h1
      have h2 : ((List.range I.G.arcs.length).filter fun x => decide (x ∈ A)).length ≤ A.card := by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        exact Finset.card_le_card (fun x hx => by simp at hx; exact hx.2)
      have key : ∀ f : ℕ → ℕ, (∀ x, f x ≤ 3) →
          ((List.range' 1 (I.G.n - 1)).map f).sum ≤ 3 * (I.G.n - 1) := by
        intro f hf
        have := List.sum_le_length_nsmul ((List.range' 1 (I.G.n - 1)).map f) 3 (by
          intro x hx; simp only [List.mem_map] at hx; obtain ⟨j, -, rfl⟩ := hx; exact hf j)
        simpa [mul_comm] using this
      have h3 := key (fun a => 0 + 1 + 1 + (if (ab || decide (r < yOther r a)) = true then
        [(2 * I.G.n + (a - 1), 2 * I.G.n + a, 0)] else []).length) (fun x => by split <;> simp)
      omega
    · unfold yW
      have : vwSum I ≤ I.G.n * I.G.W := by
        unfold vwSum
        have := List.sum_le_length_nsmul I.vw I.G.W hwf.2.2.1
        rw [hwf.2.1, smul_eq_mul] at this
        exact this
      exact Nat.mul_le_mul_right _ (by omega)

end RingCSP.Cont.Y
