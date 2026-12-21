module

public import RingCSP.TSPA.Defs
public import RingCSP.Cont.HSparsify

@[expose] public section

namespace RingCSP.TSPA

open RingCSPSpecCont RingCSPSpecHamSparse RingCSP.Cont

/-- Filtering the zipped arcs by their mask bit, read off by index. -/
theorem SubLink_zip_filter {α : Type} (d : α) : ∀ (l : List α) (m : List Bool),
    ((l.zip m).filter fun p => p.2).map Prod.fst =
      ((List.range l.length).filter fun i => m.getD i false).map fun i => l.getD i d
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, b :: m => by
    have ih := SubLink_zip_filter d l m
    cases b <;> simp_all [List.range_succ_eq_map, List.filter_map, Function.comp_def]

/-- Counting the indices of the arcs with tail `v`. -/
theorem SubLink_count {α : Type} (d : ℕ × ℕ × α) (v : ℕ) : ∀ (l : List (ℕ × ℕ × α)),
    ((List.range l.length).filter fun i => (l.getD i d).1 = v).length =
      (l.filter fun a => a.1 = v).length
  | [] => by simp
  | a :: l => by
    have ih := SubLink_count d v l
    simp_all [List.range_succ_eq_map, List.filter_map, Function.comp_def, List.filter_cons]
    split_ifs <;> simp_all

/-- The cost of an arc of the integer copy is the cast of its weight. -/
theorem SubLink_arcCost_toZ (G : Digraph) (u v : ℕ) :
    (toZ G).arcCost u v = ((G.arcWt u v : ℕ) : ℤ) := by
  unfold ZDigraph.arcCost Digraph.arcWt toZ
  simp only [List.find?_map, Function.comp_def, Option.map_map]
  cases hf : G.arcs.find? (fun a => a.1 = u ∧ a.2.1 = v) <;> simp

theorem toZ_wf {G : Digraph} (hwf : G.WellFormed) : (toZ G).WellFormed := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact ⟨(hwf.1 b hb).1, (hwf.1 b hb).2.1, (hwf.1 b hb).2.2.1⟩
  · rw [toZ, List.map_map]
    exact hwf.2

theorem toZ_isHam (G : Digraph) (s : Fin G.n → Fin G.n) : (toZ G).IsHam s ↔ G.IsHam s := by
  have hA : ∀ u v, (toZ G).IsArc u v ↔ G.IsArc u v := by
    intro u v
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hc
      simp only [Prod.mk.injEq] at hbe
      obtain ⟨h1, h2, -⟩ := hbe
      exact ⟨b.2.2, by rw [show (u, v, b.2.2) = b from by rw [← h1, ← h2]]; exact hb⟩
    · rintro ⟨w, hw⟩
      exact ⟨(w : ℤ), List.mem_map.mpr ⟨(u, v, w), hw, rfl⟩⟩
  unfold ZDigraph.IsHam Digraph.IsHam
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun v => (hA _ _).1 (h1 v), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun v => (hA _ _).2 (h1 v), h2⟩

theorem toZ_hamCost (G : Digraph) (s : Fin G.n → Fin G.n) :
    (toZ G).hamCost s = ((G.hamWt s : ℕ) : ℤ) := by
  unfold ZDigraph.hamCost Digraph.hamWt
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ => SubLink_arcCost_toZ G _ _

theorem toZ_sub (G : Digraph) (mask : List Bool) : (toZ G).sub mask = toZ (subDig G mask) := by
  unfold ZDigraph.sub toZ subDig
  simp only [List.zip_map_left, List.filter_map, List.map_map, Function.comp_def]
  rfl

theorem subDig_eq_restrictG (G : Digraph) (mask : List Bool) :
    subDig G mask =
      restrictG G ((List.range G.arcs.length).filter fun i => mask.getD i false).toFinset := by
  have hf : (List.range G.arcs.length).filter (fun i =>
      decide (i ∈ ((List.range G.arcs.length).filter fun i => mask.getD i false).toFinset)) =
      (List.range G.arcs.length).filter fun i => mask.getD i false := by
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    simp [hi']
  unfold subDig restrictG
  rw [hf, SubLink_zip_filter (0, 0, 0) G.arcs mask]

theorem subDig_wf {G : Digraph} (hwf : G.WellFormed) (mask : List Bool) :
    (subDig G mask).WellFormed := by
  rw [subDig_eq_restrictG]
  exact (restrictG_wellFormed G hwf _).1

theorem subDig_ham {G : Digraph} (hwf : G.WellFormed) (mask : List Bool) (s : Fin G.n → Fin G.n)
    (hs : (subDig G mask).IsHam s) : G.IsHam s ∧ (subDig G mask).hamWt s = G.hamWt s := by
  have hIff : ∀ u v, (subDig G mask).IsArc u v ↔
      (restrictG G ((List.range G.arcs.length).filter fun i => mask.getD i false).toFinset).IsArc u v := by
    intro u v
    rw [subDig_eq_restrictG]
  have hW : ∀ u v, (subDig G mask).arcWt u v =
      (restrictG G ((List.range G.arcs.length).filter fun i => mask.getD i false).toFinset).arcWt u v := by
    intro u v
    rw [subDig_eq_restrictG]
  obtain ⟨h1, h2⟩ := hs
  have hs' : (restrictG G ((List.range G.arcs.length).filter fun i => mask.getD i false).toFinset).IsHam s :=
    ⟨fun v => (hIff _ _).1 (h1 v), h2⟩
  obtain ⟨h3, h4⟩ := isHam_restrict G hwf _ s hs'
  have h5 : (subDig G mask).hamWt s =
      (restrictG G ((List.range G.arcs.length).filter fun i => mask.getD i false).toFinset).hamWt s := by
    unfold Digraph.hamWt
    exact Finset.sum_congr rfl fun v _ => hW _ _
  exact ⟨h3, h5.trans h4⟩

theorem outIdx_len_eq (H : Digraph) (v : ℕ) : (outIdx H v).length = (toZ H).outDeg v := by
  have e : outIdx H v =
      (List.range H.arcs.length).filter fun i => (H.arcs.getD i (0, 0, 0)).1 = v := rfl
  unfold ZDigraph.outDeg
  simp only [toZ]
  rw [e, SubLink_count (0, 0, 0) v H.arcs]
  simp [List.filter_map, Function.comp_def]

theorem outIdx_le_n {H : Digraph} (hwf : H.WellFormed) (v : ℕ) : (outIdx H v).length ≤ H.n := by
  have hmem : ∀ i ∈ outIdx H v, i < H.arcs.length ∧ (arcAt H i).1 = v := by
    intro i hi
    unfold outIdx at hi
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hi
    exact ⟨List.mem_range.mp h1, of_decide_eq_true h2⟩
  have hnd : (outIdx H v).Nodup := by
    unfold outIdx
    exact List.nodup_range.filter _
  have hA : ∀ i (hi : i < H.arcs.length),
      arcAt H i = (H.arcs.map fun a => (a.1, a.2.1))[i]'(by simpa using hi) := by
    intro i hi
    unfold arcAt
    rw [List.getD_eq_getElem _ _ hi, List.getElem_map]
  have hinj : ∀ x ∈ outIdx H v, ∀ y ∈ outIdx H v, (arcAt H x).2 = (arcAt H y).2 → x = y := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := hmem x hx
    obtain ⟨hy1, hy2⟩ := hmem y hy
    have hpair : arcAt H x = arcAt H y := Prod.ext (hx2.trans hy2.symm) hxy
    rw [hA x hx1, hA y hy1] at hpair
    exact ((hwf.2).getElem_inj_iff).mp hpair
  have hlt : ∀ i ∈ outIdx H v, (arcAt H i).2 < H.n := by
    intro i hi
    obtain ⟨hi1, -⟩ := hmem i hi
    have hget : H.arcs.getD i (0, 0, 0) ∈ H.arcs := by
      rw [List.getD_eq_getElem _ _ hi1]
      exact List.getElem_mem _
    exact (hwf.1 _ hget).2.1
  have hcard : ((outIdx H v).map fun i => (arcAt H i).2).Nodup :=
    List.Nodup.map_on (fun x hx y hy h => hinj x hx y hy h) hnd
  have hsub : ((outIdx H v).map fun i => (arcAt H i).2).toFinset ⊆ Finset.range H.n := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact Finset.mem_range.mpr (hlt i hi)
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hcard, Finset.card_range, List.length_map] at hc
  exact hc

end RingCSP.TSPA
