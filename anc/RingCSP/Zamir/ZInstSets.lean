module

public import RingCSP.Zamir.ZMulColl
public import RingCSP.Zamir.ZPrime

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

theorem zInst_n (t : LECT) (r r' : List ℕ) : (zInst t r r').n = zN t r := by
  rfl

theorem zInst_W (t : LECT) (r r' : List ℕ) : (zInst t r r').W = zMw t + zW t := by
  rfl

theorem zInst_m (t : LECT) (r r' : List ℕ) : (zInst t r r').m = (zAll t r r').length := by
  unfold SCInst.m
  simp [zInst, zInstT, toSC]

/-- The `getD` of a mapped list at an index below the length. -/
theorem ZInstSets_getD_map {α β : Type} (L : List α) (f : α → β) (j : ℕ) (hj : j < L.length)
    (d : β) : (L.map f).getD j d = f (L[j]) := by
  simp [List.getD_eq_getElem?_getD, hj]

/-- Bounds of the position of bucket `i` inside `[K, R)`. -/
theorem ZInstSets_bnd (t : LECT) (es : List ℕ) (i w : ℕ) (hi : i < es.length)
    (hw : w < zCell t (es.getD i 0)) :
    2 * zm t ≤ 2 * zm t + zOff t es i + w ∧ 2 * zm t + zOff t es i + w < zR t es := by
  have hgetD : es.getD i 0 = es[i] := List.getD_eq_getElem es 0 hi
  rw [hgetD] at hw
  have hL : i < (es.map (zCell t)).length := by simpa using hi
  have hsum : zOff t es i + zCell t es[i] ≤ zS4 t es := by
    unfold zOff zS4
    have h1 := List.sum_take_add_sum_drop (es.map (zCell t)) i
    rw [← List.map_take, List.drop_eq_getElem_cons hL, List.getElem_map, List.sum_cons] at h1
    omega
  unfold zR
  constructor <;> omega

/-- The hash values are positions in `[K, R)` (for outer lists with `B` exponents). -/
theorem zHash_lt (t : LECT) (r r' : List ℕ) (hlen : (zEs r).length = zBm (zm t)) (z : ℕ) :
    2 * zm t ≤ zHash t r r' z ∧ zHash t r r' z < zR t (zEs r) := by
  have hB : 1 ≤ zBm (zm t) := by
    unfold zBm; exact Nat.le_add_left _ _
  have hi : zBucket t r (zLev1 t r z) < (zEs r).length := by
    rw [hlen]; exact mulHash_lt _ _ _ _ hB
  unfold zHash
  exact ZInstSets_bnd t (zEs r) _ _ hi (mulHash_lt _ _ _ _ (zCell_pos t _))

/-- Every element of `zAll` is the set and weight of an index of the instance. -/
theorem ZInstSets_index (t : LECT) (r r' : List ℕ) (x : List ℕ × ℕ) (hx : x ∈ zAll t r r') :
    ∃ j < (zInst t r r').m, (zInst t r r').setOf j = x.1.toFinset ∧
      (zInst t r r').wtOf j = x.2 := by
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
  have hlen : j < (zAll t r r').length := hj
  refine ⟨j, by rw [zInst_m]; exact hlen, ?_, ?_⟩
  · unfold SCInst.setOf
    have hs : (zInst t r r').sets = (zAll t r r').map Prod.fst := rfl
    rw [hs, ZInstSets_getD_map _ _ _ hlen, hget]
  · unfold SCInst.wtOf
    have hw : (zInst t r r').wt = (zAll t r r').map Prod.snd := rfl
    rw [hw, ZInstSets_getD_map _ _ _ hlen, hget]

/-- Every set of the instance is an entry set, a pair set or a padding singleton. -/
theorem zInst_cases (t : LECT) (r r' : List ℕ) (j : ℕ) (hj : j < (zInst t r r').m) :
    (∃ i < zm t, ∃ p ∈ (zEdge t i).2.2,
      zHash t r r' (Nat.pair (zEdge t i).1 p.1) ≠ zHash t r r' (Nat.pair (zEdge t i).2.1 p.1) ∧
      (zInst t r r').setOf j = {zR t (zEs r) + i, zHash t r r' (Nat.pair (zEdge t i).1 p.1),
        zHash t r r' (Nat.pair (zEdge t i).2.1 p.1)} ∧
      (zInst t r r').wtOf j = zMw t + p.2) ∨
    (∃ a < zR t (zEs r), ∃ l < zS4 t (zEs r),
      (zInst t r r').setOf j = {a, zR t (zEs r) + zm t + l} ∧ (zInst t r r').wtOf j = zMw t) ∨
    (∃ k < zPad, (zInst t r r').setOf j = {zR t (zEs r) + zm t + zS4 t (zEs r) + k} ∧
      (zInst t r r').wtOf j = 0) := by
  rw [zInst_m] at hj
  have hlen : j < (zAll t r r').length := hj
  have hx : (zAll t r r')[j] ∈ zAll t r r' := List.getElem_mem hlen
  have hset : (zInst t r r').setOf j = (zAll t r r')[j].1.toFinset := by
    unfold SCInst.setOf
    have hs : (zInst t r r').sets = (zAll t r r').map Prod.fst := rfl
    rw [hs, ZInstSets_getD_map _ _ _ hlen]
  have hwt : (zInst t r r').wtOf j = (zAll t r r')[j].2 := by
    unfold SCInst.wtOf
    have hw : (zInst t r r').wt = (zAll t r r').map Prod.snd := rfl
    rw [hw, ZInstSets_getD_map _ _ _ hlen]
  rw [hset, hwt]
  generalize (zAll t r r')[j] = x at hx ⊢
  unfold zAll at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · unfold zEntrySets at hx
      obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨p, hp, hx⟩ := List.mem_filterMap.mp hx
      by_cases hc : zHash t r r' (Nat.pair (zEdge t i).1 p.1) =
          zHash t r r' (Nat.pair (zEdge t i).2.1 p.1)
      · simp [hc] at hx
      · simp [hc] at hx
        subst hx
        left
        refine ⟨i, List.mem_range.mp hi, p, hp, hc, ?_, ?_⟩
        · ext; simp
        · rfl
    · unfold zPairSets at hx
      obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨l, hl, hx⟩ := List.mem_map.mp hx
      subst hx
      right; left
      refine ⟨a, List.mem_range.mp ha, l, List.mem_range.mp hl, ?_, rfl⟩
      ext; simp
  · unfold zPadSets at hx
    obtain ⟨k, hk, hx⟩ := List.mem_map.mp hx
    subst hx
    right; right
    refine ⟨k, List.mem_range.mp hk, ?_, rfl⟩
    ext; simp

theorem zInst_entry (t : LECT) (r r' : List ℕ) (i : ℕ) (hi : i < zm t) (p : ℕ × ℕ)
    (hp : p ∈ (zEdge t i).2.2)
    (hne : zHash t r r' (Nat.pair (zEdge t i).1 p.1) ≠ zHash t r r' (Nat.pair (zEdge t i).2.1 p.1)) :
    ∃ j < (zInst t r r').m,
      (zInst t r r').setOf j = {zR t (zEs r) + i, zHash t r r' (Nat.pair (zEdge t i).1 p.1),
        zHash t r r' (Nat.pair (zEdge t i).2.1 p.1)} ∧
      (zInst t r r').wtOf j = zMw t + p.2 := by
  have hx : ([zR t (zEs r) + i, zHash t r r' (Nat.pair (zEdge t i).1 p.1),
      zHash t r r' (Nat.pair (zEdge t i).2.1 p.1)], zMw t + p.2) ∈ zAll t r r' := by
    unfold zAll
    apply List.mem_append_left
    apply List.mem_append_left
    unfold zEntrySets
    refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
    refine List.mem_filterMap.mpr ⟨p, hp, ?_⟩
    simp [hne]
  obtain ⟨j, hj, hset, hwt⟩ := ZInstSets_index t r r' _ hx
  refine ⟨j, hj, ?_, hwt⟩
  rw [hset]
  ext; simp

theorem zInst_pair (t : LECT) (r r' : List ℕ) (a : ℕ) (ha : a < zR t (zEs r)) (l : ℕ)
    (hl : l < zS4 t (zEs r)) :
    ∃ j < (zInst t r r').m, (zInst t r r').setOf j = {a, zR t (zEs r) + zm t + l} ∧
      (zInst t r r').wtOf j = zMw t := by
  have hx : ([a, zR t (zEs r) + zm t + l], zMw t) ∈ zAll t r r' := by
    unfold zAll
    apply List.mem_append_left
    apply List.mem_append_right
    unfold zPairSets
    exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha,
      List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩⟩
  obtain ⟨j, hj, hset, hwt⟩ := ZInstSets_index t r r' _ hx
  refine ⟨j, hj, ?_, hwt⟩
  rw [hset]
  ext; simp

theorem zInst_pad (t : LECT) (r r' : List ℕ) (k : ℕ) (hk : k < zPad) :
    ∃ j < (zInst t r r').m,
      (zInst t r r').setOf j = {zR t (zEs r) + zm t + zS4 t (zEs r) + k} ∧
      (zInst t r r').wtOf j = 0 := by
  have hx : ([zR t (zEs r) + zm t + zS4 t (zEs r) + k], 0) ∈ zAll t r r' := by
    unfold zAll
    apply List.mem_append_right
    unfold zPadSets
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  obtain ⟨j, hj, hset, hwt⟩ := ZInstSets_index t r r' _ hx
  refine ⟨j, hj, ?_, hwt⟩
  rw [hset]
  ext; simp

end RingCSP.Zamir
