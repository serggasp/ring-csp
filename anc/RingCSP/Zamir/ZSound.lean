module

public import RingCSP.Zamir.ZLower

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- Two distinct sets of a family sharing a point: the union is smaller than the sum of the sizes. -/
theorem ZSound_ov (S : Finset ℕ) (f : ℕ → Finset ℕ) (j1 j2 a : ℕ)
    (h1 : j1 ∈ S) (h2 : j2 ∈ S) (hne : j1 ≠ j2) (ha1 : a ∈ f j1) (ha2 : a ∈ f j2) :
    (S.biUnion f).card < ∑ j ∈ S, (f j).card := by
  classical
  have key1 : S.biUnion f = f j1 ∪ (S.erase j1).biUnion f := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, hx⟩
      by_cases hjj : j = j1
      · subst hjj
        exact Or.inl hx
      · exact Or.inr ⟨j, ⟨hjj, hj⟩, hx⟩
    · rintro (hx | ⟨j, ⟨_, hj⟩, hx⟩)
      · exact ⟨j1, h1, hx⟩
      · exact ⟨j, hj, hx⟩
  have hcard := Finset.card_union_add_card_inter (f j1) ((S.erase j1).biUnion f)
  have hB : ((S.erase j1).biUnion f).card ≤ ∑ j ∈ S.erase j1, (f j).card :=
    Finset.card_biUnion_le
  have hint : 0 < (f j1 ∩ (S.erase j1).biUnion f).card := by
    apply Finset.card_pos.mpr
    exact ⟨a, Finset.mem_inter.mpr ⟨ha1, Finset.mem_biUnion.mpr
      ⟨j2, Finset.mem_erase.mpr ⟨hne.symm, h2⟩, ha2⟩⟩⟩
  have hsum : ∑ j ∈ S, (f j).card = (f j1).card + ∑ j ∈ S.erase j1, (f j).card :=
    (Finset.add_sum_erase S (fun j => (f j).card) h1).symm
  rw [key1, hsum]
  omega

/-- The sets of an entry or a pair meet `[K, R)`-free regions as in `ZLower`: one `U`-point each. -/
theorem ZSound_term (t : LECT) (r r' : List ℕ) (hlen : (zEs r).length = zBm (zm t)) (j : ℕ)
    (hj : j < (zInst t r r').m) :
    zMw t * ((zInst t r r').setOf j ∩
      Finset.Ico (zR t (zEs r)) (zR t (zEs r) + (zm t + zS4 t (zEs r)))).card ≤
      (zInst t r r').wtOf j := by
  rcases zInst_cases t r r' j hj with
    ⟨i, hi, p, hp, hne, hset, hwt⟩ | ⟨a, ha, l, hl, hset, hwt⟩ | ⟨k, hk, hset, hwt⟩
  · have hh1 := zHash_lt t r r' hlen (Nat.pair (zEdge t i).1 p.1)
    have hh2 := zHash_lt t r r' hlen (Nat.pair (zEdge t i).2.1 p.1)
    have hcard : ((zInst t r r').setOf j ∩
        Finset.Ico (zR t (zEs r)) (zR t (zEs r) + (zm t + zS4 t (zEs r)))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_inter, hset, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ico] at hx hy
      omega
    have h1 : zMw t * ((zInst t r r').setOf j ∩
        Finset.Ico (zR t (zEs r)) (zR t (zEs r) + (zm t + zS4 t (zEs r)))).card ≤ zMw t := by
      have := Nat.mul_le_mul_left (zMw t) hcard
      rwa [mul_one] at this
    rw [hwt]
    omega
  · have hcard : ((zInst t r r').setOf j ∩
        Finset.Ico (zR t (zEs r)) (zR t (zEs r) + (zm t + zS4 t (zEs r)))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_inter, hset, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ico] at hx hy
      omega
    have h1 : zMw t * ((zInst t r r').setOf j ∩
        Finset.Ico (zR t (zEs r)) (zR t (zEs r) + (zm t + zS4 t (zEs r)))).card ≤ zMw t := by
      have := Nat.mul_le_mul_left (zMw t) hcard
      rwa [mul_one] at this
    rw [hwt]
    exact h1
  · have hempty : (zInst t r r').setOf j ∩
        Finset.Ico (zR t (zEs r)) (zR t (zEs r) + (zm t + zS4 t (zEs r))) = ∅ := by
      ext x
      simp only [Finset.mem_inter, hset, Finset.mem_singleton, Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exfalso
        omega
      · intro h
        simp at h
    rw [hempty, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

theorem zInst_sound (t : LECT) (r r' : List ℕ) (hlen : (zEs r).length = zBm (zm t))
    (S : Finset ℕ) (hS : (zInst t r r').IsCover S)
    (hw : (zInst t r r').weight S < zBase t r + zMw t) :
    ∃ χ : ℕ → ℕ, (toLEC t).IsProper χ ∧ zBase t r + (toLEC t).cost χ = (zInst t r r').weight S := by
  classical
  have hHlt : ∀ z, zHash t r r' z < zR t (zEs r) := fun z => (zHash_lt t r r' hlen z).2
  -- (1) every edge `i` has an entry set of the cover containing `zR + i`
  have hE : ∀ i, i < zm t → ∃ k, k < (zEdge t i).2.2.length ∧ ∃ j, j ∈ S ∧
      (zInst t r r').setOf j = {zR t (zEs r) + i,
        zHash t r r' (Nat.pair (zEdge t i).1 ((zEdge t i).2.2.getD k (0, 0)).1),
        zHash t r r' (Nat.pair (zEdge t i).2.1 ((zEdge t i).2.2.getD k (0, 0)).1)} ∧
      (zInst t r r').wtOf j = zMw t + ((zEdge t i).2.2.getD k (0, 0)).2 ∧
      zHash t r r' (Nat.pair (zEdge t i).1 ((zEdge t i).2.2.getD k (0, 0)).1) ≠
        zHash t r r' (Nat.pair (zEdge t i).2.1 ((zEdge t i).2.2.getD k (0, 0)).1) := by
    intro i hi
    have hcov : zR t (zEs r) + i ∈ S.biUnion (zInst t r r').setOf := by
      rw [hS.2, Finset.mem_range, zInst_n]
      unfold zN
      omega
    obtain ⟨j, hjS, hjm⟩ := Finset.mem_biUnion.mp hcov
    rcases zInst_cases t r r' j (hS.1 j hjS) with
      ⟨i', hi', p', hp', hne', hset', hwt'⟩ | ⟨a, ha, l, hl, hset', hwt'⟩ | ⟨k, hk, hset', hwt'⟩
    · simp only [hset', Finset.mem_insert, Finset.mem_singleton] at hjm
      have h1 := hHlt (Nat.pair (zEdge t i').1 p'.1)
      have h2 := hHlt (Nat.pair (zEdge t i').2.1 p'.1)
      have hii : i' = i := by omega
      subst i'
      obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp'
      have hgk : (zEdge t i).2.2.getD k (0, 0) = p' := by
        rw [List.getD_eq_getElem _ _ hk, hpk]
      refine ⟨k, hk, j, hjS, ?_, ?_, ?_⟩
      · rw [hgk]
        exact hset'
      · rw [hgk]
        exact hwt'
      · rw [hgk]
        exact hne'
    · exfalso
      simp only [hset', Finset.mem_insert, Finset.mem_singleton] at hjm
      omega
    · exfalso
      simp only [hset', Finset.mem_singleton] at hjm
      omega
  choose! χ hχlt jf hjS' hjset hjwt hjne using hE
  -- (2) every pair index `l` has a pair set of the cover containing `zR + zm + l`
  have hP : ∀ l, l < zS4 t (zEs r) → ∃ j, j ∈ S ∧ ∃ a, a < zR t (zEs r) ∧
      (zInst t r r').setOf j = {a, zR t (zEs r) + zm t + l} ∧
      (zInst t r r').wtOf j = zMw t := by
    intro l hl
    have hcov : zR t (zEs r) + zm t + l ∈ S.biUnion (zInst t r r').setOf := by
      rw [hS.2, Finset.mem_range, zInst_n]
      unfold zN
      omega
    obtain ⟨j, hjS, hjm⟩ := Finset.mem_biUnion.mp hcov
    rcases zInst_cases t r r' j (hS.1 j hjS) with
      ⟨i', hi', p', hp', hne', hset', hwt'⟩ | ⟨a, ha, l', hl', hset', hwt'⟩ | ⟨k, hk, hset', hwt'⟩
    · exfalso
      simp only [hset', Finset.mem_insert, Finset.mem_singleton] at hjm
      have h1 := hHlt (Nat.pair (zEdge t i').1 p'.1)
      have h2 := hHlt (Nat.pair (zEdge t i').2.1 p'.1)
      omega
    · have hl2 : l' = l := by
        simp only [hset', Finset.mem_insert, Finset.mem_singleton] at hjm
        omega
      subst l'
      exact ⟨j, hjS, a, ha, hset', hwt'⟩
    · exfalso
      simp only [hset', Finset.mem_singleton] at hjm
      omega
  choose! qf hqS qa hqa hqset hqwt using hP
  -- (3) no two distinct sets of the cover share a point of `U = [R, R + m + S4)`
  have hUdis : ∀ j1 ∈ S, ∀ j2 ∈ S, j1 ≠ j2 → ∀ u, zR t (zEs r) ≤ u →
      u < zR t (zEs r) + (zm t + zS4 t (zEs r)) →
      u ∈ (zInst t r r').setOf j1 → u ∈ (zInst t r r').setOf j2 → False := by
    intro j1 h1 j2 h2 hne u hu1 hu2 hu3 hu4
    have hov := ZSound_ov S
      (fun j => (zInst t r r').setOf j ∩
        Finset.Ico (zR t (zEs r)) (zR t (zEs r) + (zm t + zS4 t (zEs r)))) j1 j2 u h1 h2 hne
      (Finset.mem_inter.mpr ⟨hu3, Finset.mem_Ico.mpr ⟨hu1, hu2⟩⟩)
      (Finset.mem_inter.mpr ⟨hu4, Finset.mem_Ico.mpr ⟨hu1, hu2⟩⟩)
    have hcover : Finset.Ico (zR t (zEs r)) (zR t (zEs r) + (zm t + zS4 t (zEs r))) ⊆
        S.biUnion (fun j => (zInst t r r').setOf j ∩
          Finset.Ico (zR t (zEs r)) (zR t (zEs r) + (zm t + zS4 t (zEs r)))) := by
      intro x hx
      have hxN : x ∈ S.biUnion (zInst t r r').setOf := by
        rw [hS.2, Finset.mem_range, zInst_n]
        rw [Finset.mem_Ico] at hx
        unfold zN
        omega
      obtain ⟨j, hjS, hxj⟩ := Finset.mem_biUnion.mp hxN
      exact Finset.mem_biUnion.mpr ⟨j, hjS, Finset.mem_inter.mpr ⟨hxj, hx⟩⟩
    have hcardU := Finset.card_le_card hcover
    rw [Nat.card_Ico] at hcardU
    have hsumw : zMw t * ∑ j ∈ S, ((zInst t r r').setOf j ∩
        Finset.Ico (zR t (zEs r)) (zR t (zEs r) + (zm t + zS4 t (zEs r)))).card ≤
        (zInst t r r').weight S := by
      rw [Finset.mul_sum]
      unfold SCInst.weight
      exact Finset.sum_le_sum (fun j hj => ZSound_term t r r' hlen j (hS.1 j hj))
    have hbase : zBase t r = zMw t * (zm t + zS4 t (zEs r)) := rfl
    have hcount : zm t + zS4 t (zEs r) + 1 ≤ ∑ j ∈ S, ((zInst t r r').setOf j ∩
        Finset.Ico (zR t (zEs r)) (zR t (zEs r) + (zm t + zS4 t (zEs r)))).card := by
      omega
    have hmul : zMw t * (zm t + zS4 t (zEs r) + 1) ≤ zMw t * ∑ j ∈ S, ((zInst t r r').setOf j ∩
        Finset.Ico (zR t (zEs r)) (zR t (zEs r) + (zm t + zS4 t (zEs r)))).card :=
      Nat.mul_le_mul_left _ hcount
    have hid : zMw t * (zm t + zS4 t (zEs r) + 1) = zMw t * (zm t + zS4 t (zEs r)) + zMw t := by
      ring
    omega
  -- (4) the chosen sets: the entry sets of the edges and the pair sets
  obtain ⟨F, hF⟩ : ∃ F : Finset ℕ,
      F = (Finset.range (zm t)).image jf ∪ (Finset.range (zS4 t (zEs r))).image qf :=
    ⟨_, rfl⟩
  have hFS : F ⊆ S := by
    intro x hx
    rw [hF, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩ | ⟨l, hl, rfl⟩
    · exact hjS' i (Finset.mem_range.mp hi)
    · exact hqS l (Finset.mem_range.mp hl)
  have hinjJ : Set.InjOn jf ↑(Finset.range (zm t)) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_range.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_range.mp (Finset.mem_coe.mp hy)
    have hmem : zR t (zEs r) + x ∈ (zInst t r r').setOf (jf x) := by
      rw [hjset x hx']
      simp
    rw [hxy, hjset y hy'] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have h1 := hHlt (Nat.pair (zEdge t y).1 ((zEdge t y).2.2.getD (χ y) (0, 0)).1)
    have h2 := hHlt (Nat.pair (zEdge t y).2.1 ((zEdge t y).2.2.getD (χ y) (0, 0)).1)
    omega
  have hinjQ : Set.InjOn qf ↑(Finset.range (zS4 t (zEs r))) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_range.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_range.mp (Finset.mem_coe.mp hy)
    have hmem : zR t (zEs r) + zm t + x ∈ (zInst t r r').setOf (qf x) := by
      rw [hqset x hx']
      simp
    rw [hxy, hqset y hy'] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have h1 := hqa y hy'
    omega
  have hdisjF : Disjoint ((Finset.range (zm t)).image jf)
      ((Finset.range (zS4 t (zEs r))).image qf) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨l, hl, hql⟩ := Finset.mem_image.mp hx2
    have hm : zR t (zEs r) + zm t + l ∈ (zInst t r r').setOf (jf i) := by
      rw [← hql, hqset l (Finset.mem_range.mp hl)]
      simp
    rw [hjset i (Finset.mem_range.mp hi)] at hm
    have h1 := hHlt (Nat.pair (zEdge t i).1 ((zEdge t i).2.2.getD (χ i) (0, 0)).1)
    have h2 := hHlt (Nat.pair (zEdge t i).2.1 ((zEdge t i).2.2.getD (χ i) (0, 0)).1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have := Finset.mem_range.mp hi
    omega
  -- (5) every set of the cover outside the chosen ones is a padding singleton
  have hpad : ∀ j ∈ S, j ∉ F → (zInst t r r').wtOf j = 0 ∧
      ((zInst t r r').setOf j ∩ Finset.range (zR t (zEs r))).card = 0 := by
    intro j hjS hjF
    rcases zInst_cases t r r' j (hS.1 j hjS) with
      ⟨i, hi, p, hp, hne, hset, hwt⟩ | ⟨a, ha, l, hl, hset, hwt⟩ | ⟨k, hk, hset, hwt⟩
    · exfalso
      have hmem : zR t (zEs r) + i ∈ (zInst t r r').setOf j := by
        rw [hset]
        simp
      have hmem' : zR t (zEs r) + i ∈ (zInst t r r').setOf (jf i) := by
        rw [hjset i hi]
        simp
      have hEq : j = jf i := by
        by_contra hc
        exact hUdis j hjS (jf i) (hjS' i hi) hc (zR t (zEs r) + i) (by omega) (by omega)
          hmem hmem'
      apply hjF
      rw [hF, hEq]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
    · exfalso
      have hmem : zR t (zEs r) + zm t + l ∈ (zInst t r r').setOf j := by
        rw [hset]
        simp
      have hmem' : zR t (zEs r) + zm t + l ∈ (zInst t r r').setOf (qf l) := by
        rw [hqset l hl]
        simp
      have hEq : j = qf l := by
        by_contra hc
        exact hUdis j hjS (qf l) (hqS l hl) hc (zR t (zEs r) + zm t + l) (by omega) (by omega)
          hmem hmem'
      apply hjF
      rw [hF, hEq]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl, rfl⟩)
    · refine ⟨hwt, ?_⟩
      rw [hset]
      apply Finset.card_eq_zero.mpr
      ext x
      constructor
      · intro hx
        rw [Finset.mem_inter, Finset.mem_singleton, Finset.mem_range] at hx
        exfalso
        omega
      · intro hx
        simp at hx
  -- (6) weights and sizes of the chosen sets
  have hwS : ∑ j ∈ S, (zInst t r r').wtOf j = ∑ j ∈ F, (zInst t r r').wtOf j :=
    (Finset.sum_subset hFS (fun j hjS hjF => (hpad j hjS hjF).1)).symm
  have hwF : ∑ j ∈ F, (zInst t r r').wtOf j =
      ∑ i ∈ Finset.range (zm t), (zMw t + ((toLEC t).pick χ i).2) +
        ∑ l ∈ Finset.range (zS4 t (zEs r)), zMw t := by
    rw [hF, Finset.sum_union hdisjF, Finset.sum_image hinjJ, Finset.sum_image hinjQ]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      exact hjwt i (Finset.mem_range.mp hi)
    · apply Finset.sum_congr rfl
      intro l hl
      exact hqwt l (Finset.mem_range.mp hl)
  have hsub1 : ∑ j ∈ F, ((zInst t r r').setOf j ∩ Finset.range (zR t (zEs r))).card =
      ∑ j ∈ S, ((zInst t r r').setOf j ∩ Finset.range (zR t (zEs r))).card :=
    Finset.sum_subset hFS (fun j hjS hjF => (hpad j hjS hjF).2)
  have hQsum : ∑ j ∈ S, ((zInst t r r').setOf j ∩ Finset.range (zR t (zEs r))).card =
      zR t (zEs r) := by
    rw [← hsub1, hF, Finset.sum_union hdisjF, Finset.sum_image hinjJ, Finset.sum_image hinjQ]
    have e1 : ∑ i ∈ Finset.range (zm t),
        ((zInst t r r').setOf (jf i) ∩ Finset.range (zR t (zEs r))).card =
        ∑ i ∈ Finset.range (zm t), 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have h1 := hHlt (Nat.pair (zEdge t i).1 ((zEdge t i).2.2.getD (χ i) (0, 0)).1)
      have h2 := hHlt (Nat.pair (zEdge t i).2.1 ((zEdge t i).2.2.getD (χ i) (0, 0)).1)
      have hsetEq : (zInst t r r').setOf (jf i) ∩ Finset.range (zR t (zEs r)) =
          {zHash t r r' (Nat.pair (zEdge t i).1 ((zEdge t i).2.2.getD (χ i) (0, 0)).1),
            zHash t r r' (Nat.pair (zEdge t i).2.1 ((zEdge t i).2.2.getD (χ i) (0, 0)).1)} := by
        ext x
        rw [hjset i hi']
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range]
        constructor
        · rintro ⟨h | h | h, hx⟩ <;> first | omega | (right; exact h) | (left; exact h)
        · rintro (h | h)
          · exact ⟨Or.inr (Or.inl h), by omega⟩
          · exact ⟨Or.inr (Or.inr h), by omega⟩
      rw [hsetEq, Finset.card_pair_eq_two_iff.mpr (hjne i hi')]
    have e2 : ∑ l ∈ Finset.range (zS4 t (zEs r)),
        ((zInst t r r').setOf (qf l) ∩ Finset.range (zR t (zEs r))).card =
        ∑ l ∈ Finset.range (zS4 t (zEs r)), 1 := by
      apply Finset.sum_congr rfl
      intro l hl
      have hl' := Finset.mem_range.mp hl
      have h1 := hqa l hl'
      have hsetEq : (zInst t r r').setOf (qf l) ∩ Finset.range (zR t (zEs r)) =
          {qa l} := by
        ext x
        rw [hqset l hl']
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range]
        constructor
        · rintro ⟨h | h, hx⟩
          · exact h ▸ rfl
          · omega
        · intro h
          exact ⟨Or.inl h, by omega⟩
      rw [hsetEq, Finset.card_singleton]
    rw [e1, e2]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    unfold zR
    omega
  -- (7) at most one set of the cover contains a point below `R`
  have hQdis : ∀ j1 ∈ S, ∀ j2 ∈ S, j1 ≠ j2 → ∀ a, a < zR t (zEs r) →
      a ∈ (zInst t r r').setOf j1 → a ∈ (zInst t r r').setOf j2 → False := by
    intro j1 h1 j2 h2 hne a ha ha1 ha2
    have hov := ZSound_ov S
      (fun j => (zInst t r r').setOf j ∩ Finset.range (zR t (zEs r))) j1 j2 a h1 h2 hne
      (Finset.mem_inter.mpr ⟨ha1, Finset.mem_range.mpr ha⟩)
      (Finset.mem_inter.mpr ⟨ha2, Finset.mem_range.mpr ha⟩)
    have hcover : Finset.range (zR t (zEs r)) ⊆
        S.biUnion (fun j => (zInst t r r').setOf j ∩ Finset.range (zR t (zEs r))) := by
      intro x hx
      have hxN : x ∈ S.biUnion (zInst t r r').setOf := by
        rw [hS.2, Finset.mem_range, zInst_n]
        rw [Finset.mem_range] at hx
        unfold zN
        omega
      obtain ⟨j, hjS, hxj⟩ := Finset.mem_biUnion.mp hxN
      exact Finset.mem_biUnion.mpr ⟨j, hjS, Finset.mem_inter.mpr ⟨hxj, Finset.mem_range.mpr
        (Finset.mem_range.mp hx)⟩⟩
    have hcardQ := Finset.card_le_card hcover
    rw [Finset.card_range] at hcardQ
    rw [hQsum] at hov
    omega
  -- (8) the colouring
  have hcost : (toLEC t).cost χ = ∑ i ∈ Finset.range (zm t), ((toLEC t).pick χ i).2 := rfl
  refine ⟨χ, ⟨fun i hi => hχlt i hi, ?_⟩, ?_⟩
  · intro i hi j hj hij hinc hcol
    unfold LECInst.Incident at hinc
    have hcol' : ((zEdge t i).2.2.getD (χ i) (0, 0)).1 =
        ((zEdge t j).2.2.getD (χ j) (0, 0)).1 := hcol
    have hjne' : jf i ≠ jf j := by
      intro h
      have hm : zR t (zEs r) + i ∈ (zInst t r r').setOf (jf i) := by
        rw [hjset i hi]
        simp
      rw [h, hjset j hj] at hm
      have h1 := hHlt (Nat.pair (zEdge t j).1 ((zEdge t j).2.2.getD (χ j) (0, 0)).1)
      have h2 := hHlt (Nat.pair (zEdge t j).2.1 ((zEdge t j).2.2.getD (χ j) (0, 0)).1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    rcases hinc with h | h | h | h
    · have h' : (zEdge t i).1 = (zEdge t j).1 := h
      exact hQdis (jf i) (hjS' i hi) (jf j) (hjS' j hj) hjne'
        (zHash t r r' (Nat.pair (zEdge t i).1 ((zEdge t i).2.2.getD (χ i) (0, 0)).1))
        (hHlt _)
        (by rw [hjset i hi]; simp)
        (by
          rw [hjset j hj]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right; left
          rw [h', hcol'])
    · have h' : (zEdge t i).1 = (zEdge t j).2.1 := h
      exact hQdis (jf i) (hjS' i hi) (jf j) (hjS' j hj) hjne'
        (zHash t r r' (Nat.pair (zEdge t i).1 ((zEdge t i).2.2.getD (χ i) (0, 0)).1))
        (hHlt _)
        (by rw [hjset i hi]; simp)
        (by
          rw [hjset j hj]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right; right
          rw [h', hcol'])
    · have h' : (zEdge t i).2.1 = (zEdge t j).1 := h
      exact hQdis (jf i) (hjS' i hi) (jf j) (hjS' j hj) hjne'
        (zHash t r r' (Nat.pair (zEdge t i).2.1 ((zEdge t i).2.2.getD (χ i) (0, 0)).1))
        (hHlt _)
        (by rw [hjset i hi]; simp)
        (by
          rw [hjset j hj]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right; left
          rw [h', hcol'])
    · have h' : (zEdge t i).2.1 = (zEdge t j).2.1 := h
      exact hQdis (jf i) (hjS' i hi) (jf j) (hjS' j hj) hjne'
        (zHash t r r' (Nat.pair (zEdge t i).2.1 ((zEdge t i).2.2.getD (χ i) (0, 0)).1))
        (hHlt _)
        (by rw [hjset i hi]; simp)
        (by
          rw [hjset j hj]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right; right
          rw [h', hcol'])
  · unfold SCInst.weight
    rw [hwS, hwF, hcost, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    unfold zBase
    ring

end RingCSP.Zamir
