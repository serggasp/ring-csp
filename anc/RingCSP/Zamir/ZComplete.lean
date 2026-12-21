module

public import RingCSP.Zamir.ZInstSets
public import RingCSP.Zamir.ZCodes

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- Ends of edge `i` are distinct (private copy of `ZCodes_ne`). -/
theorem ZComplete_ne (t : LECT) (hwf : (toLEC t).WellFormed) (i : ℕ) (hi : i < zm t) :
    (zEdge t i).1 ≠ (zEdge t i).2.1 := by
  have he : zEdge t i ∈ t.2.2 := by
    rw [zEdge, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  exact (hwf _ he).2.2.1

/-- The entry picked by a proper colouring lies in the list of its edge (private copy). -/
theorem ZComplete_pick_mem (t : LECT) (χ : ℕ → ℕ) (hχ : (toLEC t).IsProper χ) (i : ℕ)
    (hi : i < zm t) : (toLEC t).pick χ i ∈ (zEdge t i).2.2 := by
  have h : χ i < (zEdge t i).2.2.length := hχ.1 i hi
  show (zEdge t i).2.2.getD (χ i) (0, 0) ∈ (zEdge t i).2.2
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-- The entry set of edge `i` for the picked entry of a proper colouring with injective `h`. -/
theorem ZComplete_entry_index (t : LECT) (hwf : (toLEC t).WellFormed) (r r' : List ℕ)
    (χ : ℕ → ℕ) (hχ : (toLEC t).IsProper χ)
    (hinj : Set.InjOn (zHash t r r') (↑(zX t χ) : Set ℕ)) (i : ℕ) (hi : i < zm t) :
    ∃ j < (zInst t r r').m,
      (zInst t r r').setOf j = {zR t (zEs r) + i,
        zHash t r r' (Nat.pair (zEdge t i).1 ((toLEC t).pick χ i).1),
        zHash t r r' (Nat.pair (zEdge t i).2.1 ((toLEC t).pick χ i).1)} ∧
      (zInst t r r').wtOf j = zMw t + ((toLEC t).pick χ i).2 := by
  have hA : Nat.pair (zEdge t i).1 ((toLEC t).pick χ i).1 ∈ zX t χ := by
    unfold zX
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, Finset.mem_insert_self _ _⟩
  have hB : Nat.pair (zEdge t i).2.1 ((toLEC t).pick χ i).1 ∈ zX t χ := by
    unfold zX
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hne : zHash t r r' (Nat.pair (zEdge t i).1 ((toLEC t).pick χ i).1) ≠
      zHash t r r' (Nat.pair (zEdge t i).2.1 ((toLEC t).pick χ i).1) := by
    intro heq
    have h := Nat.pair_eq_pair.1 (hinj (Finset.mem_coe.2 hA) (Finset.mem_coe.2 hB) heq)
    exact ZComplete_ne t hwf i hi h.1
  obtain ⟨j, hj, hs, hw⟩ := zInst_entry t r r' i hi ((toLEC t).pick χ i)
    (ZComplete_pick_mem t χ hχ i hi) hne
  exact ⟨j, hj, hs, hw⟩

/-- **Completeness**: a proper colouring on whose elements `h` is injective gives a cover of
weight `base + cost`. -/
theorem zInst_complete (t : LECT) (hwf : (toLEC t).WellFormed) (r r' : List ℕ)
    (hlen : (zEs r).length = zBm (zm t)) (χ : ℕ → ℕ) (hχ : (toLEC t).IsProper χ)
    (hinj : Set.InjOn (zHash t r r') (↑(zX t χ) : Set ℕ)) :
    ∃ S : Finset ℕ, (zInst t r r').IsCover S ∧
      (zInst t r r').weight S = zBase t r + (toLEC t).cost χ := by
  -- entry sets, pair sets and padding singletons, indexed by the instance
  have hE : ∀ i : ℕ, ∃ j : ℕ, i < zm t → (j < (zInst t r r').m ∧
      (zInst t r r').setOf j = {zR t (zEs r) + i,
        zHash t r r' (Nat.pair (zEdge t i).1 ((toLEC t).pick χ i).1),
        zHash t r r' (Nat.pair (zEdge t i).2.1 ((toLEC t).pick χ i).1)} ∧
      (zInst t r r').wtOf j = zMw t + ((toLEC t).pick χ i).2) := by
    intro i
    by_cases hi : i < zm t
    · obtain ⟨j, hj⟩ := ZComplete_entry_index t hwf r r' χ hχ hinj i hi
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose jE hjE using hE
  -- positions: `P` the hash values of the codes, `F` the free positions in `[0, R)`
  obtain ⟨P, hP⟩ : ∃ P : Finset ℕ, P = (zX t χ).image (zHash t r r') := ⟨_, rfl⟩
  have hPcard : P.card = 2 * zm t := by
    rw [hP, Finset.card_image_of_injOn hinj, (zX_card t hwf χ hχ).1]
  have hPlt : ∀ x ∈ P, x < zR t (zEs r) := by
    intro x hx
    rw [hP] at hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hx
    exact (zHash_lt t r r' hlen w).2
  have hPsub : P ⊆ Finset.range (zR t (zEs r)) := fun x hx => Finset.mem_range.2 (hPlt x hx)
  obtain ⟨F, hF⟩ : ∃ F : Finset ℕ, F = Finset.range (zR t (zEs r)) \ P := ⟨_, rfl⟩
  have hFmem : ∀ x, x ∈ F ↔ x < zR t (zEs r) ∧ x ∉ P := by
    intro x
    rw [hF, Finset.mem_sdiff, Finset.mem_range]
  have hFcard : F.card = zS4 t (zEs r) := by
    rw [hF, Finset.card_sdiff_of_subset hPsub, Finset.card_range, hPcard]
    unfold zR
    omega
  obtain ⟨g, hgF, hgsurj⟩ : ∃ g : Fin (zS4 t (zEs r)) → ℕ, (∀ y, g y ∈ F) ∧
      (∀ x ∈ F, ∃ y, g y = x) :=
    ⟨F.orderEmbOfFin hFcard, fun y => Finset.orderEmbOfFin_mem F hFcard y,
      fun x hx => by
        have h : x ∈ Set.range (F.orderEmbOfFin hFcard) := by
          rw [Finset.range_orderEmbOfFin]
          exact hx
        exact Set.mem_range.1 h⟩
  have hgR : ∀ y, g y < zR t (zEs r) := fun y => ((hFmem _).1 (hgF y)).1
  -- pair sets `{g y, R + m + y}`
  have hPr : ∀ y : Fin (zS4 t (zEs r)), ∃ j : ℕ, (j < (zInst t r r').m ∧
      (zInst t r r').setOf j = {g y, zR t (zEs r) + zm t + (y : ℕ)} ∧
      (zInst t r r').wtOf j = zMw t) := by
    intro y
    obtain ⟨j, hj⟩ := zInst_pair t r r' (g y) (hgR y) (y : ℕ) y.isLt
    exact ⟨j, hj⟩
  choose jP hjP using hPr
  -- padding singletons
  have hPd : ∀ k : ℕ, ∃ j : ℕ, k < zPad → (j < (zInst t r r').m ∧
      (zInst t r r').setOf j = {zR t (zEs r) + zm t + zS4 t (zEs r) + k} ∧
      (zInst t r r').wtOf j = 0) := by
    intro k
    by_cases hk : k < zPad
    · obtain ⟨j, hj⟩ := zInst_pad t r r' k hk
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose jQ hjQ using hPd
  -- injectivity and disjointness of the three families
  have hEinj : ∀ i, i < zm t → ∀ i', i' < zm t → jE i = jE i' → i = i' := by
    intro i hi i' hi' hij
    have h1 : zR t (zEs r) + i ∈ (zInst t r r').setOf (jE i') := by
      rw [← hij, (hjE i hi).2.1]
      simp
    rw [(hjE i' hi').2.1] at h1
    have b1 := (zHash_lt t r r' hlen (Nat.pair (zEdge t i').1 ((toLEC t).pick χ i').1)).2
    have b2 := (zHash_lt t r r' hlen (Nat.pair (zEdge t i').2.1 ((toLEC t).pick χ i').1)).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    omega
  have hPinj : ∀ y y' : Fin (zS4 t (zEs r)), jP y = jP y' → y = y' := by
    intro y y' hyy
    have h1 : zR t (zEs r) + zm t + (y : ℕ) ∈ (zInst t r r').setOf (jP y') := by
      rw [← hyy, (hjP y).2.1]
      simp
    rw [(hjP y').2.1] at h1
    have := hgR y'
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    apply Fin.ext
    omega
  have hAB : ∀ i, i < zm t → ∀ y : Fin (zS4 t (zEs r)), jE i ≠ jP y := by
    intro i hi y heq
    have h1 : zR t (zEs r) + zm t + (y : ℕ) ∈ (zInst t r r').setOf (jE i) := by
      rw [heq, (hjP y).2.1]
      simp
    rw [(hjE i hi).2.1] at h1
    have b1 := (zHash_lt t r r' hlen (Nat.pair (zEdge t i).1 ((toLEC t).pick χ i).1)).2
    have b2 := (zHash_lt t r r' hlen (Nat.pair (zEdge t i).2.1 ((toLEC t).pick χ i).1)).2
    have hy := y.isLt
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    omega
  have hAC : ∀ i, i < zm t → ∀ k, k < zPad → jE i ≠ jQ k := by
    intro i hi k hk heq
    have h1 : zR t (zEs r) + zm t + zS4 t (zEs r) + k ∈ (zInst t r r').setOf (jE i) := by
      rw [heq, (hjQ k hk).2.1]
      simp
    rw [(hjE i hi).2.1] at h1
    have b1 := (zHash_lt t r r' hlen (Nat.pair (zEdge t i).1 ((toLEC t).pick χ i).1)).2
    have b2 := (zHash_lt t r r' hlen (Nat.pair (zEdge t i).2.1 ((toLEC t).pick χ i).1)).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    omega
  have hBC : ∀ y : Fin (zS4 t (zEs r)), ∀ k, k < zPad → jP y ≠ jQ k := by
    intro y k hk heq
    have h1 : zR t (zEs r) + zm t + zS4 t (zEs r) + k ∈ (zInst t r r').setOf (jP y) := by
      rw [heq, (hjQ k hk).2.1]
      simp
    rw [(hjP y).2.1] at h1
    have hy := y.isLt
    have := hgR y
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    omega
  -- the cover
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.range (zm t)).image jE ∪
      Finset.univ.image jP ∪ (Finset.range zPad).image jQ := ⟨_, rfl⟩
  have hSmem : ∀ j, j ∈ S ↔ (∃ i, i < zm t ∧ jE i = j) ∨ (∃ y, jP y = j) ∨
      (∃ k, k < zPad ∧ jQ k = j) := by
    intro j
    rw [hS]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_univ,
      true_and, or_assoc]
  have hn : (zInst t r r').n = zR t (zEs r) + zm t + zS4 t (zEs r) + zPad := rfl
  have hbd : ∀ j ∈ S, ∀ x ∈ (zInst t r r').setOf j, x < (zInst t r r').n := by
    intro j hj x hx
    rw [hn]
    rcases (hSmem j).1 hj with ⟨i, hi, rfl⟩ | ⟨y, rfl⟩ | ⟨k, hk, rfl⟩
    · rw [(hjE i hi).2.1] at hx
      have b1 := (zHash_lt t r r' hlen (Nat.pair (zEdge t i).1 ((toLEC t).pick χ i).1)).2
      have b2 := (zHash_lt t r r' hlen (Nat.pair (zEdge t i).2.1 ((toLEC t).pick χ i).1)).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    · rw [(hjP y).2.1] at hx
      have := hgR y
      have := y.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    · rw [(hjQ k hk).2.1] at hx
      simp only [Finset.mem_singleton] at hx
      omega
  have hcov : ∀ x, x < (zInst t r r').n → ∃ j ∈ S, x ∈ (zInst t r r').setOf j := by
    intro x hx
    rw [hn] at hx
    by_cases h1 : x < zR t (zEs r)
    · by_cases hxP : x ∈ P
      · rw [hP] at hxP
        obtain ⟨w, hw, hwx⟩ := Finset.mem_image.1 hxP
        unfold zX at hw
        obtain ⟨i, hi, hw'⟩ := Finset.mem_biUnion.1 hw
        have hi' : i < zm t := Finset.mem_range.1 hi
        rcases Finset.mem_insert.1 hw' with rfl | hw''
        · refine ⟨jE i, (hSmem _).2 (Or.inl ⟨i, hi', rfl⟩), ?_⟩
          rw [(hjE i hi').2.1, ← hwx]
          simp
        · rw [Finset.mem_singleton] at hw''
          refine ⟨jE i, (hSmem _).2 (Or.inl ⟨i, hi', rfl⟩), ?_⟩
          rw [(hjE i hi').2.1, ← hwx, hw'']
          simp
      · obtain ⟨y, hy⟩ := hgsurj x ((hFmem x).2 ⟨h1, hxP⟩)
        refine ⟨jP y, (hSmem _).2 (Or.inr (Or.inl ⟨y, rfl⟩)), ?_⟩
        rw [(hjP y).2.1, hy]
        simp
    · by_cases h2 : x < zR t (zEs r) + zm t
      · refine ⟨jE (x - zR t (zEs r)), (hSmem _).2 (Or.inl ⟨x - zR t (zEs r), by omega, rfl⟩), ?_⟩
        rw [(hjE (x - zR t (zEs r)) (by omega)).2.1]
        exact Finset.mem_insert.2 (Or.inl (by omega))
      · by_cases h3 : x < zR t (zEs r) + zm t + zS4 t (zEs r)
        · refine ⟨jP ⟨x - zR t (zEs r) - zm t, by omega⟩,
            (hSmem _).2 (Or.inr (Or.inl ⟨_, rfl⟩)), ?_⟩
          rw [(hjP _).2.1]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (by
            show x = zR t (zEs r) + zm t + (x - zR t (zEs r) - zm t)
            omega))
        · refine ⟨jQ (x - (zR t (zEs r) + zm t + zS4 t (zEs r))), (hSmem _).2
            (Or.inr (Or.inr ⟨x - (zR t (zEs r) + zm t + zS4 t (zEs r)), by omega, rfl⟩)), ?_⟩
          rw [(hjQ _ (by omega)).2.1]
          exact Finset.mem_singleton.2 (by omega)
  -- the three weight sums
  have hinjE : Set.InjOn jE ↑(Finset.range (zm t)) := fun i hi i' hi' h =>
    hEinj i (Finset.mem_range.1 (Finset.mem_coe.1 hi)) i'
      (Finset.mem_range.1 (Finset.mem_coe.1 hi')) h
  have hinjP : Set.InjOn jP ↑(Finset.univ : Finset (Fin (zS4 t (zEs r)))) :=
    fun y _ y' _ h => hPinj y y' h
  have hdisjAB : Disjoint ((Finset.range (zm t)).image jE) (Finset.univ.image jP) := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hjA
    obtain ⟨y, _, hy⟩ := Finset.mem_image.1 hjB
    exact hAB i (Finset.mem_range.1 hi) y hy.symm
  have hdisjAC : Disjoint ((Finset.range (zm t)).image jE) ((Finset.range zPad).image jQ) := by
    rw [Finset.disjoint_left]
    intro j hjA hjC
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hjA
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.1 hjC
    exact hAC i (Finset.mem_range.1 hi) k (Finset.mem_range.1 hk) hkj.symm
  have hdisjBC : Disjoint (Finset.univ.image jP) ((Finset.range zPad).image jQ) := by
    rw [Finset.disjoint_left]
    intro j hjB hjC
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hjB
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.1 hjC
    exact hBC y k (Finset.mem_range.1 hk) hkj.symm
  have hwE : ∀ i, i < zm t → (zInst t r r').wtOf (jE i) = zMw t + ((toLEC t).pick χ i).2 :=
    fun i hi => (hjE i hi).2.2
  have hwP : ∀ y, (zInst t r r').wtOf (jP y) = zMw t := fun y => (hjP y).2.2
  have hsA : ∑ j ∈ (Finset.range (zm t)).image jE, (zInst t r r').wtOf j =
      ∑ i ∈ Finset.range (zm t), (zMw t + ((toLEC t).pick χ i).2) := by
    rw [Finset.sum_image hinjE]
    exact Finset.sum_congr rfl (fun i hi => hwE i (Finset.mem_range.1 hi))
  have hsB : ∑ j ∈ Finset.univ.image jP, (zInst t r r').wtOf j =
      zS4 t (zEs r) * zMw t := by
    rw [Finset.sum_image hinjP]
    simp only [hwP]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsC : ∑ j ∈ (Finset.range zPad).image jQ, (zInst t r r').wtOf j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
    exact (hjQ k (Finset.mem_range.1 hk)).2.2
  -- the cover and its weight
  have hweight : (zInst t r r').weight S = zBase t r + (toLEC t).cost χ := by
    have hcost : (toLEC t).cost χ = ∑ i ∈ Finset.range (zm t), ((toLEC t).pick χ i).2 := rfl
    have hbase : zBase t r = zMw t * (zm t + zS4 t (zEs r)) := rfl
    unfold SCInst.weight
    rw [hS, Finset.sum_union (Finset.disjoint_union_left.2 ⟨hdisjAC, hdisjBC⟩),
      Finset.sum_union hdisjAB, hsA, hsB, hsC, hcost, hbase, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  refine ⟨S, ?_, hweight⟩
  unfold SCInst.IsCover
  refine ⟨?_, ?_⟩
  · intro j hj
    rcases (hSmem j).1 hj with ⟨i, hi, rfl⟩ | ⟨y, rfl⟩ | ⟨k, hk, rfl⟩
    · exact (hjE i hi).1
    · exact (hjP y).1
    · exact (hjQ k hk).1
  · ext x
    rw [Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, hx⟩
      exact hbd j hj x hx
    · intro hx
      obtain ⟨j, hj, hxj⟩ := hcov x hx
      exact ⟨j, hj, hxj⟩

end RingCSP.Zamir
