module

public import RingCSP.Unif.PcUDefs
public import RingCSP.Rcsp.PcA0Choice
public import RingCSP.Rcsp.PcA4Card

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc

private theorem PcUParts_nil_iff (l : List ℕ) (hpos : ∀ i ∈ l, 0 < i) : l.sum = 0 ↔ l = [] := by
  constructor
  · intro h
    cases l with
    | nil => rfl
    | cons a t =>
      have := hpos a (by simp)
      simp at h; omega
  · rintro rfl; rfl

private theorem PcUParts_mem_aux (f : ℕ) : ∀ (n k : ℕ), n ≤ f → ∀ l : List ℕ,
    (l ∈ partsAux f n k ↔ (∀ i ∈ l, 0 < i ∧ i ≤ k) ∧ l.sum = n ∧ l.Pairwise (· ≥ ·)) := by
  induction f with
  | zero =>
    intro n k hn l
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [partsAux, ite_true, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h1, h2, -⟩
      exact (PcUParts_nil_iff l (fun i hi => (h1 i hi).1)).1 h2
  | succ f ih =>
    intro n k hn l
    by_cases hn0 : n = 0
    · subst hn0
      simp only [partsAux, ite_true, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨h1, h2, -⟩
        exact (PcUParts_nil_iff l (fun i hi => (h1 i hi).1)).1 h2
    simp only [partsAux, hn0, ite_false, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨i, hi, l', hl', rfl⟩
      rw [ih (n - (i + 1)) (i + 1) (by omega) l'] at hl'
      obtain ⟨h1, h2, h3⟩ := hl'
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hj
        · constructor <;> omega
        · have := h1 j hj; constructor <;> omega
      · simp only [List.sum_cons, h2]; omega
      · refine List.pairwise_cons.2 ⟨fun j hj => (h1 j hj).2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      cases l with
      | nil => simp at h2; omega
      | cons a t =>
        have ha := h1 a (by simp)
        have hsum : a + t.sum = n := by simpa using h2
        refine ⟨a - 1, ?_, t, ?_, ?_⟩
        · have : a ≤ n := by omega
          omega
        · rw [ih (n - (a - 1 + 1)) (a - 1 + 1) (by omega) t]
          obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 h3
          refine ⟨fun j hj => ⟨(h1 j (by simp [hj])).1, ?_⟩, by omega, hp2⟩
          have := hp1 j hj
          omega
        · congr 1; omega

private theorem PcUParts_nodup_aux (f : ℕ) : ∀ n k, (partsAux f n k).Nodup := by
  induction f with
  | zero => intro n k; simp only [partsAux]; split <;> simp
  | succ f ih =>
    intro n k
    simp only [partsAux]
    split
    · simp
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (ih _ _).map (List.cons_injective), ?_⟩
    refine (List.nodup_range).pairwise_of_forall_ne ?_
    intro a _ b _ hab
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro l h1 h2
    simp only [List.mem_map] at h1 h2
    obtain ⟨l1, -, rfl⟩ := h1
    obtain ⟨l2, -, h⟩ := h2
    simp at h
    omega

/-- **PU01.** Membership in `partsL`. -/
theorem mem_partsL (n : ℕ) (l : List ℕ) :
    l ∈ partsL n ↔ (∀ i ∈ l, 0 < i) ∧ l.sum = n ∧ l.Pairwise (· ≥ ·) := by
  unfold partsL
  rw [PcUParts_mem_aux n n n le_rfl l]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨fun i hi => (h1 i hi).1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ⟨h1 i hi, ?_⟩, h2, h3⟩
    rw [← h2]
    exact List.le_sum_of_mem hi

/-- **PU01.** No repetitions. -/
theorem partsL_nodup (n : ℕ) : (partsL n).Nodup := PcUParts_nodup_aux n n n

private theorem PcUParts_toPart_parts (n : ℕ) {l : List ℕ} (hl : l ∈ partsL n) :
    (toPart n l).parts = (l : Multiset ℕ) := by
  rw [mem_partsL] at hl
  unfold toPart
  rw [dite_eq_left_of_eq_true (eq_true ⟨hl.1, hl.2.1⟩)]

/-- **PU01.** `toPart` is injective on `partsL`. -/
theorem toPart_injOn (n : ℕ) {l l' : List ℕ} (hl : l ∈ partsL n) (hl' : l' ∈ partsL n)
    (h : toPart n l = toPart n l') : l = l' := by
  have h1 := congrArg Nat.Partition.parts h
  rw [PcUParts_toPart_parts n hl, PcUParts_toPart_parts n hl', Multiset.coe_eq_coe] at h1
  rw [mem_partsL] at hl hl'
  exact h1.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) hl.2.2 hl'.2.2

/-- **PU01.** `toPart` is onto. -/
theorem toPart_surj (n : ℕ) (μ : Nat.Partition n) : ∃ l ∈ partsL n, toPart n l = μ := by
  have hmem : μ.parts.sort (· ≥ ·) ∈ partsL n := by
    rw [mem_partsL]
    refine ⟨fun i hi => μ.parts_pos ((Multiset.mem_sort _).1 hi), ?_,
      Multiset.pairwise_sort _ _⟩
    rw [← Multiset.sum_coe, Multiset.sort_eq]
    exact μ.parts_sum
  refine ⟨_, hmem, ?_⟩
  ext1
  rw [PcUParts_toPart_parts n hmem, Multiset.sort_eq]

/-- **PU01.** There are `p(n)` partitions. -/
theorem length_partsL (n : ℕ) : (partsL n).length = pcount n := by
  classical
  rw [← List.toFinset_card_of_nodup (partsL_nodup n), pcount, ← Finset.card_univ]
  refine Finset.card_bij (fun l _ => toPart n l) (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro a ha b hb h
    exact toPart_injOn n (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) h
  · intro μ _
    obtain ⟨l, hl, h⟩ := toPart_surj n μ
    exact ⟨l, List.mem_toFinset.2 hl, h⟩

/-- **PU01.** `μ(x)` is injective on `[0, 2^λ)`. -/
theorem muU_inj (lam x v : ℕ) (hx : x < 2 ^ lam) (hv : v < 2 ^ lam)
    (h : muU lam x = muU lam v) : x = v := by
  have hlen : 2 ^ lam ≤ (partsL (hch lam)).length := by
    rw [length_partsL]; exact (hch_spec lam).2.1
  have hx' : x < (partsL (hch lam)).length := lt_of_lt_of_le hx hlen
  have hv' : v < (partsL (hch lam)).length := lt_of_lt_of_le hv hlen
  unfold muU at h
  rw [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hv', List.getD_eq_getElem _ _ hx',
    List.getD_eq_getElem _ _ hv'] at h
  have := toPart_injOn _ (List.getElem_mem hx') (List.getElem_mem hv') h
  exact ((partsL_nodup _).getElem_inj_iff).1 this

private theorem PcUParts_len_sum (N : ℕ) (g : ℕ → List (ℕ × List ℕ)) :
    ((List.range N).flatMap g).length = ∑ i ∈ Finset.range N, (g i).length := by
  rw [List.length_flatMap, Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range,
    Multiset.map_coe, Multiset.sum_coe]

/-- **PU01.** The row index list has the size of Part A's `RowIdx`. -/
theorem length_rowL (h : ℕ) (s : ℤ) : (rowL h s).length = Fintype.card (RowIdx h s) := by
  rw [card_RowIdx, rowL, PcUParts_len_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pc
  split <;> simp [length_partsL]

/-- **PU01.** The column index list has the size of Part A's `ColIdx`. -/
theorem length_colL (h : ℕ) (s : ℤ) : (colL h s).length = Fintype.card (ColIdx h s) := by
  rw [card_ColIdx, colL, PcUParts_len_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pc
  split <;> simp [length_partsL]

/-- **PU01.** Membership in `rowL`. -/
theorem mem_rowL (h : ℕ) (s : ℤ) (p : ℕ × List ℕ) :
    p ∈ rowL h s ↔ p.1 < 2 * h + 1 ∧ 0 ≤ s + (p.1 : ℤ) ∧ p.2 ∈ partsL (s + (p.1 : ℤ)).toNat := by
  obtain ⟨a, σ⟩ := p
  simp only [rowL, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hm⟩
    split at hm
    · simp only [List.mem_map, Prod.mk.injEq] at hm
      obtain ⟨σ', hσ', rfl, rfl⟩ := hm
      exact ⟨hi, by assumption, hσ'⟩
    · simp at hm
  · rintro ⟨h1, h2, h3⟩
    refine ⟨a, h1, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
    exact List.mem_map.2 ⟨σ, h3, rfl⟩

/-- **PU01.** Membership in `colL`. -/
theorem mem_colL (h : ℕ) (s : ℤ) (p : ℕ × List ℕ) :
    p ∈ colL h s ↔ p.1 < 2 * h + 1 ∧ 0 ≤ 2 * (h : ℤ) - s - (p.1 : ℤ) ∧
      p.2 ∈ partsL (2 * (h : ℤ) - s - (p.1 : ℤ)).toNat := by
  obtain ⟨a, σ⟩ := p
  simp only [colL, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hm⟩
    split at hm
    · simp only [List.mem_map, Prod.mk.injEq] at hm
      obtain ⟨σ', hσ', rfl, rfl⟩ := hm
      exact ⟨hi, by assumption, hσ'⟩
    · simp at hm
  · rintro ⟨h1, h2, h3⟩
    refine ⟨a, h1, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
    exact List.mem_map.2 ⟨σ, h3, rfl⟩

private theorem PcUParts_flat_nodup (N : ℕ) (c : ℕ → Prop) [DecidablePred c] (m : ℕ → ℕ) :
    ((List.range N).flatMap fun i : ℕ =>
      if c i then (partsL (m i)).map fun σ => (i, σ) else []).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · split
    · exact (partsL_nodup _).map (fun a b h => by simpa using h)
    · simp
  refine (List.nodup_range).pairwise_of_forall_ne ?_
  intro a _ b _ hab
  simp only [Function.onFun]
  rw [List.disjoint_left]
  intro p h1 h2
  split at h1
  · split at h2
    · simp only [List.mem_map] at h1 h2
      obtain ⟨_, -, rfl⟩ := h1
      obtain ⟨_, -, h⟩ := h2
      simp only [Prod.mk.injEq] at h
      exact hab h.1.symm
    · simp at h2
  · simp at h1

/-- **PU01.** No repetitions in `rowL`. -/
theorem rowL_nodup (h : ℕ) (s : ℤ) : (rowL h s).Nodup :=
  PcUParts_flat_nodup _ (fun i : ℕ => 0 ≤ s + (i : ℤ)) _

/-- **PU01.** No repetitions in `colL`. -/
theorem colL_nodup (h : ℕ) (s : ℤ) : (colL h s).Nodup :=
  PcUParts_flat_nodup _ (fun i : ℕ => 0 ≤ 2 * (h : ℤ) - s - (i : ℤ)) _

end RingCSP.Unif
