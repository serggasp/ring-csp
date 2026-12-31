module

public import RingCSP.SpaceLogW.SCWCnt
public import RingCSP.WFree.Prime

@[expose] public section

namespace RingCSP.SpaceLogW

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.SC RingCSP.ContSp RingCSP.WFree RingCSP.Unif

open Finset

private theorem SCWMem_wtOf_le {I : SCInst} (hwf : I.WellFormed) (i : ℕ) : I.wtOf i ≤ I.W := by
  unfold SCInst.wtOf
  rw [List.getD_eq_getElem?_getD]
  cases h : I.wt[i]? with
  | none => simp
  | some v => exact hwf.2.2 v (List.mem_of_getElem? h)

private theorem SCWMem_setWt_le {I : SCInst} (hwf : I.WellFormed) {S : Finset ℕ} (hS : S ⊆ range I.m) :
    setWt I.wtOf S ≤ I.m * I.W := by
  unfold setWt
  calc ∑ i ∈ S, I.wtOf i ≤ ∑ _i ∈ S, I.W := sum_le_sum fun i _ => SCWMem_wtOf_le hwf i
    _ = S.card * I.W := by rw [sum_const, smul_eq_mul]
    _ ≤ I.m * I.W := Nat.mul_le_mul_right _ (by simpa using card_le_card hS)

private theorem SCWMem_foldl_max_ge (f : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    a ≤ l.foldl (fun acc i => max acc (f i)) a ∧ ∀ x ∈ l, f x ≤ l.foldl (fun acc i => max acc (f i)) a := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    have := ih (max a (f y))
    refine ⟨(le_max_left _ _).trans this.1, (le_max_right _ _).trans this.1, this.2⟩

private theorem SCWMem_card_setOf_le_scK (I : SCInst) {i : ℕ} (hi : i < I.m) : (I.setOf i).card ≤ scK I := by
  unfold scK
  exact ((SCWMem_foldl_max_ge (fun i => (I.setOf i).card) (List.range I.m) 0).2 i
    (List.mem_range.2 hi)).trans (le_max_right _ _)

private theorem SCWMem_card_X_le (t : SCT) (q : List ℕ) (hq : ∀ i ∈ q, i < (toSC t).m) :
    (unionOf (toSC t) q.toFinset).card ≤ scK (toSC t) * q.length := by
  rw [unionOf]
  calc _ ≤ ∑ i ∈ q.toFinset, ((toSC t).setOf i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ q.toFinset, scK (toSC t) :=
        sum_le_sum fun i hi => SCWMem_card_setOf_le_scK _ (hq i (List.mem_toFinset.1 hi))
    _ = q.toFinset.card * scK (toSC t) := by rw [sum_const, smul_eq_mul]
    _ ≤ q.length * scK (toSC t) := Nat.mul_le_mul_right _ (List.toFinset_card_le q)
    _ = _ := Nat.mul_comm _ _

/-! ### Sizes -/

private theorem SCWMem_size_mem {α : Type} [HasSize α] {l : List α} {x : α} (h : x ∈ l) :
    size x ≤ size l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [size_list, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

private theorem SCWMem_len_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  rw [size_list]
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem SCWMem_size_list_le {α : Type} [HasSize α] {l : List α} {k s : ℕ} (hl : l.length ≤ k)
    (h : ∀ x ∈ l, size x ≤ s) : size l ≤ k * (s + 1) + 1 := by
  rw [size_list]
  have : (l.map fun x => size x + 1).sum ≤ l.length * (s + 1) := by
    have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (s + 1) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact Nat.add_le_add_right (h x hx) 1)
    simpa using this
  have := Nat.mul_le_mul_right (s + 1) hl
  omega

private theorem SCWMem_flatten_len (L : List (List ℕ)) : L.flatten.length ≤ size L := by
  induction L with
  | nil => simp
  | cons l L ih =>
    have := SCWMem_len_le_size l
    simp only [List.flatten_cons, List.length_append, size_list, List.map_cons, List.sum_cons] at ih this ⊢
    omega

private theorem SCWMem_mem_union {t : SCT} {S : Finset ℕ} {y : ℕ} (hy : y ∈ unionOf (toSC t) S) :
    y ∈ t.2.2.1.flatten := by
  rw [unionOf, Finset.mem_biUnion] at hy
  obtain ⟨i, -, hi⟩ := hy
  rw [SCInst.setOf, List.mem_toFinset] at hi
  change y ∈ t.2.2.1.getD i [] at hi
  rw [List.mem_flatten]
  by_cases h : i < t.2.2.1.length
  · exact ⟨_, List.getElem_mem h, by rwa [List.getD_eq_getElem _ _ h] at hi⟩
  · rw [List.getD_eq_default _ _ (by omega)] at hi; simp at hi

private theorem SCWMem_size_t (t : SCT) : size t = size t.1 + size t.2.1 + size t.2.2.1 + size t.2.2.2 := by
  simp only [size_prod]; ring

private theorem SCWMem_card_union_le (t : SCT) (S : Finset ℕ) :
    (unionOf (toSC t) S).card ≤ size t := by
  have h1 : unionOf (toSC t) S ⊆ t.2.2.1.flatten.toFinset := fun y hy =>
    List.mem_toFinset.2 (SCWMem_mem_union hy)
  have := (card_le_card h1).trans (List.toFinset_card_le _)
  have := SCWMem_flatten_len t.2.2.1
  have := SCWMem_size_t t
  omega

private theorem SCWMem_size_union_elem (t : SCT) {S : Finset ℕ} {y : ℕ} (hy : y ∈ unionOf (toSC t) S) :
    size y ≤ size t := by
  obtain ⟨l, hl, hyl⟩ := List.mem_flatten.1 (SCWMem_mem_union hy)
  have := SCWMem_size_mem hyl
  have := SCWMem_size_mem hl
  have := SCWMem_size_t t
  omega

/-! ### The queries -/

private theorem SCWMem_memQ_a (x : SCC × List ℕ) (p i : ℕ)
    (h : i < (memData x).w * ((memData x).I.m + 1)) :
    memQ ((x, p), i) = (x.1.1, sortL (memData x).J, (memData x).X, i % ((memData x).I.m + 1),
      i / ((memData x).I.m + 1), p) := by
  unfold memQ
  dsimp only
  rw [ite_eq_left h]

private theorem SCWMem_memQ_b (x : SCC × List ℕ) (p i : ℕ)
    (h1 : (memData x).w * ((memData x).I.m + 1) ≤ i)
    (h2 : i < (memData x).w * ((memData x).I.m + 1) + (memData x).S.card) :
    memQ ((x, p), i) = (x.1.1, sortL (memData x).J, (memData x).X,
      i - (memData x).w * ((memData x).I.m + 1), (memData x).w, p) := by
  unfold memQ
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left h2]

private theorem SCWMem_memQ_c (x : SCC × List ℕ) (p i : ℕ)
    (h1 : (memData x).w * ((memData x).I.m + 1) + (memData x).S.card ≤ i)
    (h2 : i - (memData x).w * ((memData x).I.m + 1) - (memData x).S.card < (memData x).cs.length) :
    memQ ((x, p), i) =
      let c := (memData x).cs[i - (memData x).w * ((memData x).I.m + 1) - (memData x).S.card]
      (x.1.1, sortL c.2.1, sortL c.2.2.1, c.2.2.2.1, c.2.2.2.2, p) := by
  unfold memQ
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), List.getD_eq_getElem _ _ h2]

/-- The value of the count number `i`. -/
private def SCWMem_cv (d : MemWD) (i : ℕ) : ℕ :=
  (ieCountZ (toSC (memQ (d, i)).t) (memQ (d, i)).J.toFinset (memQ (d, i)).Y.toFinset
    (memQ (d, i)).r (memQ (d, i)).a).toNat

private theorem SCWMem_cs_form (x : SCC × List ℕ) {c : ℕ × Finset ℕ × Finset ℕ × ℕ × ℕ}
    (hc : c ∈ (memData x).cs) : ∃ i ∈ (memData x).J, i ∉ (memData x).S ∧
        ((memData x).S.filter (· < i)).card + 1 ≤ (memData x).S.card ∧
        setWt (memData x).I.wtOf ((memData x).S.filter (· < i)) + (memData x).I.wtOf i ≤ (memData x).w ∧
        c = (i, (memData x).J.filter (i < ·),
          unionOf (memData x).I (memData x).S \ unionOf (memData x).I (insert i ((memData x).S.filter (· < i))),
          (memData x).S.card - ((memData x).S.filter (· < i)).card - 1,
          (memData x).w - setWt (memData x).I.wtOf ((memData x).S.filter (· < i)) - (memData x).I.wtOf i) := by
  simp only [memData, List.mem_map, List.mem_filter, sortL, mem_sort, decide_eq_true_eq] at hc
  obtain ⟨i, ⟨hiJ, hi1, hi2, hi3⟩, rfl⟩ := hc
  exact ⟨i, hiJ, hi1, hi2, hi3, rfl⟩

private theorem SCWMem_cs_mem (x : SCC × List ℕ) {i : ℕ} (hiJ : i ∈ (memData x).J) (hi1 : i ∉ (memData x).S)
    (hi2 : ((memData x).S.filter (· < i)).card + 1 ≤ (memData x).S.card)
    (hi3 : setWt (memData x).I.wtOf ((memData x).S.filter (· < i)) + (memData x).I.wtOf i ≤ (memData x).w) :
    (i, (memData x).J.filter (i < ·),
          unionOf (memData x).I (memData x).S \ unionOf (memData x).I (insert i ((memData x).S.filter (· < i))),
          (memData x).S.card - ((memData x).S.filter (· < i)).card - 1,
          (memData x).w - setWt (memData x).I.wtOf ((memData x).S.filter (· < i)) - (memData x).I.wtOf i)
          ∈ (memData x).cs := by
  simp only [memData, List.mem_map, List.mem_filter, sortL, mem_sort, decide_eq_true_eq]
  exact ⟨i, ⟨hiJ, hi1, hi2, hi3⟩, rfl⟩

private theorem SCWMem_cs_length (x : SCC × List ℕ) : (memData x).cs.length ≤ (memData x).I.m := by
  show (List.map _ (List.filter _ (sortL (memData x).J))).length ≤ _
  rw [List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  rw [sortL, length_sort]
  exact (card_le_card (filter_subset _ _)).trans (card_range _).le

private theorem SCWMem_value (t : SCT) (pad : List Unit) (q : List ℕ) (p : ℕ) :
    memFinW ((((t, pad), q), p), decide (∃ i < memNQ (((t, pad), q), p), 0 < SCWMem_cv (((t, pad), q), p) i))
      = memOracle (toSC t) q.toFinset := by
  set x : SCC × List ℕ := ((t, pad), q) with hx
  unfold memFinW memOracle
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  refine and_congr Iff.rfl ?_
  rw [← not_or, ← not_or]
  refine not_congr ?_
  have hpos : ∀ i, 0 < SCWMem_cv (x, p) i ↔ 0 < ieCountZ (toSC (memQ ((x, p), i)).t)
      (memQ ((x, p), i)).J.toFinset (memQ ((x, p), i)).Y.toFinset (memQ ((x, p), i)).r
      (memQ ((x, p), i)).a := fun i => by
    unfold SCWMem_cv; exact Int.lt_toNat
  have hN : memNQ (x, p) = (memData x).w * ((memData x).I.m + 1) + (memData x).S.card +
      (memData x).cs.length := rfl
  have hXd : (memData x).X = sortL (unionOf (toSC t) q.toFinset) := rfl
  have hst : ∀ T : Finset ℕ, (sortL T).toFinset = T := fun T => by rw [sortL, sort_toFinset]
  have hm0 : 0 < (memData x).I.m + 1 := by omega
  constructor
  · rintro ⟨i, hi, hv⟩
    rw [hpos] at hv
    rw [hN] at hi
    by_cases h1 : i < (memData x).w * ((memData x).I.m + 1)
    · rw [SCWMem_memQ_a x p i h1] at hv
      simp only [CntQ.t, CntQ.J, CntQ.Y, CntQ.r, CntQ.a, hXd, hst] at hv
      left
      refine ⟨i / ((memData x).I.m + 1), ?_, i % ((memData x).I.m + 1),
        Nat.lt_succ_iff.1 (Nat.mod_lt _ hm0), hv⟩
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
    · by_cases h2 : i < (memData x).w * ((memData x).I.m + 1) + (memData x).S.card
      · rw [SCWMem_memQ_b x p i (by omega) h2] at hv
        simp only [CntQ.t, CntQ.J, CntQ.Y, CntQ.r, CntQ.a, hXd, hst] at hv
        right; left
        exact ⟨_, show _ < (memData x).S.card by omega, hv⟩
      · have h3 : i - (memData x).w * ((memData x).I.m + 1) - (memData x).S.card <
            (memData x).cs.length := by omega
        rw [SCWMem_memQ_c x p i (by omega) h3] at hv
        obtain ⟨j, hjJ, hj1, hj2, hj3, hc⟩ := SCWMem_cs_form x (List.getElem_mem h3)
        dsimp only at hv
        rw [hc] at hv
        simp only [CntQ.t, CntQ.J, CntQ.Y, CntQ.r, CntQ.a, hst] at hv
        right; right
        exact ⟨j, hjJ, hj1, hj2, hj3, hv⟩
  · rintro (⟨a, ha, r, hr, h⟩ | ⟨r, hr, h⟩ | ⟨j, hjJ, hj1, hj2, hj3, h⟩)
    · have ha' : a < (memData x).w := ha
      have hr' : r ≤ (memData x).I.m := hr
      have hlt : r + a * ((memData x).I.m + 1) < (memData x).w * ((memData x).I.m + 1) := by
        have : (a + 1) * ((memData x).I.m + 1) ≤ (memData x).w * ((memData x).I.m + 1) :=
          Nat.mul_le_mul_right _ ha'
        rw [Nat.add_mul] at this
        omega
      refine ⟨r + a * ((memData x).I.m + 1), by rw [hN]; omega, ?_⟩
      rw [hpos, SCWMem_memQ_a x p _ hlt]
      simp only [CntQ.t, CntQ.J, CntQ.Y, CntQ.r, CntQ.a, hXd, hst]
      rw [Nat.add_mul_div_right _ _ hm0, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.zero_add]
      exact h
    · have hr' : r < (memData x).S.card := hr
      refine ⟨(memData x).w * ((memData x).I.m + 1) + r, by rw [hN]; omega, ?_⟩
      rw [hpos, SCWMem_memQ_b x p _ (by omega) (by omega)]
      simp only [CntQ.t, CntQ.J, CntQ.Y, CntQ.r, CntQ.a, hXd, hst, Nat.add_sub_cancel_left]
      exact h
    · obtain ⟨k, hk, hck⟩ := List.mem_iff_getElem.1 (SCWMem_cs_mem x hjJ hj1 hj2 hj3)
      refine ⟨(memData x).w * ((memData x).I.m + 1) + (memData x).S.card + k, by rw [hN]; omega, ?_⟩
      have e : (memData x).w * ((memData x).I.m + 1) + (memData x).S.card + k -
          (memData x).w * ((memData x).I.m + 1) - (memData x).S.card = k := by omega
      rw [hpos, SCWMem_memQ_c x p _ (by omega) (by rw [e]; exact hk)]
      dsimp only
      simp only [e, hck]
      simp only [CntQ.t, CntQ.J, CntQ.Y, CntQ.r, CntQ.a, hst]
      exact h

private theorem SCWMem_memQ_form (x : SCC × List ℕ) (p i : ℕ)
    (hS : (memData x).S ⊆ range (memData x).I.m) (hi : i < memNQ (x, p)) :
    ∃ J' Y' : Finset ℕ, ∃ r a : ℕ, memQ ((x, p), i) = (x.1.1, sortL J', sortL Y', r, a, p) ∧
      J' ⊆ (memData x).J ∧ Y' ⊆ unionOf (memData x).I (memData x).S ∧ r ≤ (memData x).I.m ∧
      a ≤ (memData x).w := by
  have hN : memNQ (x, p) = (memData x).w * ((memData x).I.m + 1) + (memData x).S.card +
      (memData x).cs.length := rfl
  have hXd : (memData x).X = sortL (unionOf (memData x).I (memData x).S) := rfl
  have hSc : (memData x).S.card ≤ (memData x).I.m := by simpa using card_le_card hS
  have hm0 : 0 < (memData x).I.m + 1 := by omega
  rw [hN] at hi
  by_cases h1 : i < (memData x).w * ((memData x).I.m + 1)
  · refine ⟨_, _, _, _, (SCWMem_memQ_a x p i h1).trans (by rw [hXd]), le_rfl, le_rfl,
      Nat.lt_succ_iff.1 (Nat.mod_lt _ hm0), ?_⟩
    exact (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)).le
  · by_cases h2 : i < (memData x).w * ((memData x).I.m + 1) + (memData x).S.card
    · refine ⟨_, _, _, _, (SCWMem_memQ_b x p i (by omega) h2).trans (by rw [hXd]), le_rfl, le_rfl,
        by omega, le_rfl⟩
    · have h3 : i - (memData x).w * ((memData x).I.m + 1) - (memData x).S.card <
          (memData x).cs.length := by omega
      obtain ⟨j, -, -, -, -, hc⟩ := SCWMem_cs_form x (List.getElem_mem h3)
      rw [SCWMem_memQ_c x p i (by omega) h3]
      dsimp only
      rw [hc]
      exact ⟨_, _, _, _, rfl, filter_subset _ _, sdiff_subset, by dsimp only; omega,
        by dsimp only; omega⟩

private theorem SCWMem_fold (v : ℕ → ℕ) (N : ℕ) :
    (List.range N).foldl (fun c y => c || decide (0 < v y)) false = decide (∃ i < N, 0 < v i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Stepped.foldl_range_succ, ih]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨N, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact Or.inl ⟨i, hi, h⟩
      · exact Or.inr h

private theorem SCWMem_size_units (l : List Unit) : size l = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [size_list, List.map_cons, List.sum_cons, size_unit, List.length_cons] at ih ⊢; omega

private theorem SCWMem_size_lt {y k : ℕ} (h : y < 2 ^ k) : size y ≤ k + 1 := by
  rw [size_nat]; have := Nat.size_le.2 h; omega

private theorem SCWMem_arith (m W : ℕ) :
    m * W * (m + 1) + 2 * m ≤ (m + 2) ^ 2 * (W + 2) ∧ 2 * (m * W) + 7 ≤ 2 * ((m + 2) * (W + 2)) ∧
      m * W + 2 + 2 ≤ (m + 2) * (W + 2) := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **C3.** The W-free oracle: `memOracle`, in time polynomial in `m` and `W` (times `2^{K|q|}`)
and space polynomial in the sizes (binary numbers). -/
theorem memWM_runs : ∃ c : ℕ, ∀ (t : SCT) (pad : List Unit) (q : List ℕ), (toSC t).WellFormed →
    (∀ i ∈ q, i < (toSC t).m) →
    ∃ T S : ℕ, memWM.Runs ((t, pad), q) T S (memOracle (toSC t) q.toFinset) ∧
      T ≤ c * ((toSC t).m + 2) ^ 4 * ((toSC t).W + 2) ^ 4 * 2 ^ (scK (toSC t) * q.length) + c ∧
      S ≤ c * (size t + pad.length + size q + 2) ^ c := by
  obtain ⟨c0, hc0⟩ := cntM_runs
  refine ⟨4 * c0 + 300, ?_⟩
  intro t pad q hwf hq
  set x : SCC × List ℕ := ((t, pad), q) with hx
  obtain ⟨m, hm⟩ : ∃ m, m = (toSC t).m := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = (toSC t).W := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = size t := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = size t + pad.length + size q + 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 2 ^ (scK (toSC t) * q.length) := ⟨_, rfl⟩
  rw [← hP, ← hm, ← hW, ← hE]
  have hE1 : 1 ≤ E := by rw [hE]; exact Nat.one_le_two_pow
  have hmD : (memData x).I.m = m := by rw [hm]; rfl
  have hSq : (memData x).S = q.toFinset := rfl
  have hS : (memData x).S ⊆ range (memData x).I.m := fun i hi =>
    mem_range.2 (hq i (List.mem_toFinset.1 hi))
  have hScard : (memData x).S.card ≤ m := by rw [← hmD]; simpa using card_le_card hS
  have hw : (memData x).w ≤ m * W := by rw [hm, hW]; exact SCWMem_setWt_le (S := q.toFinset) hwf hS
  have hcsl : (memData x).cs.length ≤ m := by rw [← hmD]; exact SCWMem_cs_length x
  have hst := SCWMem_size_t t
  have hms : m ≤ s := by
    rw [hm, hs]; exact (SCWMem_len_le_size t.2.2.1).trans (by omega)
  have hWs : W < 2 ^ s := by
    have h1 : size t.2.1 ≤ s := by omega
    rw [size_nat] at h1
    rw [hW]
    change t.2.1 < 2 ^ s
    exact Nat.lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hms' : m < 2 ^ s := lt_of_le_of_lt hms Nat.lt_two_pow_self
  have hq1 : 1 ≤ size q := by rw [size_list]; omega
  have hs4 : 4 ≤ s := by
    have : 1 ≤ size t.2.2.1 := by rw [size_list]; omega
    have : 1 ≤ size t.2.2.2 := by rw [size_list]; omega
    have : 1 ≤ size t.1 := by rw [size_nat]; omega
    have : 1 ≤ size t.2.1 := by rw [size_nat]; omega
    omega
  have hPs : s + 3 ≤ P := by omega
  have h2s : 2 ^ s * 2 ^ s = 2 ^ (2 * s) := by rw [← pow_add]; ring_nf
  have hmW : m * W < 2 ^ (2 * s) := by
    rw [← h2s]; exact Nat.mul_lt_mul'' hms' hWs
  have hnum : ∀ y, y ≤ 2 * (m * W) + 6 → size y ≤ 2 * s + 4 := by
    intro y hy
    apply SCWMem_size_lt
    rw [show 2 * s + 3 = 2 * s + 3 from rfl, pow_add]
    have : 1 ≤ 2 ^ (2 * s) := Nat.one_le_two_pow
    norm_num
    omega
  -- the prime
  obtain ⟨T1, S1, hR1, hT1, hS1⟩ := primeFromM_runs (memLow x)
  have hlow : memLow x = m * W + 2 := by rw [hm, hW]; rfl
  obtain ⟨hpp, hp1, hp2, -⟩ := primeFrom_spec (memLow x)
  obtain ⟨p, hpd⟩ : ∃ p, p = primeFrom (memLow x) := ⟨_, rfl⟩
  rw [← hpd] at hR1 hpp hp1 hp2
  rw [hlow] at hp1 hp2 hT1 hS1
  have hsp : size p ≤ 2 * s + 4 := hnum p (by omega)
  have hslow : size (m * W + 2) ≤ 2 * s + 4 := hnum _ (by omega)
  -- the counts
  have hstT : ∀ T : Finset ℕ, (sortL T).toFinset = T := fun T => by rw [sortL, sort_toFinset]
  have hQs : ∀ i, i < memNQ (x, p) → size (memQ ((x, p), i)) + 2 ≤ P ^ 4 ∧
      (memQ ((x, p), i)).Y.length ≤ scK (toSC t) * q.length := by
    intro i hi
    obtain ⟨J', Y', r, a, he, hJ', hY', hr, ha⟩ := SCWMem_memQ_form x p i hS hi
    rw [he]
    have hJm : J' ⊆ range m := by rw [← hmD]; exact hJ'.trans (filter_subset _ _)
    have hYc : Y'.card ≤ (unionOf (toSC t) q.toFinset).card := card_le_card hY'
    refine ⟨?_, ?_⟩
    · show size t + (size (sortL J') + (size (sortL Y') + (size r + (size a + size p)))) + 2 ≤ P ^ 4
      have h1 : size (sortL J') ≤ s * (s + 1) + 1 := by
        refine SCWMem_size_list_le ?_ ?_
        · rw [sortL, length_sort]; exact (card_le_card hJm).trans (by simp; omega)
        · intro j hj
          rw [sortL, mem_sort] at hj
          have := mem_range.1 (hJm hj)
          have := SCWMem_size_lt (y := j) (k := j) Nat.lt_two_pow_self
          omega
      have h2 : size (sortL Y') ≤ s * (s + 1) + 1 := by
        refine SCWMem_size_list_le ?_ ?_
        · rw [sortL, length_sort]; exact hYc.trans (by rw [hs]; exact SCWMem_card_union_le t _)
        · intro y hy
          rw [sortL, mem_sort] at hy
          rw [hs]; exact SCWMem_size_union_elem t (hY' hy)
      have h3 : size r ≤ 2 * s + 4 := by
        have := SCWMem_size_lt (y := r) (k := r) Nat.lt_two_pow_self
        rw [hmD] at hr; omega
      have h4 : size a ≤ 2 * s + 4 := hnum a (by omega)
      have h5 : s * (s + 1) ≤ P * P := Nat.mul_le_mul (by omega) (by omega)
      have h6a : 4 ≤ P * P := le_trans (show 4 ≤ P by omega) (Nat.le_mul_of_pos_right P (by omega))
      have h6 : 4 * (P * P) ≤ P * P * (P * P) := Nat.mul_le_mul_right _ h6a
      have h8 : 7 * P ≤ P * P := Nat.mul_le_mul_right _ (by omega)
      have h7 : P ^ 4 = P * P * (P * P) := by ring
      rw [h7, ← hs]
      linarith
    · show (sortL Y').length ≤ _
      rw [sortL, length_sort]
      exact hYc.trans (SCWMem_card_X_le t q hq)
  have hQ : ∀ i, i < memNQ (x, p) → ∃ T S, cntM.Runs (memQ ((x, p), i)) T S (SCWMem_cv (x, p) i) ∧
      T ≤ c0 * (p + 1) * (E + E) ∧ S ≤ c0 * (P ^ 4) ^ c0 := by
    intro i hi
    obtain ⟨J', Y', r, a, he, hJ', hY', hr, ha⟩ := SCWMem_memQ_form x p i hS hi
    have hJm : J' ⊆ range (toSC t).m := hJ'.trans (filter_subset _ _)
    obtain ⟨T, S, hR, hT, hSz⟩ := hc0 (memQ ((x, p), i)) (by rw [he]; exact hpp)
      (by rw [he]; exact sort_nodup _ _) (by rw [he]; exact sort_nodup _ _)
      (by
        rw [he]
        show setWt (toSC t).wtOf (sortL J').toFinset + 2 ≤ p
        rw [hstT]
        have := SCWMem_setWt_le hwf hJm
        rw [← hm, ← hW] at this
        omega)
      (by rw [he]; show a + 2 ≤ p; omega)
    obtain ⟨hQ1, hQ2⟩ := hQs i hi
    refine ⟨T, S, hR, ?_, ?_⟩
    · refine hT.trans ?_
      have hq' : (memQ ((x, p), i)).q = p := by rw [he]; rfl
      rw [hq']
      have : 2 ^ (memQ ((x, p), i)).Y.length + 1 ≤ E + E := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hQ2
        rw [← hE] at this; omega
      exact Nat.mul_le_mul_left _ this
    · refine hSz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ1 _))
  choose! Tf Sf hTS using hQ
  have hM : ∀ y < memNQ (x, p), (Stepped.mapIn memQ cntM).Runs ((x, p), y) (Tf y)
      (c0 * (P ^ 4) ^ c0) (SCWMem_cv (x, p) y) := fun y hy =>
    Stepped.mapIn_runs ((hTS y hy).1.mono le_rfl (hTS y hy).2.2)
  have hF := Stepped.foldRange_runs (N := memNQ) (M := Stepped.mapIn memQ cntM)
    (g := fun (acc : Bool) (_ : ℕ) (v : ℕ) => acc || decide (0 < v))
    (c₀ := fun _ : MemWD => false) (a := (x, p)) Tf (SCWMem_cv (x, p)) 1 (c0 * (P ^ 4) ^ c0) hM
    (fun k _ => by simp)
  have hB := Stepped.bind_runs hF (Stepped.ofFun_runs memFinW _)
  rw [SCWMem_fold] at hB
  have hC : memCore.Runs (x, p) _ _ (memFinW ((x, p), decide (∃ i < memNQ (x, p), 0 < SCWMem_cv (x, p) i))) := hB
  rw [hx, SCWMem_value] at hC
  rw [← hx] at hC
  have hP1 := Stepped.mapIn_runs (f := memLow) (M := primeFromM) (a := x) hR1
  have hAll := Stepped.bind_runs hP1 hC
  refine ⟨_, _, hAll, ?_, ?_⟩
  · have hNle : memNQ (x, p) ≤ m * W * (m + 1) + 2 * m := by
      show (memData x).w * ((memData x).I.m + 1) + (memData x).S.card + (memData x).cs.length ≤ _
      rw [hmD]
      have := Nat.mul_le_mul_right (m + 1) hw
      omega
    have hsum : ∑ y ∈ range (memNQ (x, p)), (Tf y + 1) ≤
        memNQ (x, p) * (c0 * (2 * (m * W) + 7) * (E + E) + 1) := by
      calc ∑ y ∈ range (memNQ (x, p)), (Tf y + 1)
          ≤ ∑ _y ∈ range (memNQ (x, p)), (c0 * (2 * (m * W) + 7) * (E + E) + 1) := by
            refine sum_le_sum fun y hy => ?_
            have h1 := (hTS y (mem_range.1 hy)).2.1
            have h2 : c0 * (p + 1) * (E + E) ≤ c0 * (2 * (m * W) + 7) * (E + E) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
            omega
        _ = _ := by rw [sum_const, card_range, smul_eq_mul]
    obtain ⟨A, hA⟩ : ∃ A, A = m + 2 := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = W + 2 := ⟨_, rfl⟩
    have hA1 : 1 ≤ A := by omega
    have hB1 : 1 ≤ B := by omega
    have hi : m * W * (m + 1) + 2 * m ≤ A ^ 2 * B := by rw [hA, hB]; exact (SCWMem_arith m W).1
    have hii : 2 * (m * W) + 7 ≤ 2 * (A * B) := by rw [hA, hB]; exact (SCWMem_arith m W).2.1
    have hiii : m * W + 2 + 2 ≤ A * B := by rw [hA, hB]; exact (SCWMem_arith m W).2.2
    obtain ⟨X, hX⟩ : ∃ X, X = A ^ 4 * B ^ 4 * E := ⟨_, rfl⟩
    have hA34 : A ^ 3 ≤ A ^ 4 := Nat.pow_le_pow_right hA1 (by norm_num)
    have hA24 : A ^ 2 ≤ A ^ 4 := Nat.pow_le_pow_right hA1 (by norm_num)
    have hB24 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right hB1 (by norm_num)
    have hB14 : B ≤ B ^ 4 := Nat.le_self_pow (by norm_num) B
    have hX1 : A ^ 3 * B ^ 2 * E ≤ X := by
      rw [hX]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hA34 hB24)
    have hX2 : A ^ 2 * B ≤ X := by
      rw [hX]
      calc A ^ 2 * B ≤ A ^ 4 * B ^ 4 := Nat.mul_le_mul hA24 hB14
        _ ≤ A ^ 4 * B ^ 4 * E := Nat.le_mul_of_pos_right _ (by omega)
    have hX3 : A ^ 2 * B ^ 2 ≤ X := by
      rw [hX]
      calc A ^ 2 * B ^ 2 ≤ A ^ 4 * B ^ 4 := Nat.mul_le_mul hA24 hB24
        _ ≤ A ^ 4 * B ^ 4 * E := Nat.le_mul_of_pos_right _ (by omega)
    have hs1 : ∑ y ∈ range (memNQ (x, p)), (Tf y + 1) ≤ 4 * (c0 * (A ^ 3 * B ^ 2 * E)) + A ^ 2 * B := by
      refine hsum.trans ((Nat.mul_le_mul (hNle.trans hi) (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hii)) 1)).trans (le_of_eq (by ring)))
    have hs2 : 4 * (c0 * (A ^ 3 * B ^ 2 * E)) ≤ 4 * (c0 * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX1)
    have hT1' : T1 ≤ 8 * (A ^ 2 * B ^ 2) := by
      refine hT1.trans ?_
      have := Nat.mul_le_mul hiii hiii
      have e : A ^ 2 * B ^ 2 = A * B * (A * B) := by ring
      rw [e, sq]; omega
    have hgoal : (4 * c0 + 300) * (m + 2) ^ 4 * (W + 2) ^ 4 * E = 4 * (c0 * X) + 300 * X := by
      rw [hX, ← hA, ← hB]; ring
    rw [hgoal]
    omega
  · have hNle : memNQ (x, p) ≤ m * W * (m + 1) + 2 * m := by
      show (memData x).w * ((memData x).I.m + 1) + (memData x).S.card + (memData x).cs.length ≤ _
      rw [hmD]
      have := Nat.mul_le_mul_right (m + 1) hw
      omega
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 ^ s := ⟨_, rfl⟩
    have hZ1 : 1 ≤ Z := by rw [hZ]; exact Nat.one_le_two_pow
    have hN3 : memNQ (x, p) < 2 ^ (3 * s + 2) := by
      have e : 2 ^ (3 * s + 2) = 4 * (Z * Z * Z) := by rw [hZ, ← pow_add, ← pow_add]; ring_nf
      rw [e]
      have h1 : m * W ≤ Z * Z := by rw [hZ, h2s]; omega
      have h2 : m + 1 ≤ Z := by rw [hZ]; omega
      have h3 : m * W * (m + 1) ≤ Z * Z * Z := Nat.mul_le_mul h1 h2
      have h4 : Z ≤ Z * Z * Z := by
        calc Z = 1 * 1 * Z := by ring
          _ ≤ Z * Z * Z := Nat.mul_le_mul_right _ (Nat.mul_le_mul hZ1 hZ1)
      omega
    have hsN := SCWMem_size_lt hN3
    have hsx : size x = s + (2 * pad.length + 1) + size q := by
      rw [hx, hs]; show size t + size pad + size q = _; rw [SCWMem_size_units]
    have hsxp : size (x, p) = size x + size p := rfl
    have hsxb : ∀ b : Bool, size ((x, p), b) = size x + size p + 1 := fun b => rfl
    have hsb : ∀ b : Bool, size b = 1 := fun b => rfl
    rw [hsxp, hsxb, hsb]
    obtain ⟨Pc, hPc⟩ : ∃ Pc, Pc = P ^ (4 * c0 + 300) := ⟨_, rfl⟩
    have hPP : P ≤ Pc := by rw [hPc]; exact Nat.le_self_pow (by omega) P
    have hV : c0 * (P ^ 4) ^ c0 ≤ c0 * Pc := by
      rw [hPc, ← pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have hgoal : (4 * c0 + 300) * P ^ (4 * c0 + 300) = 4 * (c0 * Pc) + 300 * Pc := by
      rw [hPc]; ring
    rw [hgoal]
    omega

end RingCSP.SpaceLogW
