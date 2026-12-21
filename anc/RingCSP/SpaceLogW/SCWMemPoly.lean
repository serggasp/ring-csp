module

public import RingCSP.SpaceLogW.SCWDefs
public import RingCSP.WFree.PtPolyT
public import RingCSP.Cont.SCStepPolyT

@[expose] public section

namespace RingCSP.SpaceLogW

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.SC RingCSP.ContSp RingCSP.WFree RingCSP.Unif

section SCWMemPolyPriv

open Finset Groundwork.PolyT

/-! ## Generic helpers -/

private theorem SCWMemPoly_oi_polyT :
    PolyT fun p : List ℕ × ℕ => p.1.orderedInsert (· ≤ ·) p.2 := by
  refine (show PolyT fun p : List ℕ × ℕ => p.1.takeWhile (fun b => decide (b < p.2)) ++
      p.2 :: p.1.dropWhile (fun b => decide (b < p.2)) by fun_prop).congr ?_
  intro p; rw [List.orderedInsert_eq_take_drop]; simp

private theorem SCWMemPoly_len_oi (c : List ℕ) (a : ℕ) :
    len (c.orderedInsert (· ≤ ·) a) = len (a :: c) := by
  rw [len_list, len_list, ((List.perm_orderedInsert (· ≤ ·) a c).map _).sum_eq]

private theorem SCWMemPoly_isort_eq (l : List ℕ) :
    l.insertionSort (· ≤ ·) = l.reverse.foldl (fun c a => c.orderedInsert (· ≤ ·) a) [] := by
  rw [List.foldl_reverse]
  induction l with
  | nil => exact List.insertionSort_nil _
  | cons a l ih => simp [ih]

private theorem SCWMemPoly_isort_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).insertionSort (· ≤ ·) := by
  obtain ⟨s, hs, _, hls⟩ := PolyT.len_bound hl
  have h : PolyT fun x => (l x).reverse.foldl (fun c a => c.orderedInsert (· ≤ ·) a) [] := by
    refine PolyT.foldl_add (g := fun _ (c : List ℕ) (a : ℕ) => c.orderedInsert (· ≤ ·) a)
      (by fun_prop) (by fun_prop) ?_ ⟨fun n => s n + 2, hs.add (PB.const 2), ?_⟩
    · exact PolyT.comp (g := fun p : α × List ℕ × ℕ => (p.2.1, p.2.2)) SCWMemPoly_oi_polyT (by fun_prop)
    intro x c e he
    rw [List.mem_reverse] at he
    have := (len_le_of_mem he).trans (hls x)
    rw [SCWMemPoly_len_oi, len_cons]
    dsimp only
    omega
  exact h.congr fun x => (SCWMemPoly_isort_eq _).symm

/-- Sorted, without repetitions. -/
private def SCWMemPoly_srt (l : List ℕ) : List ℕ := l.dedup.insertionSort (· ≤ ·)

private theorem SCWMemPoly_srt_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => SCWMemPoly_srt (l x) := by
  unfold SCWMemPoly_srt
  exact SCWMemPoly_isort_polyT (by fun_prop)

private theorem SCWMemPoly_srt_pw (l : List ℕ) : (SCWMemPoly_srt l).Pairwise (· < ·) := by
  have h1 := List.pairwise_insertionSort (· ≤ ·) l.dedup
  have h2 : (SCWMemPoly_srt l).Nodup :=
    (List.perm_insertionSort _ _).nodup_iff.2 (List.nodup_dedup _)
  exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2

private theorem SCWMemPoly_mem_srt {l : List ℕ} {a : ℕ} : a ∈ SCWMemPoly_srt l ↔ a ∈ l := by
  unfold SCWMemPoly_srt
  rw [(List.perm_insertionSort _ _).mem_iff, List.mem_dedup]

private theorem SCWMemPoly_sort_eq_srt (s : Finset ℕ) (l : List ℕ) (h : ∀ a, a ∈ s ↔ a ∈ l) :
    s.sort (· ≤ ·) = SCWMemPoly_srt l := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ (SCWMemPoly_srt_pw l) fun a => ?_
  · exact ((Finset.pairwise_sort s (· ≤ ·)).and (Finset.sort_nodup s _)).imp
      fun h => lt_of_le_of_ne h.1 h.2
  · rw [Finset.mem_sort, SCWMemPoly_mem_srt, h]

private theorem SCWMemPoly_sort_toFinset (l : List ℕ) : l.toFinset.sort (· ≤ ·) = SCWMemPoly_srt l :=
  SCWMemPoly_sort_eq_srt _ _ fun _ => List.mem_toFinset

private theorem SCWMemPoly_setWt_toFinset (w : ℕ → ℕ) (l : List ℕ) :
    setWt w l.toFinset = (l.dedup.map w).sum := by
  unfold setWt
  rw [← List.toFinset_dedup, List.sum_toFinset _ (List.nodup_dedup l)]

private theorem SCWMemPoly_len_list_le {β : Type} [Enc β] (l : List β) (B : ℕ) (h : ∀ y ∈ l, len y ≤ B) :
    len l ≤ l.length * (B + 2) + 2 := by
  rw [len_list]
  have : (l.map fun a => len a + 2).sum ≤ l.length * (B + 2) := by
    have := List.sum_le_length_nsmul (l.map fun a => len a + 2) (B + 2) (by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      have := h a ha; omega)
    simpa using this
  omega

private theorem SCWMemPoly_min_unary {α : Type} [Enc α] {a E : α → ℕ} (ha : PolyT a) (hE : Unary E) :
    Unary fun x => min (a x) (E x) :=
  Unary.of_le hE (min' ha (Unary.poly hE)) fun _ => min_le_right _ _

/-! ## The oracle data, with lists -/

private theorem SCWMemPoly_sort_eq_pw (s : Finset ℕ) (l : List ℕ) (hl : l.Pairwise (· < ·))
    (h : ∀ a, a ∈ s ↔ a ∈ l) : s.sort (· ≤ ·) = l := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ hl fun a => ?_
  · exact ((Finset.pairwise_sort s (· ≤ ·)).and (Finset.sort_nodup s _)).imp
      fun h => lt_of_le_of_ne h.1 h.2
  · rw [Finset.mem_sort, h]

section MemL

variable (q : SCC × List ℕ)

/-- The sets. -/
private abbrev SCWMemPoly_F : List (List ℕ) := q.1.1.2.2.1

/-- The weights. -/
private abbrev SCWMemPoly_wt (i : ℕ) : ℕ := q.1.1.2.2.2.getD i 0

/-- `S`, sorted. -/
private def SCWMemPoly_SL : List ℕ := SCWMemPoly_srt q.2

/-- `X`, sorted. -/
private def SCWMemPoly_XL : List ℕ := SCWMemPoly_srt (q.2.flatMap fun i => (SCWMemPoly_F q).getD i [])

/-- `J`, sorted. -/
private def SCWMemPoly_JL : List ℕ :=
  (List.range (SCWMemPoly_F q).length).filter fun j => ((SCWMemPoly_F q).getD j []).all fun u => (SCWMemPoly_XL q).contains u

/-- `wt(S)`. -/
private def SCWMemPoly_w : ℕ := ((SCWMemPoly_SL q).map (SCWMemPoly_wt q)).sum

/-- `S ∩ [0, i)`. -/
private def SCWMemPoly_PL (i : ℕ) : List ℕ := (SCWMemPoly_SL q).filter fun j => decide (j < i)

/-- `Y_i`. -/
private def SCWMemPoly_YL (i : ℕ) : List ℕ :=
  (SCWMemPoly_XL q).filter fun u => !((i :: SCWMemPoly_PL q i).any fun j => ((SCWMemPoly_F q).getD j []).contains u)

/-- The test of case (c). -/
private def SCWMemPoly_cTest (i : ℕ) : Bool :=
  !(SCWMemPoly_SL q).contains i && decide ((SCWMemPoly_PL q i).length + 1 ≤ (SCWMemPoly_SL q).length) &&
    decide (((SCWMemPoly_PL q i).map (SCWMemPoly_wt q)).sum + SCWMemPoly_wt q i ≤ SCWMemPoly_w q)

/-- The case-(c) list, with lists for sets. -/
private def SCWMemPoly_csL : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) :=
  ((SCWMemPoly_JL q).filter (SCWMemPoly_cTest q)).map fun i =>
    (i, (SCWMemPoly_JL q).filter (fun j => decide (i < j)), SCWMemPoly_YL q i,
      (SCWMemPoly_SL q).length - (SCWMemPoly_PL q i).length - 1,
      SCWMemPoly_w q - ((SCWMemPoly_PL q i).map (SCWMemPoly_wt q)).sum - SCWMemPoly_wt q i)

end MemL

private theorem SCWMemPoly_mem_SL {q : SCC × List ℕ} {a : ℕ} : a ∈ SCWMemPoly_SL q ↔ a ∈ (memData q).S := by
  simp [SCWMemPoly_SL, SCWMemPoly_mem_srt, memData]

private theorem SCWMemPoly_mem_union {q : SCC × List ℕ} {u : ℕ} :
    u ∈ SC.unionOf (toSC q.1.1) q.2.toFinset ↔ u ∈ q.2.flatMap fun i => (SCWMemPoly_F q).getD i [] := by
  simp [SC.unionOf, SCInst.setOf, toSC, List.mem_flatMap]

private theorem SCWMemPoly_X_eq (q : SCC × List ℕ) : (memData q).X = SCWMemPoly_XL q := by
  simp only [memData, SCWMemPoly_XL, sortL]
  exact SCWMemPoly_sort_eq_srt _ _ fun _ => SCWMemPoly_mem_union

private theorem SCWMemPoly_mem_XL {q : SCC × List ℕ} {u : ℕ} :
    u ∈ SCWMemPoly_XL q ↔ u ∈ SC.unionOf (toSC q.1.1) q.2.toFinset := by
  rw [SCWMemPoly_XL, SCWMemPoly_mem_srt, SCWMemPoly_mem_union]

private theorem SCWMemPoly_JL_pw (q : SCC × List ℕ) : (SCWMemPoly_JL q).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private theorem SCWMemPoly_mem_JL {q : SCC × List ℕ} {j : ℕ} : j ∈ SCWMemPoly_JL q ↔ j ∈ (memData q).J := by
  simp only [SCWMemPoly_JL, memData, List.mem_filter, List.mem_range, Finset.mem_filter,
    Finset.mem_range, List.all_eq_true, List.contains_iff_mem, SCWMemPoly_mem_XL]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun u hu => h2 u ?_⟩
    simpa [SCInst.setOf, toSC] using hu
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun u hu => h2 ?_⟩
    simpa [SCInst.setOf, toSC] using hu

private theorem SCWMemPoly_J_eq (q : SCC × List ℕ) : (memData q).J = (SCWMemPoly_JL q).toFinset := by
  ext j; rw [List.mem_toFinset, SCWMemPoly_mem_JL]

private theorem SCWMemPoly_sortJ (q : SCC × List ℕ) : sortL (memData q).J = SCWMemPoly_JL q :=
  SCWMemPoly_sort_eq_pw _ _ (SCWMemPoly_JL_pw q) fun _ => SCWMemPoly_mem_JL.symm

private theorem SCWMemPoly_SL_nodup (q : SCC × List ℕ) : (SCWMemPoly_SL q).Nodup :=
  (SCWMemPoly_srt_pw _).imp (fun h => ne_of_lt h) |>.nodup

private theorem SCWMemPoly_S_eq (q : SCC × List ℕ) : (memData q).S = (SCWMemPoly_SL q).toFinset := by
  ext a; rw [List.mem_toFinset, SCWMemPoly_mem_SL]

private theorem SCWMemPoly_card_S (q : SCC × List ℕ) : (memData q).S.card = (SCWMemPoly_SL q).length := by
  rw [SCWMemPoly_S_eq, List.card_toFinset, (SCWMemPoly_SL_nodup q).dedup]

private theorem SCWMemPoly_setWt_nodup (w : ℕ → ℕ) {l : List ℕ} (hl : l.Nodup) :
    setWt w l.toFinset = (l.map w).sum := by
  rw [SCWMemPoly_setWt_toFinset, hl.dedup]

private theorem SCWMemPoly_w_eq (q : SCC × List ℕ) : (memData q).w = SCWMemPoly_w q := by
  have : (memData q).w = setWt (toSC q.1.1).wtOf (memData q).S := rfl
  rw [this, SCWMemPoly_S_eq, SCWMemPoly_setWt_nodup _ (SCWMemPoly_SL_nodup q)]
  rfl

private theorem SCWMemPoly_P_eq (q : SCC × List ℕ) (i : ℕ) :
    (memData q).S.filter (· < i) = (SCWMemPoly_PL q i).toFinset := by
  ext a; simp [SCWMemPoly_PL, SCWMemPoly_mem_SL]

private theorem SCWMemPoly_PL_nodup (q : SCC × List ℕ) (i : ℕ) : (SCWMemPoly_PL q i).Nodup :=
  (SCWMemPoly_SL_nodup q).filter _

private theorem SCWMemPoly_cs_eq (q : SCC × List ℕ) : (memData q).cs =
    (SCWMemPoly_csL q).map fun c => (c.1, c.2.1.toFinset, c.2.2.1.toFinset, c.2.2.2) := by
  have e : (memData q).cs = ((sortL (memData q).J).filter fun i => decide (i ∉ (memData q).S ∧
      ((memData q).S.filter (· < i)).card + 1 ≤ (memData q).S.card ∧
      setWt (toSC q.1.1).wtOf ((memData q).S.filter (· < i)) + (toSC q.1.1).wtOf i ≤
        (memData q).w)).map fun i =>
      (i, (memData q).J.filter (i < ·), SC.unionOf (toSC q.1.1) q.2.toFinset \
        SC.unionOf (toSC q.1.1) (insert i ((memData q).S.filter (· < i))),
        (memData q).S.card - ((memData q).S.filter (· < i)).card - 1,
        (memData q).w - setWt (toSC q.1.1).wtOf ((memData q).S.filter (· < i)) -
          (toSC q.1.1).wtOf i) := rfl
  rw [e, SCWMemPoly_sortJ, SCWMemPoly_csL, List.map_map]
  have hP : ∀ i, ((memData q).S.filter (· < i)).card = (SCWMemPoly_PL q i).length := fun i => by
    rw [SCWMemPoly_P_eq, List.card_toFinset, (SCWMemPoly_PL_nodup q i).dedup]
  have hPw : ∀ i, setWt (toSC q.1.1).wtOf ((memData q).S.filter (· < i)) =
      ((SCWMemPoly_PL q i).map (SCWMemPoly_wt q)).sum := fun i => by
    rw [SCWMemPoly_P_eq, SCWMemPoly_setWt_nodup _ (SCWMemPoly_PL_nodup q i)]; rfl
  have hwt : ∀ i, (toSC q.1.1).wtOf i = SCWMemPoly_wt q i := fun _ => rfl
  rw [List.filter_congr (q := SCWMemPoly_cTest q) fun i _ => by
    have hm : (SCWMemPoly_SL q).contains i = decide (i ∈ (memData q).S) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, SCWMemPoly_mem_SL, decide_eq_true_iff]
    simp only [SCWMemPoly_cTest, hm, hP, hPw, SCWMemPoly_card_S, SCWMemPoly_w_eq, hwt]
    by_cases h1 : i ∈ (memData q).S <;> simp [h1]]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, hP, hPw, SCWMemPoly_card_S, SCWMemPoly_w_eq, hwt, Prod.mk.injEq, true_and,
    and_true]
  refine ⟨?_, ?_⟩
  · ext j; simp [SCWMemPoly_J_eq]
  · ext u
    simp only [Finset.mem_sdiff, List.mem_toFinset, SCWMemPoly_YL, List.mem_filter, ← SCWMemPoly_mem_XL,
      Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem]
    simp only [SC.unionOf, Finset.mem_biUnion, Finset.mem_insert, SCWMemPoly_P_eq, List.mem_toFinset,
      SCInst.setOf, toSC, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj hu => h2 ⟨j, hj, hu⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun ⟨j, hj, hu⟩ => h2 j hj hu⟩

/-! ## The term of the oracle -/

/-- The `z`-th subset of `X`, as a list. -/
private def SCWMemPoly_ZL (X : List ℕ) (z : ℕ) : List ℕ :=
  ((List.range X.length).filter fun i => z.testBit i).map fun i => X.getD i 0

/-- The indices of `JJ` whose sets avoid `ZL`. -/
private theorem SCWMemPoly_Z_eq (X : List ℕ) (z : ℕ) : subsetOfBits X z = (SCWMemPoly_ZL X z).toFinset := by
  ext u; simp [subsetOfBits, SCWMemPoly_ZL]

private theorem SCWMemPoly_XL_polyT : PolyT SCWMemPoly_XL := by
  unfold SCWMemPoly_XL
  exact SCWMemPoly_srt_polyT (by fun_prop)

private theorem SCWMemPoly_SL_polyT : PolyT SCWMemPoly_SL := by
  unfold SCWMemPoly_SL
  exact SCWMemPoly_srt_polyT (by fun_prop)

private theorem SCWMemPoly_JL_polyT : PolyT SCWMemPoly_JL := by
  have hX : PolyT fun p : (SCC × List ℕ) × ℕ => SCWMemPoly_XL p.1 :=
    SCWMemPoly_XL_polyT.comp (g := fun p : (SCC × List ℕ) × ℕ => p.1) (by fun_prop)
  have hX2 : PolyT fun p : ((SCC × List ℕ) × ℕ) × ℕ => SCWMemPoly_XL p.1.1 :=
    SCWMemPoly_XL_polyT.comp (g := fun p : ((SCC × List ℕ) × ℕ) × ℕ => p.1.1) (by fun_prop)
  have hr : PolyT fun q : SCC × List ℕ => List.range (SCWMemPoly_F q).length :=
    range (Unary.of_length (by fun_prop))
  unfold SCWMemPoly_JL
  fun_prop

private theorem SCWMemPoly_w_polyT : PolyT SCWMemPoly_w := by
  have := SCWMemPoly_SL_polyT
  unfold SCWMemPoly_w SCWMemPoly_wt
  fun_prop

private theorem SCWMemPoly_PL_polyT : PolyT fun p : (SCC × List ℕ) × ℕ => SCWMemPoly_PL p.1 p.2 := by
  have hS : PolyT fun p : (SCC × List ℕ) × ℕ => SCWMemPoly_SL p.1 :=
    SCWMemPoly_SL_polyT.comp (g := fun p : (SCC × List ℕ) × ℕ => p.1) (by fun_prop)
  unfold SCWMemPoly_PL
  fun_prop

private theorem SCWMemPoly_YL_polyT : PolyT fun p : (SCC × List ℕ) × ℕ => SCWMemPoly_YL p.1 p.2 := by
  have hX : PolyT fun p : (SCC × List ℕ) × ℕ => SCWMemPoly_XL p.1 :=
    SCWMemPoly_XL_polyT.comp (g := fun p : (SCC × List ℕ) × ℕ => p.1) (by fun_prop)
  have hP : PolyT fun p : ((SCC × List ℕ) × ℕ) × ℕ => SCWMemPoly_PL p.1.1 p.1.2 :=
    SCWMemPoly_PL_polyT.comp (g := fun p : ((SCC × List ℕ) × ℕ) × ℕ => p.1) (by fun_prop)
  unfold SCWMemPoly_YL
  fun_prop

private theorem SCWMemPoly_cTest_polyT : PolyT fun p : (SCC × List ℕ) × ℕ => SCWMemPoly_cTest p.1 p.2 := by
  have hS : PolyT fun p : (SCC × List ℕ) × ℕ => SCWMemPoly_SL p.1 :=
    SCWMemPoly_SL_polyT.comp (g := fun p : (SCC × List ℕ) × ℕ => p.1) (by fun_prop)
  have hw : PolyT fun p : (SCC × List ℕ) × ℕ => SCWMemPoly_w p.1 :=
    SCWMemPoly_w_polyT.comp (g := fun p : (SCC × List ℕ) × ℕ => p.1) (by fun_prop)
  have hP := SCWMemPoly_PL_polyT
  unfold SCWMemPoly_cTest SCWMemPoly_wt
  fun_prop

private theorem SCWMemPoly_csL_polyT : PolyT SCWMemPoly_csL := by
  have hJ := SCWMemPoly_JL_polyT
  have hJ2 : PolyT fun p : (SCC × List ℕ) × ℕ => SCWMemPoly_JL p.1 :=
    SCWMemPoly_JL_polyT.comp (g := fun p : (SCC × List ℕ) × ℕ => p.1) (by fun_prop)
  have hS : PolyT fun p : (SCC × List ℕ) × ℕ => SCWMemPoly_SL p.1 :=
    SCWMemPoly_SL_polyT.comp (g := fun p : (SCC × List ℕ) × ℕ => p.1) (by fun_prop)
  have hw : PolyT fun p : (SCC × List ℕ) × ℕ => SCWMemPoly_w p.1 :=
    SCWMemPoly_w_polyT.comp (g := fun p : (SCC × List ℕ) × ℕ => p.1) (by fun_prop)
  have hP := SCWMemPoly_PL_polyT
  have hY := SCWMemPoly_YL_polyT
  have hT := SCWMemPoly_cTest_polyT
  have hsum : PolyT fun p : (SCC × List ℕ) × ℕ => ((SCWMemPoly_PL p.1 p.2).map (SCWMemPoly_wt p.1)).sum := by
    unfold SCWMemPoly_wt; fun_prop
  have hr : PolyT fun p : (SCC × List ℕ) × ℕ => (SCWMemPoly_SL p.1).length - (SCWMemPoly_PL p.1 p.2).length - 1 :=
    sub (sub (length hS) (length hP)) (const 1)
  have ha : PolyT fun p : (SCC × List ℕ) × ℕ =>
      SCWMemPoly_w p.1 - ((SCWMemPoly_PL p.1 p.2).map (SCWMemPoly_wt p.1)).sum - SCWMemPoly_wt p.1 p.2 :=
    sub (sub hw hsum) (by unfold SCWMemPoly_wt; fun_prop)
  have hf : PolyT fun p : (SCC × List ℕ) × ℕ => (p.2, (SCWMemPoly_JL p.1).filter (fun j => decide (p.2 < j)),
      SCWMemPoly_YL p.1 p.2, (SCWMemPoly_SL p.1).length - (SCWMemPoly_PL p.1 p.2).length - 1,
      SCWMemPoly_w p.1 - ((SCWMemPoly_PL p.1 p.2).map (SCWMemPoly_wt p.1)).sum - SCWMemPoly_wt p.1 p.2) :=
    prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk hY (prodMk hr ha)))
  unfold SCWMemPoly_csL
  exact map hf (filter hT hJ)

private theorem SCWMemPoly_ZL_polyT : PolyT fun p : List ℕ × ℕ => SCWMemPoly_ZL p.1 p.2 := by
  have hr : PolyT fun p : List ℕ × ℕ => List.range p.1.length := range (Unary.of_length (by fun_prop))
  unfold SCWMemPoly_ZL
  fun_prop

/-! ## `pyMod` -/

private theorem SCWMemPoly_unary_le {α : Type} [Enc α] {R : α → ℕ} (hR : Unary R) :
    ∃ t, PB t ∧ Monotone t ∧ ∀ x, R x ≤ t (len x) := by
  obtain ⟨t, ht, htm, hl⟩ := len_bound hR
  exact ⟨t, ht, htm, fun x => by have := hl x; rw [len_units] at this; simp at this; omega⟩

private def SCWMemPoly_pyStep (M T r : ℕ) (w : ℕ → ℕ) (v : List ℕ) (j : ℕ) : List ℕ :=
  (List.range (r + 1)).map fun i =>
    (v.getD i 0 + if 1 ≤ i then v.getD (i - 1) 0 * powMod T (w j) (max 1 M) else 0) % M

private def SCWMemPoly_pyInit (M r : ℕ) : List ℕ :=
  (List.range (r + 1)).map fun i => if i = 0 then 1 % M else 0

private theorem SCWMemPoly_pyMod_eq (M T r : ℕ) (w : ℕ → ℕ) (js : List ℕ) :
    pyMod M T r w js = (js.foldl (SCWMemPoly_pyStep M T r w) (SCWMemPoly_pyInit M r)).getD r 0 :=
  rfl

private theorem SCWMemPoly_getD_le {v : List ℕ} {B : ℕ} (h : ∀ e ∈ v, e ≤ B) (i : ℕ) :
    v.getD i 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases h1 : v[i]? with
  | none => simp
  | some e => exact h e (List.mem_of_getElem? h1)

private theorem SCWMemPoly_pyStep_le {M T r : ℕ} {w : ℕ → ℕ} {v : List ℕ}
    (h : ∀ e ∈ v, e ≤ M + 1) (j : ℕ) : ∀ e ∈ SCWMemPoly_pyStep M T r w v j, e ≤ M + 1 := by
  intro e he
  simp only [SCWMemPoly_pyStep, List.mem_map, List.mem_range] at he
  obtain ⟨i, -, rfl⟩ := he
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · subst h0
    have : powMod T (w j) (max 1 0) = 0 := by
      rw [powMod_eq, show max 1 0 = 1 from rfl, Nat.mod_one]
    rw [this]
    simp only [mul_zero, Nat.mod_zero]
    have := SCWMemPoly_getD_le h i
    split_ifs <;> omega
  · exact (Nat.mod_lt _ h0).le.trans (Nat.le_succ _)

private theorem SCWMemPoly_pyFold (M T r : ℕ) (w : ℕ → ℕ) : ∀ (js v : List ℕ),
    v.length = r + 1 → (∀ e ∈ v, e ≤ M + 1) →
    (js.foldl (SCWMemPoly_pyStep M T r w) v).length = r + 1 ∧
      ∀ e ∈ js.foldl (SCWMemPoly_pyStep M T r w) v, e ≤ M + 1
  | [], v, h1, h2 => ⟨h1, h2⟩
  | j :: js, v, _, h2 => by
    rw [List.foldl_cons]
    exact SCWMemPoly_pyFold M T r w js _ (by simp [SCWMemPoly_pyStep])
      (SCWMemPoly_pyStep_le h2 j)

private theorem SCWMemPoly_pyInit_ok (M r : ℕ) :
    (SCWMemPoly_pyInit M r).length = r + 1 ∧ ∀ e ∈ SCWMemPoly_pyInit M r, e ≤ M + 1 := by
  refine ⟨by simp [SCWMemPoly_pyInit], fun e he => ?_⟩
  simp only [SCWMemPoly_pyInit, List.mem_map, List.mem_range] at he
  obtain ⟨i, -, rfl⟩ := he
  have := Nat.mod_le 1 M
  split_ifs <;> omega

private theorem SCWMemPoly_pyMod_polyT {α : Type} [Enc α] {M T R : α → ℕ} {w : α → ℕ → ℕ}
    {js : α → List ℕ} (hM : PolyT M) (hT : PolyT T) (hR : Unary R)
    (hw : PolyT fun p : α × ℕ => w p.1 p.2) (hjs : PolyT js) :
    PolyT fun x => pyMod (M x) (T x) (R x) (w x) (js x) := by
  have hRp := Unary.poly hR
  have hR1 : PolyT fun p : α × List ℕ × ℕ => List.range (R p.1 + 1) :=
    range (Unary.add (hR.comp (h := fun p : α × List ℕ × ℕ => p.1) (by fun_prop))
      (Unary.const 1))
  have hpow : PolyT fun p : (α × List ℕ × ℕ) × ℕ =>
      powMod (T p.1.1) (w p.1.1 p.1.2.2) (max 1 (M p.1.1)) :=
    powMod_polyT.comp (g := fun p : (α × List ℕ × ℕ) × ℕ => (T p.1.1, w p.1.1 p.1.2.2, M p.1.1))
      (prodMk (hT.comp (by fun_prop)) (prodMk
        (hw.comp (g := fun p : (α × List ℕ × ℕ) × ℕ => (p.1.1, p.1.2.2)) (by fun_prop))
        (hM.comp (by fun_prop))))
  have hst : PolyT fun p : α × List ℕ × ℕ =>
      SCWMemPoly_pyStep (M p.1) (T p.1) (R p.1) (w p.1) p.2.1 p.2.2 := by
    unfold SCWMemPoly_pyStep
    fun_prop
  have hR0 : PolyT fun x : α => List.range (R x + 1) :=
    range (Unary.add hR (Unary.const 1))
  have hin : PolyT fun x : α => SCWMemPoly_pyInit (M x) (R x) := by
    unfold SCWMemPoly_pyInit
    fun_prop
  obtain ⟨tR, htR, htRm, hRl⟩ := SCWMemPoly_unary_le hR
  obtain ⟨tM, htM, htMm, hMl⟩ := len_bound (show PolyT fun x => M x + 1 by fun_prop)
  have hF : PolyT fun x => (js x).foldl (SCWMemPoly_pyStep (M x) (T x) (R x) (w x))
      (SCWMemPoly_pyInit (M x) (R x)) := by
    refine foldl (l := js) (a := fun x => SCWMemPoly_pyInit (M x) (R x))
      (g := fun x => SCWMemPoly_pyStep (M x) (T x) (R x) (w x)) hjs hin hst
      ⟨fun n => (tR n + 1) * (tM n + 2) + 2,
        ((htR.add (PB.const 1)).mul (htM.add (PB.const 2))).add (PB.const 2), fun x k => ?_⟩
    obtain ⟨h0l, h0b⟩ := SCWMemPoly_pyInit_ok (M x) (R x)
    obtain ⟨hl, hb⟩ := SCWMemPoly_pyFold (M x) (T x) (R x) (w x) ((js x).take k) _ h0l h0b
    have h1 := SCWMemPoly_len_list_le _ (len (M x + 1)) fun e he => len_nat_mono (hb e he)
    rw [hl] at h1
    refine h1.trans ?_
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right (hRl x) 1)
      (Nat.add_le_add_right (hMl x) 2)) 2
  exact (show PolyT fun x => ((js x).foldl (SCWMemPoly_pyStep (M x) (T x) (R x) (w x))
      (SCWMemPoly_pyInit (M x) (R x))).getD (R x) 0 by fun_prop).congr
    fun x => (SCWMemPoly_pyMod_eq _ _ _ _ _).symm

/-- The Teichmüller point, polynomial-time (copied from `WFree/PtPolyT.lean`). -/
private theorem SCWMemPoly_teich {α : Type} [Enc α] {q K x : α → ℕ} (hq : PolyT q) (hx : PolyT x)
    (hK : Unary K) : PolyT fun a => teich (q a) (K a) (x a) := by
  have hE : PolyT fun a => q a ^ (K a - 1) :=
    pow_unary hq (Unary.of_le hK (sub hK.poly (const 1)) fun c => Nat.sub_le _ _)
  have hM : PolyT fun a => q a ^ K a := pow_unary hq hK
  have hP : PolyT fun a => powMod (x a) (q a ^ (K a - 1)) (max 1 (q a ^ K a)) :=
    powMod_polyT.comp (g := fun a => (x a, q a ^ (K a - 1), q a ^ K a))
      (prodMk hx (prodMk hE hM))
  have hT0 : PolyT fun a => if K a = 1 then x a else if K a = 0 then 0 else 1 :=
    ite' (decide_eq hK.poly (const 1)) hx
      (ite' (decide_eq hK.poly (const 0)) (const 0) (const 1))
  have h : PolyT fun a => if q a = 0 then (if K a = 1 then x a else if K a = 0 then 0 else 1)
      else powMod (x a) (q a ^ (K a - 1)) (max 1 (q a ^ K a)) :=
    ite' (decide_eq hq (const 0)) hT0 hP
  refine h.congr fun a => ?_
  by_cases h0 : q a = 0
  · rw [if_pos h0]
    unfold teich
    rw [h0, powMod_eq]
    generalize K a = k
    rcases k with _ | _ | k <;> simp [Nat.mod_one]
  · rw [if_neg h0]
    have hpos : 1 ≤ q a ^ K a := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero h0)
    unfold teich
    rw [powMod_eq, powMod_eq, max_eq_right hpos]

/-! ## One count -/

private theorem SCWMemPoly_K_unary : Unary fun Q : CntQ => Q.K := by
  unfold CntQ.K CntQ.J
  exact Unary.add (Unary.of_length (by fun_prop)) (Unary.const 1)

private theorem SCWMemPoly_M_polyT : PolyT fun Q : CntQ => Q.M := by
  unfold CntQ.M
  exact pow_unary (by unfold CntQ.q; fun_prop) SCWMemPoly_K_unary

/-- The indices of `js` whose sets avoid `ZL`. -/
private def SCWMemPoly_av (F : List (List ℕ)) (ZL js : List ℕ) : List ℕ :=
  js.filter fun j => (F.getD j []).all fun u => !ZL.contains u

private theorem SCWMemPoly_av_polyT :
    PolyT fun p : List (List ℕ) × List ℕ × List ℕ => SCWMemPoly_av p.1 p.2.1 p.2.2 := by
  unfold SCWMemPoly_av
  fun_prop

/-- The guarded value of `cntTerm`, with lists for sets and the clamped size. -/
private def SCWMemPoly_vL (z : (CntQ × ℕ) × ℕ) : ℕ :=
  if z.1.1.r ≤ z.1.1.J.length then
    pyMod z.1.1.M (teich z.1.1.q z.1.1.K (z.1.2 + 1)) (min z.1.1.r z.1.1.J.length)
      (fun i => z.1.1.1.2.2.2.getD i 0)
      (SCWMemPoly_av z.1.1.1.2.2.1 (SCWMemPoly_ZL z.1.1.Y z.2) z.1.1.J)
  else 0

/-- `cntTerm`, with lists for sets and the clamped size. -/
private def SCWMemPoly_termL (z : (CntQ × ℕ) × ℕ) : ℕ :=
  if (SCWMemPoly_ZL z.1.1.Y z.2).dedup.length % 2 = 0 then SCWMemPoly_vL z % z.1.1.M
  else (z.1.1.M - SCWMemPoly_vL z % z.1.1.M) % z.1.1.M

private theorem SCWMemPoly_term_eq (z : (CntQ × ℕ) × ℕ) : cntTerm z = SCWMemPoly_termL z := by
  have hZ := SCWMemPoly_Z_eq z.1.1.Y z.2
  have hc : (subsetOfBits z.1.1.Y z.2).card = (SCWMemPoly_ZL z.1.1.Y z.2).dedup.length := by
    rw [hZ, List.card_toFinset]
  have hf : (z.1.1.J.filter fun i => decide (Disjoint ((toSC z.1.1.t).setOf i)
      (subsetOfBits z.1.1.Y z.2))) = SCWMemPoly_av z.1.1.1.2.2.1 (SCWMemPoly_ZL z.1.1.Y z.2) z.1.1.J := by
    unfold SCWMemPoly_av
    refine List.filter_congr fun i _ => ?_
    rw [hZ, Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [SCInst.setOf, toSC, CntQ.t, Finset.disjoint_left, List.mem_toFinset, List.all_eq_true,
      Bool.not_eq_true']
    constructor
    · intro h a ha; simpa using h ha
    · intro h a ha; simpa using h a ha
  unfold cntTerm SCWMemPoly_termL SCWMemPoly_vL
  simp only [hc, hf]
  by_cases hr : z.1.1.r ≤ z.1.1.J.length
  · simp only [hr, ite_true, min_eq_left hr]
    rfl
  · simp only [hr, ite_false]

private theorem SCWMemPoly_termL_polyT : PolyT SCWMemPoly_termL := by
  have hY : PolyT fun z : (CntQ × ℕ) × ℕ => z.1.1.Y := by unfold CntQ.Y; fun_prop
  have hJ : PolyT fun z : (CntQ × ℕ) × ℕ => z.1.1.J := by unfold CntQ.J; fun_prop
  have hr : PolyT fun z : (CntQ × ℕ) × ℕ => z.1.1.r := by unfold CntQ.r; fun_prop
  have hq : PolyT fun z : (CntQ × ℕ) × ℕ => z.1.1.q := by unfold CntQ.q; fun_prop
  have hZ : PolyT fun z : (CntQ × ℕ) × ℕ => SCWMemPoly_ZL z.1.1.Y z.2 :=
    SCWMemPoly_ZL_polyT.comp (g := fun z : (CntQ × ℕ) × ℕ => (z.1.1.Y, z.2))
      (prodMk hY (by fun_prop))
  have hM : PolyT fun z : (CntQ × ℕ) × ℕ => z.1.1.M :=
    SCWMemPoly_M_polyT.comp (g := fun z : (CntQ × ℕ) × ℕ => z.1.1) (by fun_prop)
  have hK : Unary fun z : (CntQ × ℕ) × ℕ => z.1.1.K :=
    SCWMemPoly_K_unary.comp (h := fun z : (CntQ × ℕ) × ℕ => z.1.1) (by fun_prop)
  have hT : PolyT fun z : (CntQ × ℕ) × ℕ => teich z.1.1.q z.1.1.K (z.1.2 + 1) :=
    SCWMemPoly_teich (q := fun z : (CntQ × ℕ) × ℕ => z.1.1.q) (K := fun z => z.1.1.K)
      (x := fun z => z.1.2 + 1) hq (by fun_prop) hK
  have hR : Unary fun z : (CntQ × ℕ) × ℕ => min z.1.1.r z.1.1.J.length :=
    SCWMemPoly_min_unary hr (Unary.of_length hJ)
  have hav : PolyT fun z : (CntQ × ℕ) × ℕ =>
      SCWMemPoly_av z.1.1.1.2.2.1 (SCWMemPoly_ZL z.1.1.Y z.2) z.1.1.J :=
    SCWMemPoly_av_polyT.comp (g := fun z : (CntQ × ℕ) × ℕ =>
      (z.1.1.1.2.2.1, SCWMemPoly_ZL z.1.1.Y z.2, z.1.1.J)) (prodMk (by fun_prop) (prodMk hZ hJ))
  have hp : PolyT fun z : (CntQ × ℕ) × ℕ => pyMod z.1.1.M (teich z.1.1.q z.1.1.K (z.1.2 + 1))
      (min z.1.1.r z.1.1.J.length) (fun i => z.1.1.1.2.2.2.getD i 0)
      (SCWMemPoly_av z.1.1.1.2.2.1 (SCWMemPoly_ZL z.1.1.Y z.2) z.1.1.J) :=
    SCWMemPoly_pyMod_polyT (M := fun z : (CntQ × ℕ) × ℕ => z.1.1.M)
      (T := fun z => teich z.1.1.q z.1.1.K (z.1.2 + 1)) (R := fun z => min z.1.1.r z.1.1.J.length)
      (w := fun z i => z.1.1.1.2.2.2.getD i 0)
      (js := fun z => SCWMemPoly_av z.1.1.1.2.2.1 (SCWMemPoly_ZL z.1.1.Y z.2) z.1.1.J)
      hM hT hR (by fun_prop) hav
  have hv : PolyT SCWMemPoly_vL :=
    ite' (decide_le hr (length hJ)) hp (const 0)
  have hpar : PolyT fun z : (CntQ × ℕ) × ℕ => (SCWMemPoly_ZL z.1.1.Y z.2).dedup.length % 2 :=
    mod (length (dedup hZ)) (const 2)
  exact ite' (decide_eq hpar (const 0)) (mod hv hM) (mod (sub hM (mod hv hM)) hM)

private theorem SCWMemPoly_cntOuter : PolyT cntOuter := by
  have hq : PolyT fun z : (CntQ × ℕ) × ℕ => z.1.1.q := by unfold CntQ.q; fun_prop
  have ha : PolyT fun z : (CntQ × ℕ) × ℕ => z.1.1.a := by unfold CntQ.a; fun_prop
  have hM : PolyT fun z : (CntQ × ℕ) × ℕ => z.1.1.M :=
    SCWMemPoly_M_polyT.comp (g := fun z : (CntQ × ℕ) × ℕ => z.1.1) (by fun_prop)
  have hK : Unary fun z : (CntQ × ℕ) × ℕ => z.1.1.K :=
    SCWMemPoly_K_unary.comp (h := fun z : (CntQ × ℕ) × ℕ => z.1.1) (by fun_prop)
  have hT : PolyT fun z : (CntQ × ℕ) × ℕ => teich z.1.1.q z.1.1.K (z.1.2 + 1) :=
    SCWMemPoly_teich (q := fun z : (CntQ × ℕ) × ℕ => z.1.1.q) (K := fun z => z.1.1.K)
      (x := fun z => z.1.2 + 1) hq (by fun_prop) hK
  have hpow : PolyT fun z : (CntQ × ℕ) × ℕ =>
      powMod (teich z.1.1.q z.1.1.K (z.1.2 + 1)) ((z.1.1.q - 2) * z.1.1.a) (max 1 z.1.1.M) :=
    powMod_polyT.comp (g := fun z : (CntQ × ℕ) × ℕ =>
      (teich z.1.1.q z.1.1.K (z.1.2 + 1), (z.1.1.q - 2) * z.1.1.a, z.1.1.M))
      (prodMk hT (prodMk (mul (sub hq (const 2)) ha) hM))
  unfold cntOuter
  dsimp only
  exact mod (mul hpow (mod (snd id') hM)) hM

private theorem SCWMemPoly_cntFin : PolyT cntFin := by
  have hq : PolyT fun z : CntQ × ℕ => z.1.q := by unfold CntQ.q; fun_prop
  have hM : PolyT fun z : CntQ × ℕ => z.1.M :=
    SCWMemPoly_M_polyT.comp (g := fun z : CntQ × ℕ => z.1) (by fun_prop)
  have hQK : PolyT fun z : CntQ × ℕ => z.1.q ^ z.1.K := hM
  have hinv : PolyT fun z : CntQ × ℕ => invQm1 z.1.q z.1.K :=
    sub hQK (div (sub hQK (const 1)) (sub hq (const 1)))
  exact mod (mul hinv (snd id')) hM

/-! ## The oracle -/

/-- `memQ`, with lists. -/
private def SCWMemPoly_memQL (z : MemWD × ℕ) : CntQ :=
  let q := z.1.1
  let m := (SCWMemPoly_F q).length
  let w := SCWMemPoly_w q
  let B := w * (m + 1)
  let i := z.2
  if i < B then (q.1.1, SCWMemPoly_JL q, SCWMemPoly_XL q, i % (m + 1), i / (m + 1), z.1.2)
  else if i < B + (SCWMemPoly_SL q).length then
    (q.1.1, SCWMemPoly_JL q, SCWMemPoly_XL q, i - B, w, z.1.2)
  else
    let c := (SCWMemPoly_csL q).getD (i - B - (SCWMemPoly_SL q).length) (0, [], [], 0, 0)
    (q.1.1, SCWMemPoly_srt c.2.1, SCWMemPoly_srt c.2.2.1, c.2.2.2.1, c.2.2.2.2, z.1.2)

private theorem SCWMemPoly_memQ_eq (z : MemWD × ℕ) : memQ z = SCWMemPoly_memQL z := by
  have hm : (memData z.1.1).I.m = (SCWMemPoly_F z.1.1).length := rfl
  have hd : ((0 : ℕ), (∅ : Finset ℕ), (∅ : Finset ℕ), (0 : ℕ), (0 : ℕ)) =
      (fun c : ℕ × List ℕ × List ℕ × ℕ × ℕ => (c.1, c.2.1.toFinset, c.2.2.1.toFinset, c.2.2.2))
        (0, [], [], 0, 0) := by simp
  unfold memQ SCWMemPoly_memQL
  simp only [hm, SCWMemPoly_w_eq, SCWMemPoly_card_S, SCWMemPoly_sortJ, SCWMemPoly_X_eq,
    SCWMemPoly_cs_eq]
  split_ifs
  · rfl
  · rfl
  · rw [hd, List.getD_map]
    simp only [sortL, SCWMemPoly_sort_toFinset]

private theorem SCWMemPoly_memQ_polyT : PolyT memQ := by
  refine PolyT.congr ?_ fun z => (SCWMemPoly_memQ_eq z).symm
  have hF : PolyT fun z : MemWD × ℕ => (SCWMemPoly_F z.1.1).length := by fun_prop
  have hw : PolyT fun z : MemWD × ℕ => SCWMemPoly_w z.1.1 :=
    SCWMemPoly_w_polyT.comp (g := fun z : MemWD × ℕ => z.1.1) (by fun_prop)
  have hJ : PolyT fun z : MemWD × ℕ => SCWMemPoly_JL z.1.1 :=
    SCWMemPoly_JL_polyT.comp (g := fun z : MemWD × ℕ => z.1.1) (by fun_prop)
  have hX : PolyT fun z : MemWD × ℕ => SCWMemPoly_XL z.1.1 :=
    SCWMemPoly_XL_polyT.comp (g := fun z : MemWD × ℕ => z.1.1) (by fun_prop)
  have hS : PolyT fun z : MemWD × ℕ => SCWMemPoly_SL z.1.1 :=
    SCWMemPoly_SL_polyT.comp (g := fun z : MemWD × ℕ => z.1.1) (by fun_prop)
  have hcs : PolyT fun z : MemWD × ℕ => SCWMemPoly_csL z.1.1 :=
    SCWMemPoly_csL_polyT.comp (g := fun z : MemWD × ℕ => z.1.1) (by fun_prop)
  have hB : PolyT fun z : MemWD × ℕ => SCWMemPoly_w z.1.1 * ((SCWMemPoly_F z.1.1).length + 1) :=
    mul hw (add hF (const 1))
  have hc : PolyT fun z : MemWD × ℕ => (SCWMemPoly_csL z.1.1).getD
      (z.2 - SCWMemPoly_w z.1.1 * ((SCWMemPoly_F z.1.1).length + 1) - (SCWMemPoly_SL z.1.1).length)
      (0, [], [], 0, 0) :=
    getD hcs (sub (sub (snd id') hB) (length hS)) (const _)
  have ht : PolyT fun z : MemWD × ℕ => z.1.1.1.1 := by fun_prop
  have hq : PolyT fun z : MemWD × ℕ => z.1.2 := by fun_prop
  have hi : PolyT fun z : MemWD × ℕ => z.2 := by fun_prop
  have h1 := prodMk ht (prodMk hJ (prodMk hX (prodMk (mod hi (add hF (const 1)))
    (prodMk (div hi (add hF (const 1))) hq))))
  have h2 := prodMk ht (prodMk hJ (prodMk hX (prodMk (sub hi hB) (prodMk hw hq))))
  have h3 := prodMk ht (prodMk (SCWMemPoly_srt_polyT (fst (snd hc)))
    (prodMk (SCWMemPoly_srt_polyT (fst (snd (snd hc))))
    (prodMk (fst (snd (snd (snd hc)))) (prodMk (snd (snd (snd (snd hc)))) hq))))
  exact ite' (decide_lt hi hB) h1 (ite' (decide_lt hi (add hB (length hS))) h2 h3)

private theorem SCWMemPoly_memNQ_polyT : PolyT memNQ := by
  have hw : PolyT fun d : MemWD => SCWMemPoly_w d.1 :=
    SCWMemPoly_w_polyT.comp (g := fun d : MemWD => d.1) (by fun_prop)
  have hS : PolyT fun d : MemWD => SCWMemPoly_SL d.1 :=
    SCWMemPoly_SL_polyT.comp (g := fun d : MemWD => d.1) (by fun_prop)
  have hcs : PolyT fun d : MemWD => SCWMemPoly_csL d.1 :=
    SCWMemPoly_csL_polyT.comp (g := fun d : MemWD => d.1) (by fun_prop)
  have hF : PolyT fun d : MemWD => (SCWMemPoly_F d.1).length := by fun_prop
  have h : PolyT fun d : MemWD => SCWMemPoly_w d.1 * ((SCWMemPoly_F d.1).length + 1) +
      (SCWMemPoly_SL d.1).length + (SCWMemPoly_csL d.1).length :=
    add (add (mul hw (add hF (const 1))) (length hS)) (length hcs)
  refine h.congr fun d => ?_
  have hm : (memData d.1).I.m = (SCWMemPoly_F d.1).length := rfl
  unfold memNQ
  simp only [hm, SCWMemPoly_w_eq, SCWMemPoly_card_S, SCWMemPoly_cs_eq, List.length_map]

private theorem SCWMemPoly_memFinW_polyT : PolyT memFinW := by
  have hS : PolyT fun z : MemWD × Bool => SCWMemPoly_SL z.1.1 :=
    SCWMemPoly_SL_polyT.comp (g := fun z : MemWD × Bool => z.1.1) (by fun_prop)
  have h : PolyT fun z : MemWD × Bool =>
      ((SCWMemPoly_SL z.1.1).all fun a => decide (a < (SCWMemPoly_F z.1.1).length)) && !z.2 := by
    fun_prop
  refine h.congr fun z => ?_
  have hm : (memData z.1.1).I.m = (SCWMemPoly_F z.1.1).length := rfl
  unfold memFinW
  rw [hm, SCWMemPoly_S_eq]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  simp [Finset.subset_iff]

private theorem SCWMemPoly_memLow_polyT : PolyT memLow := by
  show PolyT fun x : SCC × List ℕ => x.1.1.2.2.1.length * x.1.1.2.1 + 2
  fun_prop

end SCWMemPolyPriv

/-- **C4.** `cntM` is a polynomial-time stepped machine. -/
theorem cntM_isPolyT : Nonempty (IsPolyT cntM) := by
  have hTerm : PolyT cntTerm :=
    SCWMemPoly_termL_polyT.congr fun z => (SCWMemPoly_term_eq z).symm
  have : IsPolyT (Stepped.ofFun cntTerm) := IsPolyT.ofFun hTerm
  have hN : PolyT fun p : CntQ × ℕ => 2 ^ p.1.Y.length :=
    PolyT.two_pow (Unary.of_length (by unfold CntQ.Y; fun_prop))
  have hIn : IsPolyT cntInner := by
    unfold cntInner
    exact IsPolyT.foldRange hN (by fun_prop) (by fun_prop)
  have : IsPolyT (Stepped.ofFun cntOuter) := IsPolyT.ofFun SCWMemPoly_cntOuter
  have : IsPolyT (Stepped.bind cntInner (Stepped.ofFun cntOuter)) := IsPolyT.bind
  have hSum : IsPolyT cntSum := by
    unfold cntSum
    exact IsPolyT.foldRange (by unfold CntQ.q; fun_prop) (by fun_prop) (by fun_prop)
  have : IsPolyT (Stepped.ofFun cntFin) := IsPolyT.ofFun SCWMemPoly_cntFin
  unfold cntM
  exact ⟨IsPolyT.bind⟩

/-- **C4.** `memWM` is a polynomial-time stepped machine. -/
theorem memWM_isPolyT : Nonempty (IsPolyT memWM) := by
  obtain ⟨hC⟩ := cntM_isPolyT
  have : IsPolyT cntM := hC
  obtain ⟨hP⟩ := primeFromM_isPolyT
  have : IsPolyT primeFromM := hP
  have : IsPolyT (Stepped.mapIn memQ cntM) := IsPolyT.mapIn SCWMemPoly_memQ_polyT
  have : IsPolyT (Stepped.foldRange memNQ (Stepped.mapIn memQ cntM)
      (fun acc _ v => acc || decide (0 < v)) (fun _ => false)) :=
    IsPolyT.foldRange SCWMemPoly_memNQ_polyT (by fun_prop) (by fun_prop)
  have : IsPolyT (Stepped.ofFun memFinW) := IsPolyT.ofFun SCWMemPoly_memFinW_polyT
  have hCore : IsPolyT memCore := by
    unfold memCore
    exact IsPolyT.bind
  have : IsPolyT (Stepped.mapIn memLow primeFromM) := IsPolyT.mapIn SCWMemPoly_memLow_polyT
  unfold memWM
  exact ⟨IsPolyT.bind⟩

end RingCSP.SpaceLogW
