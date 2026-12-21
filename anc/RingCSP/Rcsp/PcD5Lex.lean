module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcD4PerpHM
public import RingCSP.Rcsp.PcD0Hall
public import RingCSP.Rcsp.PcN1Homog

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

/-- The number of parts `> j`. -/
private def pcD5Lex_cnt (s : Multiset ℕ) (j : ℕ) : ℕ := (s.filter (j < ·)).card

private lemma pcD5Lex_hall_zero_right (f : V) : hall f 0 = 0 := by simp [hall]

private lemma pcD5Lex_hM_filter (s : Multiset ℕ) : hM s = hM (s.filter (0 < ·)) := by
  conv_lhs => rw [← Multiset.filter_add_not (0 < ·) s]
  rw [hM, hM, Multiset.map_add, Multiset.prod_add]
  have : ((s.filter (fun x => ¬ 0 < x)).map hN).prod = 1 := by
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    have h1 := (Multiset.mem_filter.mp hy).2
    have : y = 0 := by omega
    subst this; exact hN_zero
  rw [this, mul_one]

private lemma pcD5Lex_key (s t : Multiset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) (a : ℕ) :
    hall (hM s) (eN a * eM t) =
      hall (eM t) (∑ S ∈ (Finset.univ : Finset (Fin s.toList.length)).powersetCard a,
        hM ((List.ofFn fun i : Fin s.toList.length =>
          if i ∈ S then s.toList[i] - 1 else s.toList[i] : List ℕ) : Multiset ℕ)) := by
  have hl := perp_eN_hM a s.toList (fun p hp => hs p (Multiset.mem_toList.mp hp))
  rw [Multiset.coe_toList] at hl
  rw [hall_symm, hall_mul_left, hl]

private lemma pcD5Lex_step_lt (s t : Multiset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) (a : ℕ)
    (h : Multiset.card s < a) : hall (hM s) (eN a * eM t) = 0 := by
  rw [pcD5Lex_key s t hs a, Finset.powersetCard_eq_empty.mpr (by simpa using h),
    Finset.sum_empty, pcD5Lex_hall_zero_right]

private lemma pcD5Lex_step_eq (s t : Multiset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) (a : ℕ)
    (h : Multiset.card s = a) :
    hall (hM s) (eN a * eM t) = hall (hM ((s.map (· - 1)).filter (0 < ·))) (eM t) := by
  rw [pcD5Lex_key s t hs a]
  have ha : a = (Finset.univ : Finset (Fin s.toList.length)).card := by simp [h]
  rw [ha, Finset.powersetCard_self, Finset.sum_singleton, hall_symm, ← pcD5Lex_hM_filter]
  congr 2
  simp only [Finset.mem_univ, ite_true]
  conv_rhs => rw [← Multiset.coe_toList s]
  rw [Multiset.map_coe]
  congr 1
  apply List.ext_getElem <;> simp

private lemma pcD5Lex_cnt_shift (s : Multiset ℕ) (j : ℕ) :
    pcD5Lex_cnt ((s.map (· - 1)).filter (0 < ·)) j = pcD5Lex_cnt s (j + 1) := by
  unfold pcD5Lex_cnt
  rw [Multiset.filter_filter, Multiset.filter_map, Multiset.card_map]
  congr 1
  apply Multiset.filter_congr
  intro x _
  simp only [Function.comp]
  omega

private lemma pcD5Lex_cnt_zero (s : Multiset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) :
    pcD5Lex_cnt s 0 = Multiset.card s := by
  unfold pcD5Lex_cnt
  congr 1
  exact Multiset.filter_eq_self.mpr (fun p hp => (hs p hp : 0 < p))

private lemma pcD5Lex_list_shift (s : Multiset ℕ) (M : ℕ) (hs : ∀ p ∈ s, 1 ≤ p) :
    (List.range (M + 1)).map (pcD5Lex_cnt s) =
      Multiset.card s :: (List.range M).map (pcD5Lex_cnt ((s.map (· - 1)).filter (0 < ·))) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, pcD5Lex_cnt_zero s hs]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Function.comp, pcD5Lex_cnt_shift]

private lemma pcD5Lex_pos' (s : Multiset ℕ) : ∀ p ∈ (s.map (· - 1)).filter (0 < ·), 1 ≤ p :=
  fun _ hp => (Multiset.mem_filter.mp hp).2

private lemma pcD5Lex_card_lt (s : Multiset ℕ) (hs : ∀ p ∈ s, 1 ≤ p)
    (hc : ∀ j, j < 0 ↔ 0 < pcD5Lex_cnt s j) : Multiset.card s = 0 := by
  have := (hc 0).not.mp (lt_irrefl 0)
  rw [pcD5Lex_cnt_zero s hs] at this
  omega

private theorem pcD5Lex_B (M : ℕ) : ∀ s : Multiset ℕ, (∀ p ∈ s, 1 ≤ p) →
    (∀ j, j < M ↔ 0 < pcD5Lex_cnt s j) →
    hall (hM s) (eM ↑((List.range M).map (pcD5Lex_cnt s))) = 1 := by
  induction M with
  | zero =>
    intro s hs hc
    have hs0 : s = 0 := Multiset.card_eq_zero.mp (pcD5Lex_card_lt s hs hc)
    subst hs0
    simp [hM, eM, hall]
  | succ M ih =>
    intro s hs hc
    rw [pcD5Lex_list_shift s M hs, ← Multiset.cons_coe, eM, Multiset.map_cons, Multiset.prod_cons,
      ← eM, pcD5Lex_step_eq s _ hs _ rfl]
    apply ih _ (pcD5Lex_pos' s)
    intro j
    rw [pcD5Lex_cnt_shift, ← hc (j + 1)]
    omega

private theorem pcD5Lex_A (ν : List ℕ) (hν : ∀ p ∈ ν, 1 ≤ p) : ∀ (M : ℕ) (s : Multiset ℕ),
    (∀ p ∈ s, 1 ≤ p) → (∀ j, j < M ↔ 0 < pcD5Lex_cnt s j) →
    hall (hM s) (eM ↑ν) ≠ 0 →
      @LE.le (List ℕ) List.instLE ν ((List.range M).map (pcD5Lex_cnt s)) := by
  induction ν with
  | nil => intros; exact List.nil_le _
  | cons a ν ih =>
    intro M s hs hc hne
    rw [← Multiset.cons_coe, eM, Multiset.map_cons, Multiset.prod_cons, ← eM] at hne
    rcases Nat.lt_or_ge (Multiset.card s) a with hlt | hge
    · exact absurd (pcD5Lex_step_lt s _ hs a hlt) hne
    have ha : 1 ≤ a := hν a (by simp)
    cases M with
    | zero =>
      have := pcD5Lex_card_lt s hs hc
      omega
    | succ M =>
      rw [pcD5Lex_list_shift s M hs, List.cons_le_cons_iff]
      rcases Nat.lt_or_ge a (Multiset.card s) with h2 | h2
      · exact Or.inl h2
      · have heq : Multiset.card s = a := by omega
        refine Or.inr ⟨heq.symm, ?_⟩
        rw [pcD5Lex_step_eq s _ hs a heq] at hne
        refine ih (fun p hp => hν p (by simp [hp])) M _ (pcD5Lex_pos' s) ?_ hne
        intro j
        rw [pcD5Lex_cnt_shift, ← hc (j + 1)]
        omega

private lemma pcD5Lex_le_core (l l' : List ℕ) (h : @LE.le (List ℕ) List.instLE l l') :
    l ≤ l' := not_lt.mp h

private lemma pcD5Lex_len_filter_range (n c : ℕ) :
    ((List.range n).filter (fun i => decide (i < c))).length = min n c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n < c <;> simp [h] <;> omega

private lemma pcD5Lex_conj {E : ℕ} (μ : Nat.Partition E) : ∃ M : ℕ,
    (∀ j, j < M ↔ 0 < pcD5Lex_cnt μ.parts j) ∧
    μ.conjugate.parts = ↑((List.range M).map (pcD5Lex_cnt μ.parts)) ∧
    psort μ.conjugate = (List.range M).map (pcD5Lex_cnt μ.parts) := by
  have hparts : μ.parts = ↑(YoungDiagram.ofPartition μ).rowLens := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  have hmem : ∀ i j, j < (YoungDiagram.ofPartition μ).rowLen i ↔
      i < (YoungDiagram.ofPartition μ).colLen j := fun i j =>
    YoungDiagram.mem_iff_lt_rowLen.symm.trans YoungDiagram.mem_iff_lt_colLen
  have hcnt : ∀ j, pcD5Lex_cnt μ.parts j = (YoungDiagram.ofPartition μ).colLen j := by
    intro j
    rw [hparts, pcD5Lex_cnt, Multiset.filter_coe, Multiset.coe_card, YoungDiagram.rowLens,
      List.filter_map, List.length_map]
    rw [List.filter_congr (q := fun i => decide (i < (YoungDiagram.ofPartition μ).colLen j))
      (fun i _ => by simp [hmem])]
    rw [pcD5Lex_len_filter_range]
    exact min_eq_right ((YoungDiagram.ofPartition μ).colLen_anti 0 j (Nat.zero_le _))
  have hT : psort μ.conjugate = (YoungDiagram.ofPartition μ).transpose.rowLens := by
    unfold psort Nat.Partition.conjugate
    rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts, YoungDiagram.ofPartition_toPartition]
  have hTl : (YoungDiagram.ofPartition μ).transpose.rowLens =
      (List.range ((YoungDiagram.ofPartition μ).rowLen 0)).map (pcD5Lex_cnt μ.parts) := by
    simp only [YoungDiagram.rowLens, YoungDiagram.colLen_transpose]
    congr 1
    funext j
    rw [YoungDiagram.rowLen_transpose]
    exact (hcnt j).symm
  refine ⟨(YoungDiagram.ofPartition μ).rowLen 0, fun j => by rw [hcnt, hmem], ?_, ?_⟩
  · rw [← hTl]
    rfl
  · rw [hT, hTl]

theorem gram_conj (E : ℕ) (μ : Nat.Partition E) : gram E μ μ.conjugate = 1 := by
  obtain ⟨M, hc, hparts, -⟩ := pcD5Lex_conj μ
  unfold gram hP eP
  rw [hparts]
  exact pcD5Lex_B M μ.parts (fun p hp => μ.parts_pos hp) hc

theorem gram_lex (E : ℕ) (μ ν : Nat.Partition E) (h : gram E μ ν ≠ 0) :
    psort ν ≤ psort μ.conjugate := by
  obtain ⟨M, hc, -, hps⟩ := pcD5Lex_conj μ
  rw [hps]
  have hν : ν.parts = ↑(psort ν) := (Multiset.sort_eq _ _).symm
  unfold gram hP eP at h
  rw [hν] at h
  exact pcD5Lex_le_core _ _ <| pcD5Lex_A (psort ν) (fun p hp => ν.parts_pos ((Multiset.mem_sort _).mp hp)) M μ.parts
    (fun p hp => μ.parts_pos hp) hc h

end RingCSP.Rcsp.Pc
