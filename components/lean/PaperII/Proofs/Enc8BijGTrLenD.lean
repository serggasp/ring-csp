import PaperII.Proofs.Enc8BijGTrLenC

/-! `enc:bijection` (Part G): **the instruction lists of the canonical cores carry every base
instruction at most twice.** At a task `v` and side `s`, the first-segment lists `L^s_j(v)` and the
junction list `L^s_jn(v)` are disjoint parts (by level) of the base instructions `cBase(v, s)`; the
second-segment lists `L'^s_j(v)` are disjoint parts of `cJ(v, s)`, which collects the junction
parts of the tasks whose junction is `v`, each task having one junction. The base instructions of
side `s` at the tasks are those of side `s` of the transcripts, each position having one base per
side. Hence the lists total at most twice the instruction words of the term, at most `2I_max`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}

/-- **Disjoint filters of an instruction list together take at most its word.** -/
lemma sum_filter_word {ι : Type*} [Fintype ι] (P : ι → InsC → Bool)
    (hP : ∀ ins, (univ.filter fun k => P k ins = true).card ≤ 1) (l : List InsC) :
    ∑ k, (insListWord (l.filter (P k))).length ≤ (insListWord l).length := by
  induction l with
  | nil => simp [insListWord]
  | cons a l ih =>
    have e : ∀ k, (insListWord ((a :: l).filter (P k))).length =
        (if P k a = true then (insWord a).length else 0) + (insListWord (l.filter (P k))).length := by
      intro k
      by_cases h : P k a = true
      · simp [List.filter_cons, h, insListWord]
      · simp [List.filter_cons, h, insListWord]
    simp only [e, sum_add_distrib]
    have h2 : ∑ k, (if P k a = true then (insWord a).length else 0) ≤ (insWord a).length := by
      rw [← sum_filter, sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ (hP a)).trans (by simp)
    simp only [insListWord, List.flatMap_cons, List.length_append] at ih ⊢
    omega

variable (hb : b ∈ extBranches (keyData x C) (params x)) (r : ORec (keyData x C) (params x))
  (pv : Fin (M0 (params x) b) → PosV x C)

include hb in
/-- At a task and side: the first-segment and junction lists take at most the base word. -/
lemma lf_ljn_le (v : Fin (keyData x C).n) (s : Side) :
    ∑ j : Fin (params x).hbar, ((coreC b hb r pv v).lf s j).toL.length + ((coreC b hb r pv v).ljn s).toL.length ≤
      (insListWord (cBase b pv v s)).length := by
  let P : Option (Fin (params x).hbar) → InsC → Bool := fun k ins => match k with
    | none => decide ((params x).hbar < ins.1.lvl)
    | some j => decide (ins.1.lvl = (j : ℕ) + 1)
  have hP : ∀ ins, (univ.filter fun k => P k ins = true).card ≤ 1 := by
    intro ins
    refine card_le_one.2 fun k hk k' hk' => ?_
    simp only [mem_filter, mem_univ, true_and] at hk hk'
    rcases k with _ | j <;> rcases k' with _ | j' <;> simp only [P, decide_eq_true_eq] at hk hk'
    · rfl
    · have := j'.2; omega
    · have := j.2; omega
    · exact congrArg some (Fin.ext (by omega))
  have h := sum_filter_word P hP (cBase b pv v s)
  rw [Fintype.sum_option] at h
  have e1 : ((coreC b hb r pv v).ljn s).toL = insListWord ((cBase b pv v s).filter (P none)) :=
    toBW_toL _ (cBase_filter_len hb pv v s _)
  have e2 : ∀ j, ((coreC b hb r pv v).lf s j).toL = insListWord ((cBase b pv v s).filter (P (some j))) :=
    fun j => toBW_toL _ (cBase_filter_len hb pv v s _)
  simp only [e1, e2]
  omega

/-- At a task and side: the second-segment lists take at most `cJ`. -/
lemma ls_le (v : Fin (keyData x C).n) (s : Side) :
    ∑ j : Fin ((params x).h - (params x).hbar), ((coreC b hb r pv v).ls s j).toL.length ≤
      (insListWord (cJ b hb r pv v s)).length := by
  let P : Fin ((params x).h - (params x).hbar) → InsC → Bool := fun k ins =>
    decide (ins.1.lvl = (params x).hbar + 1 + (k : ℕ))
  have hP : ∀ ins, (univ.filter fun k => P k ins = true).card ≤ 1 := by
    intro ins
    refine card_le_one.2 fun k hk k' hk' => ?_
    simp only [mem_filter, mem_univ, true_and, P, decide_eq_true_eq] at hk hk'
    exact Fin.ext (by omega)
  have e : ∀ j, ((coreC b hb r pv v).ls s j).toL = insListWord ((cJ b hb r pv v s).filter (P j)) :=
    fun j => toBW_toL _ ((word_filter_le _ _).trans (cJ_len hb r pv v s))
  simp only [e]
  exact sum_filter_word P hP _

/-- The junction part of the base instructions of a task. -/
def jPart (w : Fin (keyData x C).n) (s : Side) : ℕ :=
  (insListWord ((cBase b pv w s).filter fun ins => (params x).hbar < ins.1.lvl)).length

/-- **The words `cJ` total at most the junction parts** (each task has one junction). -/
lemma sum_cJ_le (s : Side) :
    ∑ v, (insListWord (cJ b hb r pv v s)).length ≤ ∑ w, jPart pv w s := by
  let c : Fin (keyData x C).n → Fin (keyData x C).n → ℕ := fun v w =>
    if jtgt (coreP b hb r pv w) w s = some v then jPart pv w s else 0
  have hv : ∀ v, (insListWord (cJ b hb r pv v s)).length ≤ ∑ w, c v w := by
    intro v
    unfold cJ
    rw [insListWord_append, List.length_append, word_flatMap, ← Fin.sum_univ_def]
    rw [← add_sum_erase _ (c v) (mem_univ v)]
    rw [← add_sum_erase _ _ (mem_univ v)]
    have h0 : (insListWord (if (1 ≤ (params x).hbar ∧ v ∈ ball (params x) b (4 ^ (params x).hbar) v) ∧ v ≠ v then
        (if jtgt (coreP b hb r pv v) v s = some v then
          (cBase b pv v s).filter (fun ins => (params x).hbar < ins.1.lvl) else []) else [])).length = 0 := by
      simp [insListWord]
    rw [h0, zero_add]
    refine Nat.add_le_add ?_ ?_
    · simp only [c]
      split_ifs
      · exact le_refl _
      · simp [insListWord]
    · refine sum_le_sum fun w _ => ?_
      simp only [c]
      split_ifs <;> simp [insListWord, jPart]
  refine (sum_le_sum fun v _ => hv v).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun w _ => ?_
  simp only [c]
  rcases jtgt (coreP b hb r pv w) w s with _ | v0
  · simp
  · simp

/-- The base instructions of side `s` of a position value. -/
def hPart (pvq : PosV x C) (s : Side) : ℕ :=
  (insListWord ((pvq.2.map fun pc => (insOf (x := x) (C := C) pc.1).filter fun ins => ins.1.side = s).getD [])).length

/-- **The base words total the instruction words of the positions** (one base per side). -/
lemma sum_cBase (s : Side) : ∑ v, (insListWord (cBase b pv v s)).length = ∑ q, hPart (pv q) s := by
  have hv : ∀ v, (insListWord (cBase b pv v s)).length =
      ∑ q, if baseTask (posOf b q) s = v then hPart (pv q) s else 0 := by
    intro v
    unfold cBase
    rw [word_flatMap, ← Fin.sum_univ_def]
    refine sum_congr rfl fun q _ => ?_
    split_ifs <;> simp [hPart, insListWord]
  simp only [hv]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_ite_eq]
  simp

lemma sum_hPart (pvq : PosV x C) : ∑ s : Side, hPart pvq s = baseW pvq := by
  rw [univ_side, sum_pair (by simp)]
  unfold hPart baseW
  rcases pvq with ⟨m, _ | pc⟩
  · simp [insListWord]
  · simpa using word_sides (insOf (x := x) (C := C) pc.1)

/-- **The instruction lists of the canonical cores total at most twice the instruction words of
the positions.** -/
theorem lists_le :
    (∑ s : Side, ∑ j : Fin (params x).hbar, ∑ v, ((coreC b hb r pv v).lf s j).toL.length) +
      (∑ s : Side, ∑ j : Fin ((params x).h - (params x).hbar), ∑ v, ((coreC b hb r pv v).ls s j).toL.length) +
      (∑ s : Side, ∑ v, ((coreC b hb r pv v).ljn s).toL.length) ≤ 2 * ∑ q, baseW (pv q) := by
  have h1 : ∀ s : Side, ∑ j : Fin (params x).hbar, ∑ v, ((coreC b hb r pv v).lf s j).toL.length +
      ∑ v, ((coreC b hb r pv v).ljn s).toL.length ≤ ∑ q, hPart (pv q) s := by
    intro s
    rw [sum_comm, ← sum_add_distrib, ← sum_cBase pv s]
    exact sum_le_sum fun v _ => lf_ljn_le hb r pv v s
  have h2 : ∀ s : Side, ∑ j : Fin ((params x).h - (params x).hbar), ∑ v,
      ((coreC b hb r pv v).ls s j).toL.length ≤ ∑ q, hPart (pv q) s := by
    intro s
    rw [sum_comm]
    refine (sum_le_sum fun v _ => ls_le hb r pv v s).trans ((sum_cJ_le hb r pv s).trans ?_)
    rw [← sum_cBase pv s]
    exact sum_le_sum fun w _ => word_filter_le _ _
  have e : ∑ q, baseW (pv q) = ∑ s : Side, ∑ q, hPart (pv q) s := by
    rw [sum_comm]; exact sum_congr rfl fun q _ => (sum_hPart (pv q)).symm
  rw [e, univ_side, sum_pair (by simp), sum_pair (by simp), sum_pair (by simp), sum_pair (by simp)]
  have := h1 .tl; have := h1 .hd; have := h2 .tl; have := h2 .hd
  omega

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.lists_le
