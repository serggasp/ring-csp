module

public import RingCSP.TM.T03aMoves

@[expose] public section

namespace RingCSP.TM

open Cslib.Turing (BiTape StackTape)
open Algolean.Algorithms TMQuery

variable {tm : Turing.FinTM2} [∀ k, Fintype (tm.Γ k)]

/-- The tape list during the left sweep: cells `< j` old, cells `≥ j` already shifted. -/
private def T03cPop_cells (R : ℕ) (stk : ∀ k, List (tm.Γ k)) (k : tm.K) (j : ℕ) :
    List (Option (Sym tm)) :=
  some .mark :: (List.range R).map fun i => some (.cell (if i < j then (fun k' => (stk k')[i]?)
    else Function.update (fun k' => (stk k')[i]?) k ((stk k)[i + 1]?)))

omit [∀ k, Fintype (tm.Γ k)] in
private theorem T03cPop_cells_set (R : ℕ) (stk : ∀ k, List (tm.Γ k)) (k : tm.K) (j : ℕ)
    (_hj : j < R) :
    (T03cPop_cells R stk k (j + 1)).set (j + 1)
        (some (.cell (Function.update (fun k' => (stk k')[j]?) k ((stk k)[j + 1]?)))) =
      T03cPop_cells R stk k j := by
  unfold T03cPop_cells
  rw [List.set_cons_succ]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases hij : j = i
  · subst hij; simp
  · simp only [hij, ite_false]
    simp only [List.length_map, List.length_range] at h2
    by_cases hi : i < j
    · simp [hi, show i < j + 1 by omega]
    · simp [hi, show ¬ i < j + 1 by omega]

private theorem T03cPop_sweep (k : tm.K) {R : ℕ} {stk : ∀ k, List (tm.Γ k)} :
    ∀ j, j ≤ R → ∀ s : St tm, s.config.state = some (.carry k ((stk k)[j]?)) →
      s.config.BiTape = tapeAt (T03cPop_cells R stk k j) j → s.headPos = (j : ℤ) - 1 →
      Reaches tm (whileLoop (.not (symIs tm (some .mark))) (shiftStep tm k .Left)) s
        (fun _ => True) (tapeAt (T03cPop_cells R stk k 0) 0) (-1) j := by
  intro j
  induction j with
  | zero =>
    intro _ s _ htape hpos
    have hc : (TMCondition.not (symIs tm (some .mark))).eval s.config = false := by
      rw [eval_not, Bool.not_eq_false', eval_symIs, htape, tapeAt_head]
      simp [T03cPop_cells]
    have := Reaches.while_false (body := shiftStep tm k .Left) hc
    rw [htape, hpos] at this
    simpa using this.mono (fun _ _ => trivial) le_rfl
  | succ j ih =>
    intro hj s hlab htape hpos
    have hhead : s.config.BiTape.head = some (.cell fun k' => (stk k')[j]?) := by
      rw [htape, tapeAt_head]
      simp [T03cPop_cells, List.getD_eq_getElem?_getD, hj]
    have hc : (TMCondition.not (symIs tm (some .mark))).eval s.config = true := by
      rw [eval_not, Bool.not_eq_true', ← Bool.not_eq_true, eval_symIs, hhead]
      simp
    have h := Reaches.while_step hc (shiftStep_left_reaches k _ _ s hlab hhead)
      (fun s' hl ht hp => ih (by omega) s' hl (by
        rw [ht, htape, tapeAt_write _ _ _ (by simp [T03cPop_cells]; omega),
          T03cPop_cells_set R stk k j (by omega), tapeAt_moveLeft])
        (by rw [hp, hpos]; push_cast; ring))
    exact h.mono (fun _ _ => trivial) (by omega)

/-- `pop k` (tape part): track `k` is shifted left; the region keeps its length; exactly
`2R + 2` moves (stated as an upper bound). -/
theorem popProg_reaches (k : tm.K) {R : ℕ} {stk : ∀ k, List (tm.Γ k)}
    (hfit : Fits tm R stk) (s : St tm) (htape : s.config.BiTape = simTape tm R stk)
    (hpos : s.headPos = 0) :
    Reaches tm (popProg tm k) s (fun _ => True)
      (simTape tm R (Function.update stk k (stk k).tail)) 0 (2 * R + 2) := by
  have hstart : simCells tm R stk = T03cPop_cells R stk k R := by
    unfold simCells layout T03cPop_cells
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    simp [List.mem_range.mp hi]
  have hend : simTape tm R (Function.update stk k (stk k).tail) =
      tapeAt (T03cPop_cells R stk k 0) 1 := by
    unfold simTape simCells layout T03cPop_cells
    congr 2
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.not_lt_zero, ite_false]
    congr 2
    funext k'
    by_cases hk : k' = k
    · subst hk; simp [List.getElem?_tail]
    · simp [Function.update_of_ne hk]
  refine Reaches.mono (lab := fun _ => True) (t := R + (1 + (0 + (R + 1)))) ?_ (fun _ _ => trivial) (by omega)
  refine Reaches.seq (seekRight_reaches (simCells tm R stk) 1 R ?_ ?_ s
    (by rw [htape]; rfl)) ?_
  · intro j h1 h2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp [simCells, List.getD_eq_getElem?_getD, show i < R by omega]
  · simp [List.getD_eq_getElem?_getD]
  intro s1 hl1 ht1 hp1
  refine Reaches.seq (reaches_mv_left s1) ?_
  intro s2 hl2 ht2 hp2
  refine Reaches.seq (reaches_upd s2 (.carry k none)) ?_
  intro s3 hl3 ht3 hp3
  refine Reaches.seq (T03cPop_sweep k (stk := stk) R le_rfl s3 ?_ ?_ ?_) ?_
  · rw [hl3, List.getElem?_eq_none (hfit k)]; rfl
  · rw [ht3, ht2, ht1, add_comm 1 R, tapeAt_moveLeft, hstart]
  · rw [hp3, hp2, hp1, hpos]; ring
  intro s4 _ ht4 hp4
  have h := reaches_mv_right s4
  rw [ht4, hp4, tapeAt_moveRight, zero_add, ← hend, show (-1 : ℤ) + 1 = 0 by norm_num] at h
  exact h.mono (fun _ _ => trivial) le_rfl

end RingCSP.TM
