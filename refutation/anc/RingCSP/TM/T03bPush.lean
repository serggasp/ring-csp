module

public import RingCSP.TM.T03aMoves

@[expose] public section

namespace RingCSP.TM

open Cslib.Turing (BiTape StackTape)
open Algolean.Algorithms TMQuery

variable {tm : Turing.FinTM2} [∀ k, Fintype (tm.Γ k)]

/-- Old cell `i` of the region. -/
private def T03bPush_O (stk : ∀ k, List (tm.Γ k)) (i : ℕ) : Cell tm := fun k' => (stk k')[i]?

/-- New cell `i` of the region after the push. -/
private def T03bPush_N (k : tm.K) (a : tm.Γ k) (stk : ∀ k, List (tm.Γ k)) (i : ℕ) : Cell tm :=
  Function.update (T03bPush_O stk i) k ((a :: stk k)[i]?)

/-- The tape list during the sweep: cells `< j` already shifted. -/
private def T03bPush_W (k : tm.K) (a : tm.Γ k) (R : ℕ) (stk : ∀ k, List (tm.Γ k)) (j : ℕ) :
    List (Option (Sym tm)) :=
  some .mark :: (List.range R).map fun i =>
    some (Sym.cell (if i < j then T03bPush_N k a stk i else T03bPush_O stk i))

omit [∀ k, Fintype (tm.Γ k)] in
private theorem T03bPush_W_length (k : tm.K) (a : tm.Γ k) (R : ℕ) (stk : ∀ k, List (tm.Γ k))
    (j : ℕ) : (T03bPush_W k a R stk j).length = R + 1 := by
  simp [T03bPush_W]

omit [∀ k, Fintype (tm.Γ k)] in
private theorem T03bPush_N_eq (k : tm.K) (a : tm.Γ k) (stk : ∀ k, List (tm.Γ k)) (i : ℕ) :
    T03bPush_N k a stk i = fun k' => (Function.update stk k (a :: stk k) k')[i]? := by
  funext k'
  by_cases h : k' = k
  · subst h; simp [T03bPush_N]
  · simp [T03bPush_N, T03bPush_O, Function.update_of_ne h]

omit [∀ k, Fintype (tm.Γ k)] in
private theorem T03bPush_W_zero (k : tm.K) (a : tm.Γ k) (R : ℕ) (stk : ∀ k, List (tm.Γ k)) :
    T03bPush_W k a R stk 0 = simCells tm R stk := by
  simp only [T03bPush_W, simCells, layout, List.map_map]
  simp
  intro _ _; rfl

omit [∀ k, Fintype (tm.Γ k)] in
private theorem T03bPush_W_step (k : tm.K) (a : tm.Γ k) (R : ℕ) (stk : ∀ k, List (tm.Γ k))
    (j : ℕ) (_hj : j < R) :
    (T03bPush_W k a R stk j).set (1 + j)
      (some (.cell (Function.update (T03bPush_O stk j) k ((a :: stk k)[j]?)))) =
      T03bPush_W k a R stk (j + 1) := by
  rw [Nat.add_comm 1 j]
  simp only [T03bPush_W, List.set_cons_succ, List.cons.injEq, true_and]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases hij : j = i
  · subst hij; simp [T03bPush_N]
  · have h3 : i < j + 1 ↔ i < j := by omega
    simp [hij, h3]

private theorem T03bPush_sweep (k : tm.K) (a : tm.Γ k) (R : ℕ) (stk : ∀ k, List (tm.Γ k)) :
    ∀ n j, j + n = R → ∀ s : St tm,
      s.config.state = some (.carry k ((a :: stk k)[j]?)) →
      s.config.BiTape = tapeAt (T03bPush_W k a R stk j) (1 + j) → s.headPos = j →
      Reaches tm (whileLoop (.not (symIs tm none)) (shiftStep tm k .Right)) s
        (· = some (.carry k ((a :: stk k)[R]?))) (tapeAt (T03bPush_W k a R stk R) (1 + R))
        R n := by
  intro n
  induction n with
  | zero =>
    intro j hj s hlab htape hpos
    simp only [Nat.add_zero] at hj
    subst hj
    have hc : (TMCondition.not (symIs tm none)).eval s.config = false := by
      rw [eval_not]
      have : (symIs tm none).eval s.config = true := by
        rw [eval_symIs, htape, tapeAt_head]
        simp [List.getD_eq_getElem?_getD, T03bPush_W_length]
      simp [this]
    have h := Reaches.while_false (body := shiftStep tm k .Right) hc
    rw [htape, hpos] at h
    exact Reaches.mono h (fun q hq => hq.trans hlab) le_rfl
  | succ n ih =>
    intro j hj s hlab htape hpos
    have hjR : j < R := by omega
    have hhead : s.config.BiTape.head = some (.cell (T03bPush_O stk j)) := by
      rw [htape, tapeAt_head, Nat.add_comm 1 j]
      simp [T03bPush_W, List.getD_eq_getElem?_getD, hjR]
    have hc : (TMCondition.not (symIs tm none)).eval s.config = true := by
      rw [eval_not]
      have : (symIs tm none).eval s.config = false := by
        rw [Bool.eq_false_iff]
        intro h'
        rw [eval_symIs, hhead] at h'
        cases h'
      simp [this]
    have h := Reaches.while_step hc (shiftStep_right_reaches k _ _ s hlab hhead)
      (fun s' hl ht hp => by
        refine ih (j + 1) (by omega) s' ?_ ?_ ?_
        · rw [hl]; simp [T03bPush_O]; rfl
        · rw [ht, htape, tapeAt_write _ _ _ (by rw [T03bPush_W_length]; omega),
            tapeAt_moveRight, T03bPush_W_step k a R stk j hjR]
          congr 1
        · rw [hp, hpos]; push_cast; ring)
    exact Reaches.mono h (fun _ hq => hq) (by omega)

omit [∀ k, Fintype (tm.Γ k)] in
private theorem T03bPush_W_R (k : tm.K) (a : tm.Γ k) (R : ℕ) (stk : ∀ k, List (tm.Γ k)) :
    T03bPush_W k a R stk R = simCells tm R (Function.update stk k (a :: stk k)) := by
  simp only [T03bPush_W, simCells, layout, List.map_map, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp [hi, T03bPush_N_eq]

omit [∀ k, Fintype (tm.Γ k)] in
private theorem T03bPush_simCells_succ (R : ℕ) (stk : ∀ k, List (tm.Γ k)) :
    simCells tm (R + 1) stk = simCells tm R stk ++ [some (.cell fun k' => (stk k')[R]?)] := by
  simp [simCells, layout, List.range_succ]

private theorem T03bPush_flush (k : tm.K) (a : tm.Γ k) (R : ℕ) (stk : ∀ k, List (tm.Γ k))
    (hfit : Fits tm R stk) (s : St tm) (hlab : s.config.state = some (.carry k ((a :: stk k)[R]?)))
    (htape : s.config.BiTape = tapeAt (T03bPush_W k a R stk R) (1 + R)) (hpos : s.headPos = R) :
    Reaches tm (flushCarry tm k) s (fun _ => True)
      (tapeAt (simCells tm (max R ((stk k).length + 1)) (Function.update stk k (a :: stk k)))
        (1 + R)) R 0 := by
  have hL := hfit k
  apply Reaches.select (allOpt tm k) _ _ ((a :: stk k)[R]?) (by simp [allOpt])
  · intro c
    rw [eval_labelIs, hlab]
    constructor
    · intro h; cases h; rfl
    · rintro rfl; rfl
  rcases hc : (a :: stk k)[R]? with _ | g <;> dsimp only
  · have hm : max R ((stk k).length + 1) = R := by
      rw [List.getElem?_eq_none_iff] at hc
      simp at hc
      omega
    have h := reaches_pure s
    rw [htape, hpos, T03bPush_W_R] at h
    rw [hm]
    exact Reaches.mono h (fun _ _ => trivial) le_rfl
  · have hm : max R ((stk k).length + 1) = R + 1 := by
      have := (List.getElem?_eq_some_iff.mp hc).1
      simp at this
      omega
    have h := reaches_wr s (some (.cell (Function.update (emptyCell tm) k (some g))))
    rw [htape, hpos, ← tapeAt_append_none,
      tapeAt_write _ _ _ (by simp [T03bPush_W_length]; omega)] at h
    have hl : (T03bPush_W k a R stk R ++ [none]).set (1 + R)
        (some (.cell (Function.update (emptyCell tm) k (some g)))) =
        T03bPush_W k a R stk R ++
          [some (.cell fun k' => (Function.update stk k (a :: stk k) k')[R]?)] := by
      rw [List.set_append_right _ _ (by rw [T03bPush_W_length]; omega), T03bPush_W_length,
        show 1 + R - (R + 1) = 0 by omega]
      simp only [List.set_cons_zero, List.append_cancel_left_eq, List.cons.injEq,
        Option.some.injEq, Sym.cell.injEq, and_true]
      funext k'
      by_cases hk : k' = k
      · subst hk; simp [hc]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
        simp only [emptyCell]
        rw [eq_comm, List.getElem?_eq_none_iff]
        exact hfit k'
    rw [hl, T03bPush_W_R, ← T03bPush_simCells_succ, ← hm] at h
    exact Reaches.mono h (fun _ _ => trivial) le_rfl

/-- `push k a`: track `k` is shifted right with `a` on top; the region grows by at most one
cell; exactly `2R + 2` moves (stated as an upper bound). -/
theorem pushProg_reaches (k : tm.K) (a : tm.Γ k) {R : ℕ} {stk : ∀ k, List (tm.Γ k)}
    (hfit : Fits tm R stk) (s : St tm) (htape : s.config.BiTape = simTape tm R stk)
    (hpos : s.headPos = 0) :
    Reaches tm (pushProg tm k a) s (fun _ => True)
      (simTape tm (max R ((stk k).length + 1)) (Function.update stk k (a :: stk k))) 0
      (2 * R + 2) := by
  have h := Reaches.seq (reaches_upd s (.carry k (some a))) fun s1 hl1 ht1 hp1 =>
    Reaches.seq (T03bPush_sweep k a R stk R 0 (by omega) s1 (by rw [hl1]; rfl)
      (by rw [ht1, htape, T03bPush_W_zero]; rfl) (by rw [hp1, hpos]; rfl))
    fun s2 hl2 ht2 hp2 =>
      Reaches.seq (T03bPush_flush k a R stk hfit s2 hl2 ht2 hp2) fun s3 _ ht3 hp3 => by
        have h := returnLeft_reaches _ (1 + R) (by simp [simCells]) ?_ s3 ht3
        · rw [hp3, show (R : ℤ) - ((1 + R : ℕ) : ℤ) + 1 = 0 by push_cast; ring] at h
          exact Reaches.mono h (fun _ _ => trivial) (le_refl _)
        · intro j hj1 _
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          simp only [simCells, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
            List.getElem?_map]
          rcases (layout tm _ _)[j']? with _ | x <;> simp
  exact Reaches.mono h (fun _ _ => trivial) (by omega)

end RingCSP.TM
