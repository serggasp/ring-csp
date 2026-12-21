module

public import RingCSP.TM.T02aTapeView
public import RingCSP.TM.T02bLayout
public import RingCSP.TM.T02cReaches

@[expose] public section

namespace RingCSP.TM

open Cslib.Turing (BiTape StackTape)
open Algolean.Algorithms TMQuery

variable {tm : Turing.FinTM2} [∀ k, Fintype (tm.Γ k)]

/-- A test of `symIs x` fails on a head reading something else. -/
private theorem t03a_not_true (x : Option (Sym tm)) (cfg : (labelTM tm).Cfg)
    (h : cfg.BiTape.head ≠ x) : (TMCondition.not (symIs tm x)).eval cfg = true := by
  rw [eval_not]
  cases hb : (symIs tm x).eval cfg with
  | false => rfl
  | true => exact absurd ((eval_symIs x cfg).1 hb) h

private theorem t03a_not_false (x : Option (Sym tm)) (cfg : (labelTM tm).Cfg)
    (h : cfg.BiTape.head = x) : (TMCondition.not (symIs tm x)).eval cfg = false := by
  rw [eval_not, (eval_symIs x cfg).2 h]
  rfl

/-- Scanning right over `m` nonblank cells to the blank at index `i + m`. -/
theorem seekRight_reaches (w : List (Option (Sym tm))) (i m : ℕ)
    (hocc : ∀ j, i ≤ j → j < i + m → w.getD j none ≠ none) (hend : w.getD (i + m) none = none)
    (s : St tm) (htape : s.config.BiTape = tapeAt w i) :
    Reaches tm (whileLoop (.not (symIs tm none)) (mv tm .Right)) s (· = s.config.state)
      (tapeAt w (i + m)) (s.headPos + m) m := by
  induction m generalizing i s with
  | zero =>
    have hc : s.config.BiTape.head = none := by
      rw [htape, tapeAt_head]; simpa using hend
    have key := Reaches.while_false (tm := tm) (body := mv tm .Right) (s := s)
      (t03a_not_false none s.config hc)
    rw [Nat.add_zero, Nat.cast_zero, add_zero, ← htape]
    exact key
  | succ m ih =>
    have hne : s.config.BiTape.head ≠ none := by
      rw [htape, tapeAt_head]; exact hocc i le_rfl (by omega)
    have hc := t03a_not_true none s.config hne
    have hstep := reaches_mv_right s
    have hend' : w.getD (i + 1 + m) none = none := by
      rw [show i + 1 + m = i + (m + 1) by omega]; exact hend
    refine Reaches.mono (t := 1 + m) (Reaches.while_step (t₂ := m)
      (pos₂ := s.headPos + ((m + 1 : ℕ) : ℤ)) (T₂ := tapeAt w (i + (m + 1)))
      hc hstep ?_) (fun q hq => hq) (by omega)
    intro s' h1 h2 h3
    have hT : s'.config.BiTape = tapeAt w (i + 1) := by
      rw [h2, htape, tapeAt_moveRight]
    have := ih (i := i + 1) (s := s') (hocc := fun j hj1 hj2 => hocc j (by omega) (by omega)) (hend := hend') (htape := hT)
    have e1 : i + 1 + m = i + (m + 1) := by omega
    have e2 : s'.headPos + (m : ℤ) = s.headPos + ((m + 1 : ℕ) : ℤ) := by
      rw [h3]; push_cast; ring
    rw [e1, e2] at this
    exact Reaches.mono this (fun q hq => hq.trans h1) le_rfl

/-- Moving left over the nonblank cells `1, …, i` to the marker at index 0. -/
private theorem t03a_returnLeft_loop (w : List (Option (Sym tm)))
    (h0 : w.getD 0 none = some .mark) :
    ∀ (i : ℕ) (s : St tm), (∀ j, 1 ≤ j → j ≤ i → w.getD j none ≠ some .mark) →
      s.config.BiTape = tapeAt w i →
      Reaches tm (whileLoop (.not (symIs tm (some .mark))) (mv tm .Left)) s
        (· = s.config.state) (tapeAt w 0) (s.headPos - i) i := by
  intro i
  induction i with
  | zero =>
    intro s _ htape
    have hc : s.config.BiTape.head = some .mark := by
      rw [htape, tapeAt_head, h0]
    have key := Reaches.while_false (tm := tm) (body := mv tm .Left) (s := s)
      (t03a_not_false (some .mark) s.config hc)
    rw [Nat.cast_zero, sub_zero, ← htape]
    exact key
  | succ i ih =>
    intro s hno htape
    have hne : s.config.BiTape.head ≠ some .mark := by
      rw [htape, tapeAt_head]; exact hno (i + 1) (by omega) le_rfl
    have hc := t03a_not_true (some .mark) s.config hne
    have hstep := reaches_mv_left s
    refine Reaches.mono (t := 1 + i) (Reaches.while_step (t₂ := i)
      (pos₂ := s.headPos - ((i + 1 : ℕ) : ℤ)) (T₂ := tapeAt w 0)
      hc hstep ?_) (fun q hq => hq) (by omega)
    intro s' h1 h2 h3
    have hT : s'.config.BiTape = tapeAt w i := by
      rw [h2, htape, tapeAt_moveLeft]
    have := ih (s := s') (fun j hj1 hj2 => hno j hj1 (by omega)) hT
    have e : s'.headPos - (i : ℤ) = s.headPos - ((i + 1 : ℕ) : ℤ) := by
      rw [h3]; push_cast; ring
    rw [e] at this
    exact Reaches.mono this (fun q hq => hq.trans h1) le_rfl

/-- `returnLeft` from index `i`: move left to the marker at index 0 (no marker on indices
`1, …, i`), then one step right, to index 1. `i + 1` moves. -/
theorem returnLeft_reaches (w : List (Option (Sym tm))) (i : ℕ)
    (h0 : w.getD 0 none = some .mark) (hno : ∀ j, 1 ≤ j → j ≤ i → w.getD j none ≠ some .mark)
    (s : St tm) (htape : s.config.BiTape = tapeAt w i) :
    Reaches tm (returnLeft tm) s (· = s.config.state) (tapeAt w 1) (s.headPos - i + 1)
      (i + 1) := by
  unfold returnLeft
  refine Reaches.seq (t₁ := i) (T₁ := tapeAt w 0) (pos₁ := s.headPos - i)
    (t03a_returnLeft_loop w h0 i s hno htape) ?_
  intro s' h1 h2 h3
  have := reaches_mv_right s'
  rw [h2, tapeAt_moveRight, zero_add, h3] at this
  exact Reaches.mono this (fun q hq => hq.trans h1) le_rfl

/-- One right shift step: label `carry k c`, head on `cell x`. -/
theorem shiftStep_right_reaches (k : tm.K) (c : Option (tm.Γ k)) (x : Cell tm) (s : St tm)
    (hlab : s.config.state = some (.carry k c)) (hhead : s.config.BiTape.head = some (.cell x)) :
    Reaches tm (shiftStep tm k .Right) s (· = some (.carry k (x k)))
      (s.config.BiTape.write (some (.cell (Function.update x k c)))).moveRight
      (s.headPos + 1) 1 := by
  unfold shiftStep
  refine Reaches.select (allOpt tm k) (fun c => labelIs tm (.carry k c)) _ c ?_ ?_ ?_
  · simp [allOpt]
  · intro a
    show (labelIs tm (.carry k a)).eval s.config = true ↔ a = c
    rw [eval_labelIs, hlab]
    show some (Label.carry k c : Label tm) = some (Label.carry k a) ↔ a = c
    simp only [Option.some.injEq, Label.carry.injEq, heq_eq_eq, true_and]
    exact eq_comm
  refine Reaches.select (allCells tm) (fun x' => symIs tm (some (.cell x'))) _ x ?_ ?_ ?_
  · simp [allCells]
  · intro x'
    show (symIs tm (some (.cell x'))).eval s.config = true ↔ x' = x
    rw [eval_symIs, hhead]
    simp [Sym.cell.injEq, eq_comm]
  refine Reaches.mono (t := 0 + (0 + 1)) (Reaches.seq (reaches_wr s _) ?_) (fun q hq => hq) (by norm_num)
  intro s' h1 h2 h3
  refine Reaches.seq (reaches_upd s' (.carry k (x k))) ?_
  intro s'' h4 h5 h6
  have := reaches_mv_right s''
  have hT : s''.config.BiTape = s.config.BiTape.write (some (.cell (Function.update x k c))) := by
    rw [h5, h2]
  have hp : s''.headPos = s.headPos := by rw [h6, h3]
  rw [hT, hp] at this
  exact Reaches.mono this (fun q hq => hq.trans h4) le_rfl

/-- One left shift step: label `carry k c`, head on `cell x`. -/
theorem shiftStep_left_reaches (k : tm.K) (c : Option (tm.Γ k)) (x : Cell tm) (s : St tm)
    (hlab : s.config.state = some (.carry k c)) (hhead : s.config.BiTape.head = some (.cell x)) :
    Reaches tm (shiftStep tm k .Left) s (· = some (.carry k (x k)))
      (s.config.BiTape.write (some (.cell (Function.update x k c)))).moveLeft
      (s.headPos - 1) 1 := by
  unfold shiftStep
  refine Reaches.select (allOpt tm k) (fun c => labelIs tm (.carry k c)) _ c ?_ ?_ ?_
  · simp [allOpt]
  · intro a
    show (labelIs tm (.carry k a)).eval s.config = true ↔ a = c
    rw [eval_labelIs, hlab]
    show some (Label.carry k c : Label tm) = some (Label.carry k a) ↔ a = c
    simp only [Option.some.injEq, Label.carry.injEq, heq_eq_eq, true_and]
    exact eq_comm
  refine Reaches.select (allCells tm) (fun x' => symIs tm (some (.cell x'))) _ x ?_ ?_ ?_
  · simp [allCells]
  · intro x'
    show (symIs tm (some (.cell x'))).eval s.config = true ↔ x' = x
    rw [eval_symIs, hhead]
    simp [Sym.cell.injEq, eq_comm]
  refine Reaches.mono (t := 0 + (0 + 1)) (Reaches.seq (reaches_wr s _) ?_) (fun q hq => hq) (by norm_num)
  intro s' h1 h2 h3
  refine Reaches.seq (reaches_upd s' (.carry k (x k))) ?_
  intro s'' h4 h5 h6
  have := reaches_mv_left s''
  have hT : s''.config.BiTape = s.config.BiTape.write (some (.cell (Function.update x k c))) := by
    rw [h5, h2]
  have hp : s''.headPos = s.headPos := by rw [h6, h3]
  rw [hT, hp] at this
  exact Reaches.mono this (fun q hq => hq.trans h4) le_rfl

end RingCSP.TM
