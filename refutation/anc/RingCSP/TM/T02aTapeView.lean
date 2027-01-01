module

public import RingCSP.TM.SimDefs

@[expose] public section

namespace RingCSP.TM

open Cslib.Turing (BiTape StackTape)

variable {S : Type}

/-- The head of a stored side is the first cell of the list (blank if empty). -/
private theorem T02a_ofList_head (l : List (Option S)) :
    (StackTape.ofList l).head = l.headD none := by
  cases l with
  | nil => rfl
  | cons c cs => simp [StackTape.ofList_cons, StackTape.head_cons]

/-- The tail of a stored side is the stored tail of the list. -/
private theorem T02a_ofList_tail (l : List (Option S)) :
    (StackTape.ofList l).tail = StackTape.ofList l.tail := by
  cases l with
  | nil => rfl
  | cons c cs => simp [StackTape.ofList_cons, StackTape.tail_cons]

/-- Prepending the first cell of a list to the stored tail gives the stored list. -/
private theorem T02a_cons_headD_ofList (l : List (Option S)) :
    StackTape.cons (l.headD none) (StackTape.ofList l.tail) = StackTape.ofList l := by
  cases l with
  | nil => rfl
  | cons c cs => simp [StackTape.ofList_cons]

/-- The cell at index `k` of a word is the head of its `k`-th suffix. -/
private theorem T02a_headD_drop (w : List (Option S)) (k : ℕ) :
    (w.drop k).headD none = w.getD k none := by
  induction w generalizing k with
  | nil => simp
  | cons x w ih =>
    cases k with
    | zero => simp
    | succ k => simp

/-- Blank cells appended to `w` do not change the tape (general form). -/
private theorem T02a_append_rep (w : List (Option S)) (m i : ℕ) :
    tapeAt (w ++ List.replicate m none) i = tapeAt w i := by
  have hget : ∀ j, (w ++ List.replicate m none).getD j none = w.getD j none := by
    intro j
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
    by_cases hj : j < w.length
    · simp [hj]
    · simp [hj]
  unfold tapeAt
  simp only [hget, List.drop_append, List.drop_replicate, StackTape.ofList_append_blanks]

@[simp] theorem tapeAt_head (w : List (Option S)) (i : ℕ) :
    (tapeAt w i).head = w.getD i none := rfl

/-- Moving right moves the index. Valid for every `i`, also beyond `w`. -/
@[simp] theorem tapeAt_moveRight (w : List (Option S)) (i : ℕ) :
    (tapeAt w i).moveRight = tapeAt w (i + 1) := by
  have hL : ((List.range (i + 1)).map fun j => w.getD j none).reverse =
      w.getD i none :: ((List.range i).map fun j => w.getD j none).reverse := by
    simp [List.range_succ]
  unfold tapeAt BiTape.moveRight
  simp only [T02a_ofList_head, T02a_ofList_tail, T02a_headD_drop, List.tail_drop, hL,
    StackTape.ofList_cons]

/-- Moving left moves the index (from a positive index). -/
@[simp] theorem tapeAt_moveLeft (w : List (Option S)) (i : ℕ) :
    (tapeAt w (i + 1)).moveLeft = tapeAt w i := by
  have hL : ((List.range (i + 1)).map fun j => w.getD j none).reverse =
      w.getD i none :: ((List.range i).map fun j => w.getD j none).reverse := by
    simp [List.range_succ]
  have hR := T02a_cons_headD_ofList (w.drop (i + 1))
  simp only [T02a_headD_drop, List.tail_drop] at hR
  unfold tapeAt BiTape.moveLeft
  simp only [hL, StackTape.ofList_cons, StackTape.head_cons, StackTape.tail_cons]
  rw [hR]

/-- Writing inside `w` changes the corresponding entry. -/
theorem tapeAt_write (w : List (Option S)) (i : ℕ) (s : Option S) (h : i < w.length) :
    (tapeAt w i).write s = tapeAt (w.set i s) i := by
  have hhead : (w.set i s).getD i none = s := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_self h]
  have hleft : ((List.range i).map fun j => w.getD j none).reverse =
      ((List.range i).map fun j => (w.set i s).getD j none).reverse := by
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    have hne : i ≠ j := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
  unfold tapeAt BiTape.write
  simp only [List.drop_set_of_lt (Nat.lt_succ_self i), hleft, hhead]

/-- Blank cells at the right end of `w` do not matter. -/
@[simp] theorem tapeAt_append_none (w : List (Option S)) (i : ℕ) :
    tapeAt (w ++ [none]) i = tapeAt w i := by
  simpa using T02a_append_rep w 1 i

/-- Any number of blank cells at the right end of `w` do not matter. -/
@[simp] theorem tapeAt_append_replicate_none (w : List (Option S)) (m i : ℕ) :
    tapeAt (w ++ List.replicate m none) i = tapeAt w i :=
  T02a_append_rep w m i

/-- A blank cell at the left end of `w` does not matter (the index shifts by one). -/
@[simp] theorem tapeAt_cons_none (w : List (Option S)) (i : ℕ) :
    tapeAt (none :: w) (i + 1) = tapeAt w i := by
  have hL : ((List.range (i + 1)).map fun j => (none :: w).getD j none).reverse =
      ((List.range i).map fun j => w.getD j none).reverse ++ List.replicate 1 none := by
    rw [List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, List.reverse_cons]
  unfold tapeAt
  simp only [List.getD_cons_succ, List.drop_succ_cons, hL, StackTape.ofList_append_blanks]

/-- The input tape of Cslib (`initCfg`) is `tapeAt` at index 0. -/
theorem mk₁_eq_tapeAt (l : List S) : BiTape.mk₁ l = tapeAt (l.map some) 0 := by
  cases l with
  | nil => rfl
  | cons h t =>
    simp [tapeAt, BiTape.mk₁, StackTape.ofList_map_some]

/-- The output tape of Cslib (`haltCfg`): a word followed by blanks, head on its first cell. -/
theorem tapeAt_map_some_append_replicate (l : List S) (m : ℕ) :
    tapeAt (l.map some ++ List.replicate m none) 0 = BiTape.mk₁ l := by
  rw [T02a_append_rep, mk₁_eq_tapeAt]

end RingCSP.TM
