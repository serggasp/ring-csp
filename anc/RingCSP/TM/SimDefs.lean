module

public import Mathlib
public import Algolean.Models.SingleTapeTM.Compiler
public import Algolean.Models.SingleTapeTM.Composition.Branch
public import Algolean.Models.SingleTapeTM.Composition.While
public import Algolean.Models.SingleTapeTM.Composition.Sequential
public import Algolean.Models.SingleTapeTM.Tape

@[expose] public section

namespace RingCSP.TM

open Cslib Algolean Algolean.Algorithms TMQuery
open Cslib.Turing (BiTape StackTape SingleTapeTM)

/-! ## Generic tape views -/

section TapeView

variable {S : Type}

/-- The tape whose cells, from left to right, are the list `w` (cells outside `w` are blank),
with the head on index `i` of `w` (on a blank cell if `i ≥ w.length`). The left part lists the
cells `0, …, i-1` (padded with blanks beyond `w`), nearest cell first; the right part is
`w.drop (i + 1)`.
`StackTape.ofList` drops trailing blanks, so blank cells at either end of `w` are irrelevant. -/
def tapeAt (w : List (Option S)) (i : ℕ) : BiTape S :=
  ⟨w.getD i none, StackTape.ofList ((List.range i).map fun j => w.getD j none).reverse,
    StackTape.ofList (w.drop (i + 1))⟩

end TapeView

/-! ## Alphabet -/

variable (tm : Turing.FinTM2)

/-- The finite type of stacks (the instance-implicit field `kFin` is not a global instance). -/
instance instFintypeK : Fintype tm.K := tm.kFin

/-- The TM2 labels form a finite type. -/
instance instFintypeΛ : Fintype tm.Λ := tm.ΛFin

/-- The TM2 variables form a finite type. -/
instance instFintypeσ : Fintype tm.σ := tm.σFin

/-- One tape cell of the multi-track layout: the `k`-th track holds an optional symbol of
stack `k`. -/
abbrev Cell : Type := ∀ k, Option (tm.Γ k)

/-- The cell with all tracks empty. -/
def emptyCell : Cell tm := fun _ => none

/-- The cell holding the input symbol `y` on track `k₀` and nothing else. -/
def inCell (y : tm.Γ tm.k₀) : Cell tm := Function.update (emptyCell tm) tm.k₀ (some y)

/-- The tape alphabet of the simulator. -/
inductive Sym where
  /-- A track cell of the working region. -/
  | cell (x : Cell tm)
  /-- The left marker, at position `-1` while the simulation runs. -/
  | mark
  /-- An output symbol. -/
  | out (g : tm.Γ tm.k₁)

/-- The cells of `Sym` as a sum type (used only for the `Fintype` instance). -/
def Sym.equivSum : Sym tm ≃ Cell tm ⊕ Unit ⊕ tm.Γ tm.k₁ where
  toFun
    | .cell x => .inl x
    | .mark => .inr (.inl ())
    | .out g => .inr (.inr g)
  invFun
    | .inl x => .cell x
    | .inr (.inl ()) => .mark
    | .inr (.inr g) => .out g
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with x | ⟨⟩ | g <;> rfl

instance : Inhabited (Sym tm) := ⟨.mark⟩

/-- Every equality test is classical. -/
noncomputable instance : DecidableEq (Sym tm) := Classical.decEq _

instance : Nontrivial (Sym tm) := ⟨⟨.mark, .cell (emptyCell tm), by intro h; cases h⟩⟩

variable [∀ k, Fintype (tm.Γ k)]

noncomputable instance : Fintype (Sym tm) := Fintype.ofEquiv _ (Sym.equivSum tm).symm

/-! ## Control labels and the label machine -/

/-- Control labels of the simulation program. -/
inductive Label where
  /-- Between two TM2 steps: the TM2 is at label `l` with variable `v`. -/
  | run (l : tm.Λ) (v : tm.σ)
  /-- The TM2 has halted. -/
  | done
  /-- Shifting track `k`: `c` is carried to the next cell. -/
  | carry (k : tm.K) (c : Option (tm.Γ k))

/-- The labels as a sum type (used only for the `Fintype` instance). -/
def Label.equivSum : Label tm ≃ (tm.Λ × tm.σ) ⊕ Unit ⊕ (Σ k, Option (tm.Γ k)) where
  toFun
    | .run l v => .inl (l, v)
    | .done => .inr (.inl ())
    | .carry k c => .inr (.inr ⟨k, c⟩)
  invFun
    | .inl (l, v) => .run l v
    | .inr (.inl ()) => .done
    | .inr (.inr ⟨k, c⟩) => .carry k c
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨l, v⟩ | ⟨⟩ | ⟨k, c⟩ <;> rfl

instance : Inhabited (Label tm) := ⟨.done⟩

noncomputable instance : DecidableEq (Label tm) := Classical.decEq _

noncomputable instance : Fintype (Label tm) := Fintype.ofEquiv _ (Label.equivSum tm).symm

/-- The machine whose only role is to provide the label type `Label tm` to `TMQuery`
(Algolean uses `tm.State` of the parameter machine only; its transition table is ignored). -/
noncomputable def labelTM : SingleTapeTM (Sym tm) where
  State := Label tm
  stateFintype := inferInstance
  q₀ := .done
  tr := fun _ _ => (default, none)

noncomputable instance : DecidableEq (labelTM tm).State := Classical.decEq _

/-- Simulation programs. -/
abbrev P : Type 1 := Prog (TMQuery (labelTM tm)) Unit

/-- Machine states of simulation programs. -/
abbrev St : Type := TMState (labelTM tm)

/-! ## Finite case lists (fixed when the program is built) -/

/-- All cells. -/
noncomputable def allCells : List (Cell tm) := Finset.univ.toList

/-- All tape symbols. -/
noncomputable def allSyms : List (Sym tm) := Finset.univ.toList

/-- All optional symbols of stack `k`. -/
noncomputable def allOpt (k : tm.K) : List (Option (tm.Γ k)) := Finset.univ.toList

/-- All pairs (TM2 label, TM2 variable). -/
noncomputable def allRuns : List (tm.Λ × tm.σ) := Finset.univ.toList

/-! ## Primitive programs -/

/-- Write `s` under the head (0 moves). -/
noncomputable def wr (s : Option (Sym tm)) : P tm := FreeM.lift (TMQuery.write s)

/-- Move the head (1 move). -/
noncomputable def mv (d : Dir) : P tm := FreeM.lift (TMQuery.move d)

/-- Set the control label (0 moves). -/
noncomputable def upd (q : Label tm) : P tm := FreeM.lift (TMQuery.update (tm := labelTM tm) q)

/-- The test "the control label is `q`". -/
noncomputable def labelIs (q : Label tm) : TMCondition (labelTM tm) := .stateIs (some q)

/-- The test "the head reads `s`". -/
noncomputable def symIs (s : Option (Sym tm)) : TMCondition (labelTM tm) := .tapeIs s

/-- Branch on the cell under the head: `cont x` for `cell x`; a blank reads as `emptyCell`.
(Any other symbol: nothing happens.) -/
noncomputable def readCell (cont : Cell tm → P tm) : P tm :=
  TMQuery.branch (symIs tm none) (cont (emptyCell tm))
    (select (allCells tm) (fun x => symIs tm (some (.cell x))) cont)

/-- Move left until the marker, then one step right (to position 0). -/
noncomputable def returnLeft : P tm := do
  whileLoop (.not (symIs tm (some .mark))) (mv tm .Left)
  mv tm .Right

/-- One step of a shift of track `k` in direction `d`: with label `carry k c` and the head on
`cell x`, write `cell (x with track k := c)`, set the label to `carry k (x k)` and move. -/
noncomputable def shiftStep (k : tm.K) (d : Dir) : P tm :=
  select (allOpt tm k) (fun c => labelIs tm (.carry k c)) fun c =>
    select (allCells tm) (fun x => symIs tm (some (.cell x))) fun x => do
      wr tm (some (.cell (Function.update x k c)))
      upd tm (.carry k (x k))
      mv tm d

/-- After a right shift, on the blank cell just after the region: if a symbol is still carried,
write it in a new cell (the region grows by one). -/
noncomputable def flushCarry (k : tm.K) : P tm :=
  select (allOpt tm k) (fun c => labelIs tm (.carry k c)) fun c =>
    match c with
    | none => pure ()
    | some g => wr tm (some (.cell (Function.update (emptyCell tm) k (some g))))

/-- `push k a`: from position 0, shift track `k` right by one cell inserting `a` at position 0,
and return to position 0. Exactly `2R + 2` moves. -/
noncomputable def pushProg (k : tm.K) (a : tm.Γ k) : P tm := do
  upd tm (.carry k (some a))
  whileLoop (.not (symIs tm none)) (shiftStep tm k .Right)
  flushCarry tm k
  returnLeft tm

/-- `pop k` (the tape part): from position 0, go to the end of the region, shift track `k`
left by one cell (dropping the symbol at position 0), and return to position 0.
Exactly `2R + 2` moves. -/
noncomputable def popProg (k : tm.K) : P tm := do
  whileLoop (.not (symIs tm none)) (mv tm .Right)
  mv tm .Left
  upd tm (.carry k none)
  whileLoop (.not (symIs tm (some .mark))) (shiftStep tm k .Left)
  mv tm .Right

/-- Translation of one TM2 statement, with the TM2 variable `v` carried in Lean. -/
noncomputable def stmtProg : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ → tm.σ → P tm
  | .push k f q, v => do
      pushProg tm k (f v)
      stmtProg q v
  | .peek k f q, v => readCell tm fun x => stmtProg q (f v (x k))
  | .pop k f q, v => readCell tm fun x => do
      popProg tm k
      stmtProg q (f v (x k))
  | .load a q, v => stmtProg q (a v)
  | .branch f q₁ q₂, v => cond (f v) (stmtProg q₁ v) (stmtProg q₂ v)
  | .goto f, v => upd tm (.run (f v) v)
  | .halt, _ => upd tm .done

/-- One TM2 step: dispatch on the label `run l v`. -/
noncomputable def stepBody : P tm :=
  select (allRuns tm) (fun p => labelIs tm (.run p.1 p.2)) fun p => stmtProg tm (tm.m p.1) p.2

/-- The main loop: run TM2 steps until the label is `done`. -/
noncomputable def mainLoop : P tm :=
  whileLoop (.not (labelIs tm .done)) (stepBody tm)

/-! ## Input conversion (§7 S1) -/

/-- A fixed-width injective block code for the input. The input of the single-tape machine is
`u.flatMap blk`; the TM2 is run on `u.flatMap tr`. Nothing is assumed about which symbols of
`Sym tm` the code uses. -/
structure BlockCode where
  /-- The code alphabet (e.g. Algolean's `CodeSymbol`). -/
  A : Type
  /-- The block written on the tape for a code symbol. -/
  blk : A → List (Sym tm)
  /-- The TM2 input word for a code symbol. -/
  tr : A → List (tm.Γ tm.k₀)
  /-- The common width. -/
  b : ℕ
  blk_length : ∀ a, (blk a).length = b
  tr_length : ∀ a, (tr a).length = b
  blk_injective : Function.Injective blk

variable {tm} in
/-- Decode a block read from the tape (classically); `[]` if it is not a code block. -/
noncomputable def BlockCode.decode (code : BlockCode tm) (v : List (Sym tm)) :
    List (tm.Γ tm.k₀) :=
  open Classical in if h : ∃ a, code.blk a = v then code.tr h.choose else []

/-- Move left and write the input cells of `ys`, in the order given (so the first element of
`ys` ends up rightmost). -/
noncomputable def writeLeft : List (tm.Γ tm.k₀) → P tm
  | [] => pure ()
  | y :: ys => do
      mv tm .Left
      wr tm (some (.cell (inCell tm y)))
      writeLeft ys

/-- Move right `n` times. -/
noncomputable def moveRightN : ℕ → P tm
  | 0 => pure ()
  | n + 1 => do
      mv tm .Right
      moveRightN n

/-- With the head just after a block, overwrite the block (of length `ys.length`) by the input
cells of `ys` and come back: `2 * ys.length` moves. -/
noncomputable def writeBack (ys : List (tm.Γ tm.k₀)) : P tm := do
  writeLeft tm ys.reverse
  moveRightN tm ys.length

/-- Read `j` more cells of the current block (the cells read so far are `acc`, carried in Lean),
then convert the block. From the start of a block: `3b` moves in total, ending at the start of
the next block. -/
noncomputable def readBlock (code : BlockCode tm) : ℕ → List (Sym tm) → P tm
  | 0, acc => writeBack tm (code.decode acc)
  | j + 1, acc => select (allSyms tm) (fun s => symIs tm (some s)) fun s => do
      mv tm .Right
      readBlock code j (acc ++ [s])

/-- The first phase: write the marker at position `-1`, convert every input block, return to
position 0 and set the label `run main initialState`. `4n + 4` moves for an input of length `n`. -/
noncomputable def initProg (code : BlockCode tm) : P tm := do
  mv tm .Left
  wr tm (some .mark)
  mv tm .Right
  whileLoop (.not (symIs tm none)) (readBlock tm code code.b [])
  returnLeft tm
  upd tm (.run tm.main tm.initialState)

/-! ## Output -/

/-- The output symbol (or blank) that replaces a cell at the end. -/
def outCell (x : Cell tm) : Option (Sym tm) := (x tm.k₁).map .out

/-- The last phase: rewrite every cell of the region by `outCell`, return to the marker, erase it
and step right. `2R + 2` moves. -/
noncomputable def finalProg : P tm := do
  whileLoop (.not (symIs tm none))
    (select (allCells tm) (fun x => symIs tm (some (.cell x))) fun x => do
      wr tm (outCell tm x)
      mv tm .Right)
  whileLoop (.not (symIs tm (some .mark))) (mv tm .Left)
  wr tm none
  mv tm .Right

/-- The whole simulation program. -/
noncomputable def simProg (code : BlockCode tm) : P tm := do
  initProg tm code
  mainLoop tm
  finalProg tm

/-- The compiled single-tape machine. -/
noncomputable def simMachine (code : BlockCode tm) : SingleTapeTM (Sym tm) :=
  (Compiler.compile (simProg tm code)).machine

/-! ## Layout, invariants and costs -/

/-- The track cells of a region of length `R` holding the stacks `stk` (top at the left). -/
def layout (R : ℕ) (stk : ∀ k, List (tm.Γ k)) : List (Cell tm) :=
  (List.range R).map fun j k => (stk k)[j]?

/-- Every stack fits in a region of length `R`. -/
def Fits (R : ℕ) (stk : ∀ k, List (tm.Γ k)) : Prop := ∀ k, (stk k).length ≤ R

/-- The tape contents of the simulation (marker, then the region), as a list. -/
def simCells (R : ℕ) (stk : ∀ k, List (tm.Γ k)) : List (Option (Sym tm)) :=
  some .mark :: (layout tm R stk).map fun x => some (.cell x)

/-- The simulation tape with the head on position 0 (index 1 of `simCells`). -/
def simTape (R : ℕ) (stk : ∀ k, List (tm.Γ k)) : BiTape (Sym tm) :=
  tapeAt (simCells tm R stk) 1

/-- The label representing the TM2 control `(l, v)`: `run l v`, or `done` when halted. -/
def cfgLabel : Option tm.Λ → tm.σ → Option (Label tm)
  | some l, v => some (.run l v)
  | none, _ => some .done

/-- The program `p` completes from `s` with a final label satisfying `lab`, the tape `T`,
the head at `pos`, and at most `time` moves. -/
def Reaches (p : P tm) (s : St tm) (lab : Option (Label tm) → Prop) (T : BiTape (Sym tm))
    (pos : ℤ) (time : ℕ) : Prop :=
  ∃ cost final, Completes p s cost final ∧ lab final.config.state ∧
    final.config.BiTape = T ∧ final.headPos = pos ∧ cost.steps ≤ time

/-- An upper bound on the number of push/pop operations along any path of a statement. -/
def opCount : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ → ℕ
  | .push _ _ q => opCount q + 1
  | .peek _ _ q => opCount q
  | .pop _ _ q => opCount q + 1
  | .load _ q => opCount q
  | .branch _ q₁ q₂ => max (opCount q₁) (opCount q₂)
  | .goto _ => 0
  | .halt => 0

/-- The maximal number of push/pop operations in one TM2 step. -/
def maxOps : ℕ := Finset.univ.sup fun l => opCount tm (tm.m l)

/-- The constant of the main theorem. -/
noncomputable def simConst (code : BlockCode tm) : ℕ :=
  Compiler.transitionFactor (simProg tm code) * (6 * (maxOps tm + 1) ^ 2 + 1)

end RingCSP.TM
