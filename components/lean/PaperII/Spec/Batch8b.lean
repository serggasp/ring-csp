/-
Paper II (`../paper/main.tex`, Appendix A, Part G, lines 7890-8036 and 8037-8723 of the
working tree of 2026-12-29): draft statements of batch 8, part b: check programs and transcripts
(end of G.1, start of G.2), and the parts of G.2 that do not involve the copy graph (rows, marks,
parity expansion, trial terms and trial counts).

Statements only; no proofs of the paper's results. Tier **M** throughout. Nothing here depends on
`TandonHyp`.

| Label | Statements | Tier |
|---|---|---|
| enc:checkprog | `G.Prog`, `G.checkProg` (definitions), `G.CheckProgM` | M |
| enc:def-rows | `G.Row`, `G.trialCount`, `G.candRow`, `G.load` (definitions) | – |
| enc:rows | `G.rowsOf` (definition), `G.RowsM` | M |
| enc:marks | `G.MarksM` | M |
| enc:parity | `G.ParityM` | M |
| enc:def-transcript | `G.TItem`, `G.Oblig`, `G.replay`, `G.LocCons`, `G.PrefixOK` (definitions) | – |
| tab:enc-numbers-G | `G.GConsts`, `G.Hrec`, `G.Hb`, `G.nrw`, `G.Lmax`, `G.ldMax`, `G.Nums`, `G.nums` (definitions) | – |
| enc:transcript | `G.TranscriptM` | M |
| enc:def-terms (trial part) | `G.TrialTerm`, `.Cond`, `.Valid`, `.case`, `G.Ntr`, `G.RowHyp`, `G.TrBound` | – |
| enc:trial-sum | `G.TrialSumM` | M |

The final terms (`enc:def-terms`), `enc:final-sum` and everything that involves the copy graph
`Γ(𝔟,𝔯)` are in `Batch8c.lean`.

Modelling choices (besides those of `Batch8a.lean`).
1. *Check programs* (`enc:checkprog`) are decision trees (`G.Prog`) whose nodes are scalar reads,
   word comparisons and list searches, with operands given by a home (`(tl, j)`, `(hd, j)` or
   none) and a descriptor (`G.Desc`) from a fixed finite vocabulary (the operands that `P_𝔭` uses:
   the colour word `wd_i` of the home task, of its owner, witness, threshold, `k`-th list entry,
   of the named origin of a claim, the key `κ^𝔟` of the home, and the word `wd_i(𝔭)` without home).
   The general notion "a decision procedure whose next step, homes and descriptors are fixed
   functions of the outcomes so far" is exactly a tree of this kind over the vocabulary used;
   `enc:transcript` is stated for `P_𝔭` (the only program used). Words are written with the most significant bit first; positions `1, …, w`.
2. *Transcripts* are lists of items (`G.TItem`); `G.replay` follows a tree along the claimed
   outcomes and returns, if the program outputs `1` along them, the list of obligations (scalar
   reads with claimed values, halves, prefix tests) and the number of bits (the widths of
   `enc:def-transcript`).
3. *Counts of terms* are `Set.ncard` (and `Set.encard` in `enc:transcript`) of the sets of valid
   terms; a term is a structure whose transcripts and codes are indexed by the requested positions
   (a dependent function on the membership proof, so that terms are determined by their data).
4. *Cases* `(σ, E)` are computed from the components (`TrialTerm.case`), not read off the rational
   coefficient; the sum over cases runs over the finite box `σ ∈ {±1}`, `-Y_max ≤ E ≤ E_G`.
5. *Constants.* `c_0 = 10`. The paper's constant `c_tr` enters `TrialSumM` as a parameter with the
   hypothesis `TrBound` (the conclusion of `enc:transcript`), and the constants of Part G are
   collected in `G.GConsts`.
6. *Orders* `O(·)` are stated for the standard parameters under scale hypotheses
   (`n ≤ 2N+1`, `r' ≤ c_K N`, `D ≤ c_K ℓ`), with the constant after `c_K`.
-/
import PaperII.Spec.Batch8a
import PaperII.Spec.Batch6

namespace PaperII.Batch8

namespace G

open Finset PaperII.Batch6

/-! ## enc:checkprog: check programs -/

/-- The side of a home: the tail path of `u_0` or the head path of `v_0`. -/
inductive Side where
  | tl
  | hd
  deriving DecidableEq

/-- Descriptors of word operands. -/
inductive Desc where
  /-- `wd_i` of the home task. -/
  | self (i : ℕ)
  /-- `wd_i(own_i(home))`. -/
  | own (i : ℕ)
  /-- `wd_i(wit_i(home))`. -/
  | wit (i : ℕ)
  /-- `wd_i(thr_i(home))`. -/
  | thr (i : ℕ)
  /-- `wd_i` of the `k`-th entry (from `1`) of `list_i(home)`. -/
  | entry (i k : ℕ)
  /-- `wd_i` of the named origin of the owner claim issued at the home. -/
  | origO (i : ℕ)
  /-- `wd_i` of the named origin of the listed claim of the `k`-th entry of `list_i(home)`. -/
  | origL (i k : ℕ)
  /-- `wd_i` of the named origin of the witness claim issued at the home. -/
  | origW (i : ℕ)
  /-- The key `κ^𝔟` of the home, in `D` bits. -/
  | keyB
  /-- `wd_i(𝔭)` (an operand without home). -/
  | pos (i : ℕ)
  deriving DecidableEq

/-- Descriptors of scalar reads. -/
inductive SDesc where
  /-- `sel_i(home)`. -/
  | sel (i : ℕ)
  /-- whether `own_i(home)` is none. -/
  | ownNone (i : ℕ)
  /-- whether `thr_i(home)` is none. -/
  | thrNone (i : ℕ)
  /-- the length of `list_i(home)`. -/
  | len (i : ℕ)
  deriving DecidableEq

/-- A word operand: a home (none for an operand without home) and a descriptor. -/
structure Opnd where
  /-- The home. -/
  home : Option (Side × ℕ)
  /-- The descriptor. -/
  desc : Desc
  deriving DecidableEq

/-- The outcome of a word comparison: equal, or the first index `j` (from `1`) at which the words
differ, and whether the first word is the larger one. -/
inductive CmpRes where
  | eq
  | diff (j : ℕ) (firstLarger : Bool)
  deriving DecidableEq

/-- The outcome of a list search: a hit index or a gap index. -/
inductive SrchRes where
  | hit (k : ℕ)
  | gap (k : ℕ)
  deriving DecidableEq

/-- A check program: a decision tree of scalar reads, word comparisons and list searches (the list
searched is `(wd_i(x))_{x ∈ list_i(home)}`, in increasing `≺_i` order), ending in an output bit. -/
inductive Prog where
  | out (b : Bool)
  | read (home : Side × ℕ) (d : SDesc) (next : ℕ → Prog)
  | cmp (o1 o2 : Opnd) (next : CmpRes → Prog)
  | search (o : Opnd) (home : Side × ℕ) (i : ℕ) (next : SrchRes → Prog)

section Semantics

variable {K : KeyData} {P : GParams}

/-- `k` in `w` binary digits, most significant first. -/
def natBits (w k : ℕ) : List Bool := List.ofFn fun j : Fin w => Nat.testBit k (w - 1 - j)

/-- `wd_i(x) = col_i(x)` written in `w_i` bits. -/
noncomputable def wd (b : ExtBranch K) (i : ℕ) (x : Fin K.n) : List Bool :=
  natBits (wcol P i) (col P b i x)

/-- `wd_i(x, y) = wd_i(x) wd_i(y)`. -/
noncomputable def wdP (b : ExtBranch K) (i : ℕ) (q : Fin K.n × Fin K.n) : List Bool :=
  wd (P := P) b i q.1 ++ wd (P := P) b i q.2

/-- The entries of a list in increasing `≺_i` order. -/
noncomputable def sortedEntries (b : ExtBranch K) (i : ℕ) (L : Finset (Fin K.n)) : List (Fin K.n) :=
  L.toList.mergeSort fun x y => decide (ordT P b i x ≤ ordT P b i y)

/-- The task named by a home at a record, for the position `𝔭 = (u_0, v_0)`: `tl_j(u_0)` or
`hd_j(v_0)` (`none` if null). -/
def homeTask (r : ORec K P) (p : Fin K.n × Fin K.n) : Side × ℕ → Option (Fin K.n)
  | (.tl, j) => tl r p.1 j
  | (.hd, j) => hd r p.2 j

/-- The value of a word operand at `𝔯` for the position `𝔭` (`none`: the operand does not exist). -/
noncomputable def evalOp (b : ExtBranch K) (r : ORec K P) (p : Fin K.n × Fin K.n) (o : Opnd) :
    Option (List Bool) :=
  match o.home with
  | none => match o.desc with
    | .pos i => some (wdP (P := P) b i p)
    | _ => none
  | some hm => (homeTask r p hm).bind fun x =>
    match o.desc with
    | .self i => some (wd (P := P) b i x)
    | .keyB => some (natBits K.D (κb b x).toNat)
    | .pos _ => none
    | d =>
      let i := match d with
        | .own i | .wit i | .thr i | .entry i _ | .origO i | .origL i _ | .origW i => i
        | _ => 0
      if h : i < P.h then
        let s := r ⟨i, h⟩ x
        match d with
        | .own _ => s.own.map (wd (P := P) b i)
        | .wit _ => s.wit.map (wd (P := P) b i)
        | .thr _ => s.thr.map (wd (P := P) b i)
        | .entry _ k => ((sortedEntries (P := P) b i s.lst)[k - 1]?).map (wd (P := P) b i)
        | .origO _ => s.own.bind fun w => s.ctO.map fun c => wdP (P := P) b i (namedOrigin c (w, x))
        | .origL _ k => ((sortedEntries (P := P) b i s.lst)[k - 1]?).bind fun v =>
            (s.ctL v).map fun c => wdP (P := P) b i (namedOrigin c (x, v))
        | .origW _ => s.wit.bind fun y => s.ctW.map fun c => wdP (P := P) b i (namedOrigin c (x, y))
        | _ => none
      else none

/-- The value of a scalar read (`none` if the home is null or the level is not below `h`). -/
def evalS (r : ORec K P) (p : Fin K.n × Fin K.n) (hm : Side × ℕ) (d : SDesc) : Option ℕ :=
  (homeTask r p hm).bind fun x =>
    let i := match d with
      | .sel i | .ownNone i | .thrNone i | .len i => i
    if h : i < P.h then
      let s := r ⟨i, h⟩ x
      some (match d with
        | .sel _ => if s.sel then 1 else 0
        | .ownNone _ => if s.own = none then 1 else 0
        | .thrNone _ => if s.thr = none then 1 else 0
        | .len _ => s.lst.card)
    else none

/-- The outcome of comparing two words (of a common width). -/
def cmpWords (x y : List Bool) : CmpRes :=
  match (List.finRange (min x.length y.length)).find? (fun j => x[(j : ℕ)]? ≠ y[(j : ℕ)]?) with
  | some j => .diff ((j : ℕ) + 1) (x[(j : ℕ)]?.getD false)
  | none => .eq

/-- Numeric order of words of a common width (lexicographic, most significant bit first). -/
def wordLt (x y : List Bool) : Bool :=
  match cmpWords x y with
  | .diff _ false => true
  | _ => false

/-- The outcome of searching `x` in the list `ys`: the hit index (from `1`), or the gap index
`q = #{entries below x}`. -/
def searchWords (x : List Bool) (ys : List (List Bool)) : SrchRes :=
  match (List.finRange ys.length).find? (fun k => ys[(k : ℕ)]? = some x) with
  | some k => .hit ((k : ℕ) + 1)
  | none => .gap (ys.countP fun y => wordLt y x)

/-- The run of a check program on `𝔯` (`none` if an operand that it reaches does not exist). -/
noncomputable def run (b : ExtBranch K) (r : ORec K P) (p : Fin K.n × Fin K.n) : Prog → Option Bool
  | .out bit => some bit
  | .read hm d next => (evalS r p hm d).bind fun v => run b r p (next v)
  | .cmp o1 o2 next => (evalOp b r p o1).bind fun x => (evalOp b r p o2).bind fun y =>
      run b r p (next (cmpWords x y))
  | .search o hm i next => (evalOp b r p o).bind fun x => (homeTask r p hm).bind fun t =>
      if h : i < P.h then
        run b r p (next (searchWords x ((sortedEntries (P := P) b i (r ⟨i, h⟩ t).lst).map
          (wd (P := P) b i))))
      else none

/-- The number of steps of the run of a program on `𝔯` (non-output nodes visited). -/
noncomputable def runSteps (b : ExtBranch K) (r : ORec K P) (p : Fin K.n × Fin K.n) : Prog → ℕ
  | .out _ => 0
  | .read hm d next => match evalS r p hm d with
    | some v => runSteps b r p (next v) + 1
    | none => 1
  | .cmp o1 o2 next => match evalOp b r p o1, evalOp b r p o2 with
    | some x, some y => runSteps b r p (next (cmpWords x y)) + 1
    | _, _ => 1
  | .search o hm i next => match evalOp b r p o, homeTask r p hm with
    | some x, some t => if h : i < P.h then
        runSteps b r p (next (searchWords x ((sortedEntries (P := P) b i (r ⟨i, h⟩ t).lst).map
          (wd (P := P) b i)))) + 1
      else 1
    | _, _ => 1

end Semantics

/-! ### The program `P_𝔭` -/

/-- An optional step: performed if `c`, otherwise its outcome is the default `d`. -/
def optStep {α : Type} (c : Bool) (mk : (α → Prog) → Prog) (d : α) (k : α → Prog) : Prog :=
  if c then mk k else k d

/-- Whether a comparison outcome says that the first word is larger. -/
def CmpRes.firstLarger : CmpRes → Bool
  | .eq => false
  | .diff _ b => b

/-- The steps of level `i < h` of `P_𝔭` (proof of `enc:checkprog`, steps (1)-(8), and the output
rules), with `cont` the program from level `i + 1` on. Homes: `u = (tl, i)`, `v = (hd, i)`. -/
def levelProg (i : ℕ) (cont : Prog) : Prog :=
  let u : Side × ℕ := (.tl, i)
  let v : Side × ℕ := (.hd, i)
  -- (1), (2)
  .read u (.sel i) fun s =>
  .read v (.ownNone i) fun on =>
  let sel1 : Bool := s = 1
  let ownNone : Bool := on = 1
  -- (3)
  optStep (!ownNone) (.cmp ⟨some v, .own i⟩ ⟨some u, .self i⟩) CmpRes.eq fun c3 =>
  let c3eq : Bool := !ownNone && c3 == .eq
  -- (4)
  optStep (!sel1) (.search ⟨some v, .self i⟩ u i) (SrchRes.gap 0) fun c4 =>
  -- (5)
  optStep (!sel1) (.read u (.thrNone i)) 1 fun tn =>
  let thrNone : Bool := tn = 1
  -- (6)
  optStep (!sel1 && !thrNone) (.cmp ⟨some u, .wit i⟩ ⟨some v, .self i⟩) CmpRes.eq fun c6 =>
  let c6eq : Bool := !sel1 && !thrNone && c6 == .eq
  let isGap : Bool := match c4 with | .gap _ => true | .hit _ => false
  let hitK : Option ℕ := match c4 with | .hit k => some k | .gap _ => none
  -- (7)
  optStep (!sel1 && isGap && !thrNone && !ownNone) (.cmp ⟨some u, .thr i⟩ ⟨some v, .own i⟩)
    (CmpRes.diff 0 false) fun c7 =>
  let c7eq : Bool := !sel1 && isGap && !thrNone && !ownNone && c7 == .eq
  -- (8): the claims equal to `(u, v)`
  optStep c3eq (.cmp ⟨some v, .origO i⟩ ⟨none, .pos i⟩) CmpRes.eq fun c8o =>
  optStep (!sel1 && hitK.isSome) (.cmp ⟨some u, .origL i (hitK.getD 0)⟩ ⟨none, .pos i⟩)
    CmpRes.eq fun c8l =>
  optStep c6eq (.cmp ⟨some u, .origW i⟩ ⟨none, .pos i⟩) CmpRes.eq fun c8w =>
  -- output rules
  let z1 : Bool := sel1 && ownNone
  let z2 : Bool := (!sel1 && isGap && (thrNone || ownNone)) || (c7eq && c6.firstLarger)
  let z3 : Bool := (c3eq && c8o.firstLarger) || ((!sel1 && hitK.isSome) && c8l.firstLarger) ||
    (c6eq && c8w.firstLarger)
  if z1 || z2 || z3 then .out true
  else if (sel1 && c3eq) || (!sel1 && hitK.isSome) || c7eq then .out false
  else cont

/-- The step of level `h`: compare `κ^𝔟_u` with `κ^𝔟_v`; output `0` if the first is smaller. -/
def lastProg (h : ℕ) : Prog :=
  .cmp ⟨some (.tl, h), .keyB⟩ ⟨some (.hd, h), .keyB⟩ fun c =>
    match c with
    | .diff _ false => .out false
    | _ => .out true

/-- The levels `i, …, h` of `P_𝔭`. -/
def progFrom (h : ℕ) : ℕ → ℕ → Prog
  | i, 0 => lastProg (i)
  | i, k + 1 => levelProg i (progFrom h (i + 1) k)

/-- **The check program `P_𝔭`** of `enc:checkprog`. It is the same tree for every position: its
operands refer to `𝔭` only through the homes `(tl, j)`, `(hd, j)` and the operand `wd_i(𝔭)`
without home, which `evalOp` evaluates at `𝔭` ("computed from `𝔟` and `𝔭`"). -/
def checkProg (P : GParams) : Prog := progFrom P.h 0 P.h

/-! ### Bounds of `enc:checkprog` -/

/-- The descriptor bits of a word operand: `4` bits for its kind (fewer than `16` kinds),
`⌈log₂(h+1)⌉` for its level, `⌈log₂ t_i⌉` for an index (proof of `enc:checkprog`). -/
def Desc.bits (P : GParams) : Desc → ℕ
  | .entry i _ | .origL i _ => 4 + Nat.clog 2 (P.h + 1) + Nat.clog 2 (P.t i)
  | _ => 4 + Nat.clog 2 (P.h + 1)

/-- The width of a word operand at level `i` (as written by `evalOp`). -/
noncomputable def Desc.width (P : GParams) (K : KeyData) : Desc → ℕ
  | .self i | .own i | .wit i | .thr i | .entry i _ => wcol P i
  | .origO i | .origL i _ | .origW i | .pos i => 2 * wcol P i
  | .keyB => K.D

/-- The level of a descriptor (`h` for `keyB`). -/
def Desc.level (P : GParams) : Desc → ℕ
  | .self i | .own i | .wit i | .thr i | .entry i _ | .origO i | .origL i _ | .origW i | .pos i => i
  | .keyB => P.h

/-- The steps of the run of a program on `𝔯`, as a list of nodes with their operands (scalar reads
as `(home, none)` pairs, word operands with their homes), for the bound statements. -/
inductive StepInfo where
  | read (home : Side × ℕ) (d : SDesc) (outcome : ℕ)
  | cmp (o1 o2 : Opnd) (outcome : CmpRes)
  | search (o : Opnd) (home : Side × ℕ) (i : ℕ) (outcome : SrchRes)

section Trace

variable {K : KeyData} {P : GParams}

/-- The trace of the run of a program on `𝔯` (the steps reached, with their outcomes). -/
noncomputable def trace (b : ExtBranch K) (r : ORec K P) (p : Fin K.n × Fin K.n) : Prog → List StepInfo
  | .out _ => []
  | .read hm d next => match evalS r p hm d with
    | some v => .read hm d v :: trace b r p (next v)
    | none => []
  | .cmp o1 o2 next => match evalOp b r p o1, evalOp b r p o2 with
    | some x, some y => .cmp o1 o2 (cmpWords x y) :: trace b r p (next (cmpWords x y))
    | _, _ => []
  | .search o hm i next => match evalOp b r p o, homeTask r p hm with
    | some x, some t => if h : i < P.h then
        let res := searchWords x ((sortedEntries (P := P) b i (r ⟨i, h⟩ t).lst).map (wd (P := P) b i))
        .search o hm i res :: trace b r p (next res)
      else []
    | _, _ => []

/-- The bits of the outcome of a step: a read of a bit `1`, a length `⌈log₂(t_i+1)⌉`; a comparison
of width `w`: `⌈log₂(2w+1)⌉`; a search of a list of at most `t_i` words: `⌈log₂(2t_i+2)⌉`. -/
noncomputable def StepInfo.outBits (P : GParams) (K : KeyData) : StepInfo → ℕ
  | .read _ (.len i) _ => Nat.clog 2 (P.t i + 1)
  | .read _ _ _ => 1
  | .cmp o1 _ _ => Nat.clog 2 (2 * o1.desc.width P K + 1)
  | .search _ _ i _ => Nat.clog 2 (2 * P.t i + 2)

/-- The descriptor bits of a step (sum over its operands). -/
def StepInfo.descBits (P : GParams) : StepInfo → ℕ
  | .read _ _ _ => 4 + Nat.clog 2 (P.h + 1)
  | .cmp o1 o2 _ => o1.desc.bits P + o2.desc.bits P
  | .search o _ i _ => o.desc.bits P + 4 + Nat.clog 2 (P.h + 1) + Nat.clog 2 (P.t i)

/-- `Σ ⌈log₂(2w)⌉` over the word comparisons of a step, a list search counted as two comparisons of
width `w_i`. -/
noncomputable def StepInfo.logWidths (P : GParams) (K : KeyData) : StepInfo → ℕ
  | .read _ _ _ => 0
  | .cmp o1 _ _ => Nat.clog 2 (2 * o1.desc.width P K)
  | .search _ _ i _ => 2 * Nat.clog 2 (2 * wcol P i)

/-- The homes of the operands of a step. -/
def StepInfo.homes : StepInfo → List (Option (Side × ℕ))
  | .read hm _ _ => [some hm]
  | .cmp o1 o2 _ => [o1.home, o2.home]
  | .search o hm _ _ => [o.home, some hm]

/-- The level of a step (from its operands). -/
def StepInfo.level (P : GParams) : StepInfo → ℕ
  | .read _ (.sel i) _ | .read _ (.ownNone i) _ | .read _ (.thrNone i) _ | .read _ (.len i) _ => i
  | .cmp o1 _ _ => o1.desc.level P
  | .search _ _ i _ => i

end Trace

/-- **enc:checkprog.** Tier **M**.

Paper: "… For every position `𝔭 = (u_0,v_0)` there is a check program `P_𝔭`, computed from `𝔟` and
`𝔭`, whose output on `𝔯` is `z_𝔭(𝔯)` for every `𝔯 ∈ 𝓡_𝔟`, with: at most `c_0(h+1)` steps,
`c_0 = 10`; the operands of a step at level `i < h` of width at most `w_{i+1}` (words of a list:
each), and at level `h` of width `D`; every home of a step at level `j` equal to `(tl,j)` or
`(hd,j)`, so on the tail path of `u_0` or the head path of `v_0`; a step with an operand of home
`(s,j)`, `j ≥ 1`, reached only after scalar reads with home `(s,j-1)` whose outcomes imply, for
every `𝔯 ∈ 𝓡_𝔟` on which these reads have these outcomes, that the entry of level `j` of the path
of side `s` is not null; descriptors of at most `c_0(1+⌈log₂ t_i⌉+⌈log₂(h+1)⌉)` bits at a step of
level `i < h`, at most `c_0(1+⌈log₂(h+1)⌉)` at level `h`, and `O(λ)` bits in all over every run;
outcomes of `O(λ)` bits in all; and `Σ⌈log(2w)⌉ = O(λ)` over its word comparisons of width `w`,
list searches counted as at most two comparisons."

Formal: the explicit program `checkProg P` (the tree of the proof), for every `KeyData` with
`Good`, parameters with `Pos`, exterior branch `𝔟`, position `𝔭 ∈ G_0^𝔟` and `𝔯 ∈ 𝓡_𝔟`: the run
outputs `z_𝔭(𝔯)`; at most `10(h+1)` steps; widths; homes at the level of the step; every home
reached is not null at `𝔯` (the "reached only after …" clause, read at every record of `𝓡_𝔟` on
which the run reaches the step); descriptor bits per step. The `O(λ)` clauses for the standard
parameters: for every `c_D` a constant `c` such that, whenever `D ≤ c_D ℓ` and `ℓ ≥ 1`, the
descriptor bits, outcome bits and `Σ⌈log₂(2w)⌉` of every run are at most `c λ`, `λ = ⌈log₂(2ℓ)⌉`.

Deviations. The non-null clause is stated along runs (per record), not as an implication from
the outcomes of earlier reads; `enc:transcript` and `enc:paths` use it in this form. -/
def CheckProgM : Prop :=
  (∀ (K : KeyData) (P : GParams), K.Good → P.Pos → ∀ b ∈ extBranches K P, ∀ p ∈ G0 P b,
    ∀ r ∈ recs (P := P) b,
      run b r p (checkProg P) = some (zbit b r p == 1) ∧
      runSteps b r p (checkProg P) ≤ 10 * (P.h + 1) ∧
      ∀ st ∈ trace b r p (checkProg P),
        (st.level P < P.h → ∀ o, (match st with
            | .cmp o1 o2 _ => o = o1 ∨ o = o2
            | .search o' _ _ _ => o = o'
            | .read _ _ _ => False) → o.desc.width P K ≤ wcol P (st.level P + 1)) ∧
        (st.level P = P.h → ∀ o1 o2 res, st = .cmp o1 o2 res → o1.desc.width P K = K.D ∧
          o2.desc.width P K = K.D) ∧
        (∀ hm ∈ st.homes, ∀ s j, hm = some (s, j) → j = st.level P ∧
          homeTask r p (s, j) ≠ none) ∧
        (st.level P < P.h → st.descBits P ≤ 10 * (1 + Nat.clog 2 (P.t (st.level P)) +
          Nat.clog 2 (P.h + 1))) ∧
        (st.level P = P.h → st.descBits P ≤ 10 * (1 + Nat.clog 2 (P.h + 1)))) ∧
  ∀ cD : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ (K : KeyData) (ℓ N : ℕ), K.Good → 1 ≤ ℓ → (K.D : ℝ) ≤ cD * ℓ →
    let P := GParams.std ℓ N
    ∀ b ∈ extBranches K P, ∀ p ∈ G0 P b, ∀ r ∈ recs (P := P) b,
      (((trace b r p (checkProg P)).map (StepInfo.descBits P)).sum : ℝ) ≤ c * Nat.clog 2 (2 * ℓ) ∧
      (((trace b r p (checkProg P)).map (StepInfo.outBits P K)).sum : ℝ) ≤ c * Nat.clog 2 (2 * ℓ) ∧
      (((trace b r p (checkProg P)).map (StepInfo.logWidths P K)).sum : ℝ) ≤ c * Nat.clog 2 (2 * ℓ)


/-! ## enc:def-transcript -/

/-- An item of a transcript: a claimed scalar outcome; a claimed equality; a claimed first
difference at index `j` with the bits of the two operands there; a list-search hit at `q`
(written as the claimed equality of the searched word with the `q`-th entry); a gap at `q` with the
claimed length `m` of the list (followed by the claimed first differences that put the word above
the `q`-th and below the `(q+1)`-th entry). -/
inductive TItem where
  | read (v : ℕ)
  | eq
  | diff (j : ℕ) (b1 b2 : Bool)
  | hit (q : ℕ)
  | gap (q m : ℕ)
  deriving DecidableEq

/-- An obligation produced by a transcript: a scalar read with its claimed value; a *half* (the
operand has the claimed bit at index `j`); a *prefix test* (the two operands agree on their first
`L` bits; `L` is the whole width for a claimed equality). -/
inductive Oblig where
  | sread (home : Side × ℕ) (d : SDesc) (v : ℕ)
  | half (o : Opnd) (j : ℕ) (bit : Bool)
  | pref (o1 o2 : Opnd) (L : ℕ)
  deriving DecidableEq

/-- The `q`-th entry of the list searched at a home, as an operand. -/
def entryOp (hm : Side × ℕ) (i q : ℕ) : Opnd := ⟨some hm, .entry i q⟩

/-- The range of a scalar read (`v ≤ 1`, or a length `≤ t_i`). -/
def SDesc.maxv (P : GParams) : SDesc → ℕ
  | .len i => P.t i
  | _ => 1

/-- The obligations and the halves of a claimed first difference at `j` between `o1` and `o2`. -/
def diffObl (o1 o2 : Opnd) (j : ℕ) (b1 b2 : Bool) : List Oblig :=
  [.half o1 j b1, .half o2 j b2] ++ (if 2 ≤ j then [.pref o1 o2 (j - 1)] else [])

/-- **Replaying a transcript** along a program: if the claimed outcomes are well formed (every
item in its range: reads within `SDesc.maxv`, indices of first differences in `[1, w]` with two
different claimed bits, hit indices in `[1, t_i]`, gaps `q ≤ m ≤ t_i`) and the program outputs `1`
along them, the list of obligations and the number of bits of the transcript (widths of
`enc:def-transcript`: a comparison outcome of width `w` in `⌈log₂(2w+1)⌉` bits plus two claimed
bits for a first difference, a search outcome in `⌈log₂(2t_i+2)⌉` bits, a length in
`⌈log₂(t_i+1)⌉` bits, the claimed comparisons of a search in `⌈log₂(2w)⌉ + 1 + 2` bits each). -/
noncomputable def replay (P : GParams) (K : KeyData) : Prog → List TItem → Option (List Oblig × ℕ)
  | .out true, [] => some ([], 0)
  | .out _, _ => none
  | .read hm d next, .read v :: rest =>
    if v ≤ d.maxv P then
      (replay P K (next v) rest).map fun r =>
        (.sread hm d v :: r.1, r.2 + (match d with | .len i => Nat.clog 2 (P.t i + 1) | _ => 1))
    else none
  | .cmp o1 o2 next, .eq :: rest =>
    (replay P K (next .eq) rest).map fun r =>
      (.pref o1 o2 (o1.desc.width P K) :: r.1, r.2 + Nat.clog 2 (2 * o1.desc.width P K + 1))
  | .cmp o1 o2 next, .diff j b1 b2 :: rest =>
    if 1 ≤ j ∧ j ≤ o1.desc.width P K ∧ b1 ≠ b2 then
      (replay P K (next (.diff j b1)) rest).map fun r =>
        (diffObl o1 o2 j b1 b2 ++ r.1, r.2 + Nat.clog 2 (2 * o1.desc.width P K + 1) + 2)
    else none
  | .search o hm i next, .hit q :: rest =>
    if 1 ≤ q ∧ q ≤ P.t i then
      (replay P K (next (.hit q)) rest).map fun r =>
        (.pref o (entryOp hm i q) (o.desc.width P K) :: r.1, r.2 + Nat.clog 2 (2 * P.t i + 2))
    else none
  | .search o hm i next, .gap q m :: rest =>
    if q ≤ m ∧ m ≤ P.t i then
      let w := o.desc.width P K
      let cbits := Nat.clog 2 (2 * w) + 1 + 2
      -- the claimed first differences: above the `q`-th entry (if `q ≥ 1`), below the `(q+1)`-th
      -- (if `q < m`)
      match q, decide (q < m), rest with
      | 0, false, rest' =>
        (replay P K (next (.gap 0)) rest').map fun r =>
          (.sread hm (.len i) m :: r.1, r.2 + Nat.clog 2 (2 * P.t i + 2) + Nat.clog 2 (P.t i + 1))
      | 0, true, .diff j b1 b2 :: rest' =>
        if 1 ≤ j ∧ j ≤ w ∧ b1 = false ∧ b2 = true then
          (replay P K (next (.gap 0)) rest').map fun r =>
            (.sread hm (.len i) m :: diffObl o (entryOp hm i 1) j b1 b2 ++ r.1,
              r.2 + Nat.clog 2 (2 * P.t i + 2) + Nat.clog 2 (P.t i + 1) + cbits)
        else none
      | q' + 1, false, .diff j b1 b2 :: rest' =>
        if 1 ≤ j ∧ j ≤ w ∧ b1 = true ∧ b2 = false then
          (replay P K (next (.gap (q' + 1))) rest').map fun r =>
            (.sread hm (.len i) m :: diffObl o (entryOp hm i (q' + 1)) j b1 b2 ++ r.1,
              r.2 + Nat.clog 2 (2 * P.t i + 2) + Nat.clog 2 (P.t i + 1) + cbits)
        else none
      | q' + 1, true, .diff j b1 b2 :: .diff j' b1' b2' :: rest' =>
        if 1 ≤ j ∧ j ≤ w ∧ b1 = true ∧ b2 = false ∧ 1 ≤ j' ∧ j' ≤ w ∧ b1' = false ∧ b2' = true then
          (replay P K (next (.gap (q' + 1))) rest').map fun r =>
            (.sread hm (.len i) m :: diffObl o (entryOp hm i (q' + 1)) j b1 b2 ++
              diffObl o (entryOp hm i (q' + 2)) j' b1' b2' ++ r.1,
              r.2 + Nat.clog 2 (2 * P.t i + 2) + Nat.clog 2 (P.t i + 1) + 2 * cbits)
        else none
      | _, _, _ => none
    else none
  | _, _ => none

section Transcripts

variable {K : KeyData} {P : GParams}

/-- The obligations of a transcript are *locally consistent* with `𝔯` (for the position `𝔭`): the
scalar reads are correct, and at every claimed first difference both operands exist and have the
claimed bits (halves). -/
def LocCons (b : ExtBranch K) (r : ORec K P) (p : Fin K.n × Fin K.n) (obs : List Oblig) : Prop :=
  ∀ ob ∈ obs, match ob with
    | .sread hm d v => evalS r p hm d = some v
    | .half o j bit => ∃ w, evalOp b r p o = some w ∧ w[j - 1]? = some bit
    | .pref _ _ _ => True

/-- The prefix tests of a transcript hold at `𝔯` (a prefix test on an operand that does not exist
is false). -/
def PrefixOK (b : ExtBranch K) (r : ORec K P) (p : Fin K.n × Fin K.n) (obs : List Oblig) : Prop :=
  ∀ ob ∈ obs, match ob with
    | .pref o1 o2 L => ∃ w1 w2, evalOp b r p o1 = some w1 ∧ evalOp b r p o2 = some w2 ∧
        L ≤ w1.length ∧ L ≤ w2.length ∧ w1.take L = w2.take L
    | _ => True

/-- The prefix tests of a list of obligations. -/
def prefTests (obs : List Oblig) : List (Opnd × Opnd × ℕ) :=
  obs.filterMap fun ob => match ob with
    | .pref o1 o2 L => some (o1, o2, L)
    | _ => none

end Transcripts

/-- **enc:transcript.** Tier **M**.

Paper: "For every check program `P` of enc:checkprog and every `𝔯`, the number of locally
consistent transcripts of `P` all of whose prefix tests hold is the output of `P` on `𝔯` (the run of
`P` if it outputs `1`, and none otherwise). A transcript of `P_𝔭` has at most `c_tr λ` bits and at
most `2c_0(h+1)` prefix tests, with `Σ⌈log(2w)⌉ ≤ c_tr λ` over its prefix tests of width `w`;
`c_tr` is a constant."

Formal: for `P = P_𝔭` (`checkProg`), every `KeyData` with `Good`, parameters with `Pos`, exterior
branch, position and `𝔯 ∈ 𝓡_𝔟`: the transcripts `t` with `replay` defined, locally consistent,
with all prefix tests true, number `z_𝔭(𝔯)` (as an extended count). The size bounds: `≤ 2·10(h+1)` prefix tests for every transcript; and for every `c_D` a
constant `c_tr` such that, with the standard parameters and `D ≤ c_D ℓ`, every transcript has at
most `c_tr λ` bits and `Σ⌈log₂(2w)⌉ ≤ c_tr λ` over its prefix tests (`w ≥ 1` their widths).

Deviations. Stated for the program `P_𝔭` (the only one used) rather than every program of the
format; the count is over `Set.encard` (so an infinite set would not satisfy it). The phrase "and
none otherwise" (no such transcript when the output is `0`) is the count `0`. -/
def TranscriptM : Prop :=
  (∀ (K : KeyData) (P : GParams), K.Good → P.Pos → ∀ b ∈ extBranches K P, ∀ p ∈ G0 P b,
    ∀ r ∈ recs (P := P) b,
      {t : List TItem | ∃ obs bits, replay P K (checkProg P) t = some (obs, bits) ∧
        LocCons b r p obs ∧ PrefixOK b r p obs}.encard = (zbit b r p : ℕ∞) ∧
      ∀ t obs bits, replay P K (checkProg P) t = some (obs, bits) →
        (prefTests obs).length ≤ 2 * 10 * (P.h + 1)) ∧
  ∀ cD : ℝ, ∃ ctr : ℕ, ∀ (K : KeyData) (ℓ N : ℕ), K.Good → 1 ≤ ℓ → (K.D : ℝ) ≤ cD * ℓ →
    let P := GParams.std ℓ N
    ∀ t obs bits, replay P K (checkProg P) t = some (obs, bits) →
      bits ≤ ctr * P.lam ∧
      ((prefTests obs).map fun e => Nat.clog 2 (2 * e.2.2)).sum ≤ ctr * P.lam

/-! ## G.2: numbers (`tab:enc-numbers-G` and the quantities of `enc:locality` they use) -/

/-- The constants of Part G that the construction uses and that the paper leaves as "a constant":
`c_tr` (`enc:transcript`), `c_I` (routing), `c_id` (relative names), `c_L` (instruction lists) and
`c_W` (`enc:payload`). -/
structure GConsts where
  /-- `c_tr`. -/
  ctr : ℕ
  /-- `c_I`. -/
  cI : ℕ
  /-- `c_id`. -/
  cid : ℕ
  /-- `c_L`. -/
  cL : ℕ
  /-- `c_W`. -/
  cW : ℕ

section Numbers

variable (K : KeyData) (P : GParams)

/-- `⌊n/P_i⌋`. -/
def nP (i : ℕ) : ℕ := K.n / P.Pp i

/-- `m_ret = Σ_{i<h} (2t_i+2)⌊n/P_i⌋`. -/
def mRet : ℕ := ∑ i ∈ range P.h, (2 * P.t i + 2) * nP K P i

/-- `m_host = Σ_{i<h} 2·4^i (2t_i+2)⌊n/P_i⌋`. -/
def mHost : ℕ := ∑ i ∈ range P.h, 2 * 4 ^ i * (2 * P.t i + 2) * nP K P i

/-- `V_max = n + 2(m_ret + r')`. -/
def Vmax : ℕ := K.n + 2 * (mRet K P + K.r')

/-- `M_tr = 3(m_ret + r') + n - 1`. -/
def Mtr : ℕ := 3 * (mRet K P + K.r') + K.n - 1

/-- `m_tot = n + 2r' + m_host`. -/
def mTot : ℕ := K.n + 2 * K.r' + mHost K P

/-- `V^pot_max = n + 2r' + 4n Σ_{i<h} t_i (2Δ_s+1)^{2·4^i}`. -/
def VpotMax : ℕ := K.n + 2 * K.r' + 4 * K.n * ∑ i ∈ range P.h, P.t i * (2 * P.Δs + 1) ^ (2 * 4 ^ i)

/-- `w_ν^G = ⌈log₂(V^pot_max + 1)⌉`. -/
def wNu : ℕ := Nat.clog 2 (VpotMax K P + 1)

/-- `λ_ν^G = ⌈log₂(2 w_ν^G)⌉`. -/
def lamNu : ℕ := Nat.clog 2 (2 * wNu K P)

/-- `e_i = 1 + (4t_i+8) 4^i ⌈log₂(4Δ_s+2)⌉`. -/
def eRec (i : ℕ) : ℕ := 1 + (4 * P.t i + 8) * 4 ^ i * Nat.clog 2 (4 * P.Δs + 2)

/-- `H_rec = Σ_{i<h} e_i⌊n/P_i⌋ + (m_ret+r')⌈log₂(2D)⌉ + 2n⌈log₂(D+1)⌉ + ⌈V_max log₂ 3⌉`. -/
noncomputable def Hrec : ℕ :=
  (∑ i ∈ range P.h, eRec P i * nP K P i) + (mRet K P + K.r') * Nat.clog 2 (2 * K.D) +
    2 * K.n * Nat.clog 2 (K.D + 1) + ⌈(Vmax K P : ℝ) * Real.logb 2 3⌉₊

variable {K P}

/-- `H_𝔟 = H_rec + k_*⌈log₂(M_0+1)⌉`. -/
noncomputable def Hb (b : ExtBranch K) : ℕ := Hrec K P + P.kstar * Nat.clog 2 (M0 P b + 1)

/-- `n_rw = 3(H_𝔟+2)` if `M_0 ≥ k_*`, else `0`. -/
noncomputable def nrw (b : ExtBranch K) : ℕ := if P.kstar ≤ M0 P b then 3 * (Hb (P := P) b + 2) else 0

/-- `⌈M_0/k_*⌉`, the number of pairs of a candidate row. -/
def dc (b : ExtBranch K) : ℕ := (M0 P b + P.kstar - 1) / P.kstar

/-- `L_max = n_rw ⌈M_0/k_*⌉`. -/
noncomputable def Lmax (b : ExtBranch K) : ℕ := nrw (P := P) b * dc (P := P) b

/-- `ld_max = 2 + ⌈log₂ M_0⌉ + ⌈3n_rw/k_*⌉`. -/
noncomputable def ldMax (b : ExtBranch K) : ℕ :=
  2 + Nat.clog 2 (M0 P b) + (3 * nrw (P := P) b + P.kstar - 1) / P.kstar

/-- The numbers of `tab:enc-numbers-G` for `𝔟`, `μ'` and the constant `c_tr`. -/
structure Nums where
  /-- `H'_𝔟 = H_𝔟 + μ'`. -/
  H' : ℕ
  /-- `R_tr`. -/
  Rtr : ℕ
  /-- `Q'`. -/
  Q' : ℕ
  /-- `Y_max`. -/
  Ymax : ℕ
  /-- `q_max`. -/
  qmax : ℕ
  /-- `H_pf`. -/
  Hpf : ℕ
  /-- `M_pf`. -/
  Mpf : ℕ
  /-- `R_pf`. -/
  Rpf : ℕ
  /-- `E_G`. -/
  EG : ℕ
  /-- `K_G`. -/
  KG : ℕ

/-- **The numbers of `tab:enc-numbers-G`**, computed from `𝔟` and `μ'` (and `c_tr`), with
`c_0 = 10`: `R_tr = 2(H'+4M_tr+4)`, `Q' = R_tr + M_tr λ_ν^G`, `Y_max = H' + n_rw + Q'`,
`q_max = k_*-1+Y_max`, `H_pf = H' + 2R_tr + M_tr(λ_ν^G+3) + 2Y_max +
⌈Y_max log₂(e(L_max+Y_max)/Y_max)⌉ + q_max(c_tr λ+1)`, `M_pf = 2c_0(h+1)q_max`,
`R_pf = 2(H_pf+4M_pf+4)`, `E_G = Q' + R_pf + q_max c_tr λ`,
`K_G = H_pf + 2R_tr + M_tr(2λ_ν^G+1) + 3R_pf + 2q_max c_tr λ + M_pf`. -/
noncomputable def nums (ctr : ℕ) (b : ExtBranch K) (μ' : ℕ) : Nums :=
  let H' := Hb (P := P) b + μ'
  let Rtr := 2 * (H' + 4 * Mtr K P + 4)
  let Q' := Rtr + Mtr K P * lamNu K P
  let Ymax := H' + nrw (P := P) b + Q'
  let qmax := P.kstar - 1 + Ymax
  let Hpf := H' + 2 * Rtr + Mtr K P * (lamNu K P + 3) + 2 * Ymax +
    ⌈(Ymax : ℝ) * Real.logb 2 (Real.exp 1 * ((Lmax (P := P) b : ℝ) + Ymax) / Ymax)⌉₊ +
    qmax * (ctr * P.lam + 1)
  let Mpf := 2 * 10 * (P.h + 1) * qmax
  let Rpf := 2 * (Hpf + 4 * Mpf + 4)
  ⟨H', Rtr, Q', Ymax, qmax, Hpf, Mpf, Rpf, Q' + Rpf + qmax * ctr * P.lam,
    Hpf + 2 * Rtr + Mtr K P * (2 * lamNu K P + 1) + 3 * Rpf + 2 * qmax * ctr * P.lam + Mpf⟩

end Numbers

/-! ## enc:def-rows and enc:rows -/

section Rows

variable {K : KeyData} {P : GParams}

/-- A row: a set of positions. -/
abbrev Row (K : KeyData) := Finset (Fin K.n × Fin K.n)

/-- `𝔯` passes the row `ς`: `Σ_{𝔭∈ς} z_𝔭(𝔯)` is even. -/
def Passes (b : ExtBranch K) (r : ORec K P) (ς : Row K) : Prop := Even (∑ p ∈ ς, zbit b r p)

open Classical in
/-- The trial count `C(𝒮) = Σ binom(|z(𝔯)|, k_*)` over the `𝔯 ∈ 𝓡_𝔟` passing every row of `𝒮`
(a list of rows, repetitions allowed). -/
noncomputable def trialCount (b : ExtBranch K) (S : List (Row K)) : ℕ :=
  ∑ r ∈ (recs (P := P) b).filter (fun r => ∀ ς ∈ S, Passes b r ς), (zcount b r).choose P.kstar

/-- The load `ld(𝔭)` of a position: the number of entries of `𝒮` containing it. -/
def load (S : List (Row K)) (p : Fin K.n × Fin K.n) : ℕ := S.countP fun ς => decide (p ∈ ς)

/-- The positions of `G_0^𝔟` in a fixed order (by the pair of indices). -/
noncomputable def posList (b : ExtBranch K) : List (Fin K.n × Fin K.n) :=
  (G0 P b).toList.mergeSort fun p q => decide ((p.1 : ℕ) * K.n + p.2 ≤ (q.1 : ℕ) * K.n + q.2)

/-- A candidate: `⌈M_0/k_*⌉` pairs of a position (an index into `posList`) and a coefficient. -/
abbrev Cand (b : ExtBranch K) := Fin (dc (P := P) b) → Fin (M0 P b) × Bool

/-- The candidate row: the positions of odd total coefficient. -/
noncomputable def candRow (b : ExtBranch K) (c : Cand (P := P) b) : Row K := by
  classical
  exact (G0 P b).filter fun p =>
    Odd ((univ.filter fun j => ((posList (P := P) b)[(c j).1.1]? = some p) ∧ (c j).2 = true).card)

/-- `Φ_rw(𝒮 ∪ {ς})` with `𝒮` and the candidate row `ς`:
`(4/3)^{|𝒮|+1} C(𝒮∪{ς})/2^{H_𝔟} + Σ_𝔭 2^{ld(𝔭)} / (M_0(1+2/k_*)^{|𝒮|+1})`. -/
noncomputable def phiRw (b : ExtBranch K) (S : List (Row K)) (ς : Row K) : ℚ :=
  let S' := S ++ [ς]
  (4 / 3 : ℚ) ^ (S.length + 1) * (trialCount (P := P) b S' : ℚ) / 2 ^ Hb (P := P) b +
    (∑ p ∈ G0 P b, (2 : ℚ) ^ load S' p) / ((M0 P b : ℚ) * (1 + 2 / (P.kstar : ℚ)) ^ (S.length + 1))

/-- One step of the procedure of `enc:rows`: append the candidate row minimising `Φ_rw`, ties
broken in the fixed order of the candidates (`Finset.univ.toList`). -/
noncomputable def rowStep (b : ExtBranch K) (S : List (Row K)) : List (Row K) :=
  match ((univ : Finset (Cand (P := P) b)).toList.argmin fun c => phiRw (P := P) b S (candRow (P := P) b c)) with
  | some c => S ++ [candRow (P := P) b c]
  | none => S

/-- **The rows `𝒮_𝔟`** of `enc:rows`: `n_rw` steps from the empty list. -/
noncomputable def rowsOf (b : ExtBranch K) : List (Row K) := (rowStep (P := P) b)^[nrw (P := P) b] []

/-- The sets of rows evaluated by the procedure: `𝒮_j ∪ {ς}` for `j < n_rw` and every candidate. -/
noncomputable def evaluated (b : ExtBranch K) : Set (List (Row K)) :=
  {S | ∃ j < nrw (P := P) b, ∃ c : Cand (P := P) b,
    S = (rowStep (P := P) b)^[j] [] ++ [candRow (P := P) b c]}

end Rows

/-- **enc:rows.** Tier **M**.

Paper: "Let `n_rw = 3(H_𝔟+2)` if `M_0 ≥ k_*` and `n_rw = 0` otherwise. Starting from `𝒮 = ∅`, add
`n_rw` times the candidate row `ς` minimising `Φ_rw(𝒮∪{ς}) = (4/3)^{|𝒮|+1} C(𝒮∪{ς})/2^{H_𝔟} +
Σ_𝔭 2^{ld(𝔭)}/(M_0(1+2/k_*)^{|𝒮|+1})`, loads taken in `𝒮∪{ς}` and ties broken in a fixed order. The
resulting `n_rw` rows `𝒮_𝔟` satisfy: (a) every `𝔯 ∈ 𝓡_𝔟` passing them has `|z(𝔯)| < k_*`; (b) every
`𝔯` with `z(𝔯) = 0` passes them; (c) every row has at most `⌈M_0/k_*⌉` positions, and every load,
in `𝒮_𝔟` and in every set `𝒮∪{ς}` evaluated, is at most
`ld_max = 2 + ⌈log₂M_0⌉ + ⌈3n_rw/k_*⌉ = O(ℓλ)`. The procedure evaluates `C` on at most
`n_rw(2M_0)^{⌈M_0/k_*⌉} = 2^{ℓ^{O(1)}}` sets of at most `n_rw` rows."

Formal: (a)-(c) and the count of evaluations for every `KeyData` with `Good`, parameters with
`Pos` and exterior branch; the orders `O(ℓλ)` and `2^{ℓ^{O(1)}}` for the standard parameters, for
every `KeyData` meeting the scale hypotheses `n ≤ 2N+1`, `r' ≤ c_K N`, `D ≤ c_K ℓ`,
`ℓ = ℓ(N)`, `N ≥ 1` (constants after `c_K`). The candidates are the functions
`Fin ⌈M_0/k_*⌉ → Fin M_0 × Bool`, `(2M_0)^{⌈M_0/k_*⌉}` of them. -/
def RowsM : Prop :=
  (∀ (K : KeyData) (P : GParams), K.Good → P.Pos → ∀ b ∈ extBranches K P,
    (rowsOf (P := P) b).length = nrw (P := P) b ∧
    (∀ r ∈ recs (P := P) b, (∀ ς ∈ rowsOf (P := P) b, Passes b r ς) → zcount b r < P.kstar) ∧
    (∀ r ∈ recs (P := P) b, zcount b r = 0 → ∀ ς ∈ rowsOf (P := P) b, Passes b r ς) ∧
    (∀ ς ∈ rowsOf (P := P) b, ς.card ≤ dc (P := P) b) ∧
    (∀ p, load (rowsOf (P := P) b) p ≤ ldMax (P := P) b) ∧
    (∀ S ∈ evaluated (P := P) b, S.length ≤ nrw (P := P) b ∧ ∀ p, load S p ≤ ldMax (P := P) b) ∧
    Fintype.card (Cand (P := P) b) ≤ (2 * M0 P b) ^ dc (P := P) b) ∧
  ∀ cK : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ (K : KeyData) (N : ℕ), K.Good → 1 ≤ N →
    (K.n : ℝ) ≤ 2 * N + 1 → (K.r' : ℝ) ≤ cK * N → (K.D : ℝ) ≤ cK * ell N →
    let P := GParams.std (ell N) N
    ∀ b ∈ extBranches K P,
      (ldMax (P := P) b : ℝ) ≤ c * ell N * lam N ∧
      ((nrw (P := P) b * (2 * M0 P b) ^ dc (P := P) b : ℕ) : ℝ) ≤ 2 ^ ((ell N : ℝ) ^ c)

/-! ## enc:marks and enc:parity -/

/-- **enc:marks.** Tier **M**.

Paper: "For `z ∈ {0,1}^{M_0}` with `|z| < k_*`, `Σ_𝓜 (-1)^{|𝓜|} = 1[z = 0]` over the mark sets
`𝓜 ⊆ {𝔭 : z_𝔭 = 1}` with `|𝓜| < k_*`; for every `z`, the number of such `𝓜` with `|𝓜| = k_*` is
`binom(|z|, k_*)`."

Formal: positions `Fin M_0`, `z : Fin M_0 → Bool`. Deviations: none. -/
def MarksM : Prop :=
  ∀ (M0 kstar : ℕ) (z : Fin M0 → Bool),
    let W := univ.filter fun p => z p = true
    (W.card < kstar →
      ∑ M ∈ W.powerset.filter (fun M => M.card < kstar), (-1 : ℤ) ^ M.card =
        if ∀ p, z p = false then 1 else 0) ∧
    (W.powerset.filter fun M => M.card = kstar).card = W.card.choose kstar

/-- The coefficient `c(Y)` of the parity expansion: `1` for `Y = ∅`, `(-1)^{|Y|} 2^{|Y|-1}`
otherwise. -/
def parC (k : ℕ) : ℤ := if k = 0 then 1 else (-1) ^ k * 2 ^ (k - 1)

/-- **enc:parity.** Tier **M**.

Paper: "For a row `ς` and `z ∈ {0,1}^{M_0}`, `1[Σ_{𝔭∈ς} z_𝔭 even] = 1 + Σ_{∅≠Y⊆ς}
(-1)^{|Y|} 2^{|Y|-1} Π_{𝔭∈Y} z_𝔭`. In the product over the rows of a set `𝒮`, the coefficient of a
choice `(Y_ς)_{ς∈𝒮}` is `±2^{Σ_ς(|Y_ς|-1)_+}`, where `(x)_+ = max{x,0}`; it is divisible by
`2^{Σ_ς|Y_ς| - |𝒮|}` whenever `Σ_ς|Y_ς| ≥ |𝒮|`."

Formal: positions of any finite type; a set of rows is a list; the product over its entries
expands as the sum over the choices `Y_k ⊆ ς_k` (one per entry) of `Π_k c(Y_k) Π_{𝔭∈Y_k} z_𝔭`, and
`|Π_k c(|Y_k|)| = 2^{Σ(|Y_k|-1)_+}` with the divisibility. Deviations: none. -/
def ParityM : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (z : α → Bool),
    (∀ ς : Finset α,
      (if Even ((ς.filter fun p => z p = true).card) then (1 : ℤ) else 0) =
        1 + ∑ Y ∈ ς.powerset.filter (fun Y => Y.Nonempty),
          (-1) ^ Y.card * 2 ^ (Y.card - 1) * ∏ p ∈ Y, (if z p then (1 : ℤ) else 0)) ∧
    ∀ S : List (Finset α),
      (S.map fun ς => if Even ((ς.filter fun p => z p = true).card) then (1 : ℤ) else 0).prod =
        ∑ Y ∈ Fintype.piFinset (fun k : Fin S.length => (S.get k).powerset),
          ∏ k, (parC (Y k).card * ∏ p ∈ Y k, (if z p then (1 : ℤ) else 0)) ∧
      ∀ Y : Fin S.length → Finset α,
        |∏ k, parC (Y k).card| = 2 ^ (∑ k, ((Y k).card - 1)) ∧
        (S.length ≤ ∑ k, (Y k).card →
          (2 : ℤ) ^ ((∑ k, (Y k).card) - S.length) ∣ ∏ k, parC (Y k).card)


/-! ## enc:def-terms (trial terms) and enc:trial-sum -/

section Trial

variable {K : KeyData} {P : GParams}

/-- The first `L` bits of a word, as a function on `Fin L` (padded with `false`). -/
def wordFin (L : ℕ) (w : List Bool) : Fin L → Bool := fun j => w.getD j false

/-- The evaluation checks of a code `κ` at a prefix test `(o₁, o₂, L)` at `𝔯` and `𝔭`: both
operands exist, have at least `L` bits, and the code's check holds on the first `L` bits of each
(`enc:def-transcript`: a prefix test on an operand that does not exist is false). -/
def codeChecks (b : ExtBranch K) (r : ORec K P) (p : Fin K.n × Fin K.n)
    (e : Opnd × Opnd × ℕ) (κ : Codes.Code) : Prop :=
  ∃ w1 w2, evalOp b r p e.1 = some w1 ∧ evalOp b r p e.2.1 = some w2 ∧
    e.2.2 ≤ w1.length ∧ e.2.2 ≤ w2.length ∧
    κ.check e.2.2 (wordFin e.2.2 w1) ∧ κ.check e.2.2 (wordFin e.2.2 w2)

/-- The exponent of a code: `ρ' + λ_w` if `ρ' < w`, else `0` (its coefficient is
`±2^{-exponent}`). -/
def codeExpo (w : ℕ) (κ : Codes.Code) : ℕ :=
  if κ.rho' < w then κ.rho' + Codes.lamW w else 0

/-- The data at a requested position: a transcript and one code per prefix test of it (in the order
of `prefTests`). -/
structure ReqData where
  /-- The transcript. -/
  tr : List TItem
  /-- The prefix codes. -/
  codes : List Codes.Code

/-- A **trial term** for a list `S` of rows (`enc:def-terms`), before its conditions: a record,
a mark set, sets `Y_k ⊆ ς_k` (one per entry of `S`), and the data at every requested position
`Req = 𝓜 ∪ ⋃ Y_k`. -/
structure TrialTerm (K : KeyData) (P : GParams) (S : List (Row K)) where
  /-- `𝔯`. -/
  r : ORec K P
  /-- The mark set. -/
  M : Finset (Fin K.n × Fin K.n)
  /-- The selected sets. -/
  Y : Fin S.length → Finset (Fin K.n × Fin K.n)
  /-- The data at the requested positions. -/
  req : (p : Fin K.n × Fin K.n) → p ∈ M ∪ univ.biUnion Y → ReqData

/-- The requested positions of a trial term. -/
def TrialTerm.Req {S : List (Row K)} (τ : TrialTerm K P S) : Finset (Fin K.n × Fin K.n) :=
  τ.M ∪ univ.biUnion τ.Y

/-- The conditions of a trial term for `S` (`enc:def-terms`), with the trial caps for the number
`Rpf0 = R^0_pf`: `𝔯 ∈ 𝓡_𝔟`, `|𝓜| = k_*` with `𝓜 ⊆ G_0^𝔟`, `Y_k ⊆ ς_k`, at every requested
position a transcript of `P_𝔭` (replay defined) locally consistent with `𝔯` and one valid code per
prefix test, of the test's width; trial (K2) `Σ|Y_k| ≤ H_𝔟 + |S|`; trial (K3) total grade of
the prefix codes `≤ R^0_pf`. -/
def TrialTerm.Cond (b : ExtBranch K) (S : List (Row K)) (Rpf0 : ℕ) (τ : TrialTerm K P S) : Prop :=
  τ.r ∈ recs (P := P) b ∧ τ.M.card = P.kstar ∧ τ.M ⊆ G0 P b ∧
  (∀ k, τ.Y k ⊆ S.get k) ∧
  (∀ p (h : p ∈ τ.Req), ∃ obs bits, replay P K (checkProg P) (τ.req p h).tr = some (obs, bits) ∧
    LocCons b τ.r p obs ∧ (τ.req p h).codes.length = (prefTests obs).length ∧
    ∀ j : Fin (prefTests obs).length, ∀ κ, (τ.req p h).codes[j.1]? = some κ →
      κ.Valid ((prefTests obs).get j).2.2) ∧
  ∑ k, (τ.Y k).card ≤ Hb (P := P) b + S.length ∧
  ∑ p ∈ τ.Req.attach, ((τ.req p.1 p.2).codes.map Codes.Code.ρ).sum ≤ Rpf0

/-- A trial term is **valid** if every evaluation check of every prefix code holds. -/
def TrialTerm.Valid (b : ExtBranch K) {S : List (Row K)} (τ : TrialTerm K P S) : Prop :=
  ∀ p (h : p ∈ τ.Req), ∀ obs bits, replay P K (checkProg P) (τ.req p h).tr = some (obs, bits) →
    ∀ j : Fin (prefTests obs).length, ∀ κ, (τ.req p h).codes[j.1]? = some κ →
      codeChecks b τ.r p ((prefTests obs).get j) κ

/-- The prefix tests at a requested position, paired with their codes. -/
noncomputable def TrialTerm.tests {S : List (Row K)} (τ : TrialTerm K P S) (p) (h : p ∈ τ.Req) :
    List ((Opnd × Opnd × ℕ) × Codes.Code) :=
  match replay P K (checkProg P) (τ.req p h).tr with
  | some (obs, _) => (prefTests obs).zip (τ.req p h).codes
  | none => []

/-- The **case** `(σ, E)` of a trial term: the coefficient is the product of the parity
coefficients `±2^{(|Y_k|-1)_+}` (`enc:parity`, sign `(-1)^{|Y_k|}`) and the code coefficients
`±2^{-expo}`, with sign `+1` for `𝓜`; so `σ` is the product of the signs and
`E = Σ expo - Σ(|Y_k|-1)_+`. -/
noncomputable def TrialTerm.case {S : List (Row K)} (τ : TrialTerm K P S) : ℤ × ℤ :=
  let sgnY : ℤ := ∏ k, (-1) ^ (τ.Y k).card
  let sgnC : ℤ := ∏ p ∈ τ.Req.attach,
    ((τ.tests p.1 p.2).map fun e => if e.2.plus then (1 : ℤ) else -1).prod
  let ex : ℤ := ∑ p ∈ τ.Req.attach, ((τ.tests p.1 p.2).map fun e => codeExpo e.1.2.2 e.2).sum
  (sgnY * sgnC, ex - ∑ k, (((τ.Y k).card - 1 : ℕ) : ℤ))

/-- `N^tr_{σ,E}`: the number of valid trial terms of case `(σ, E)`. -/
noncomputable def Ntr (b : ExtBranch K) (S : List (Row K)) (Rpf0 : ℕ) (σE : ℤ × ℤ) : ℕ :=
  {τ : TrialTerm K P S | τ.Cond b S Rpf0 ∧ τ.Valid b ∧ τ.case = σE}.ncard

/-- The sets of rows that `enc:trial-sum` covers: at most `n_rw` rows of positions of `G_0^𝔟`, of
at most `⌈M_0/k_*⌉` positions each, with loads at most `ld_max`. -/
def RowHyp (b : ExtBranch K) (S : List (Row K)) : Prop :=
  S.length ≤ nrw (P := P) b ∧ (∀ ς ∈ S, ς ⊆ G0 P b ∧ ς.card ≤ dc (P := P) b) ∧
  ∀ p, load S p ≤ ldMax (P := P) b

/-- The bound of `enc:transcript` for a constant `c_tr`, at `K` and `P`. -/
def TrBound (K : KeyData) (P : GParams) (ctr : ℕ) : Prop :=
  ∀ t obs bits, replay P K (checkProg P) t = some (obs, bits) →
    bits ≤ ctr * P.lam ∧ ((prefTests obs).map fun e => Nat.clog 2 (2 * e.2.2)).sum ≤ ctr * P.lam

end Trial

/-- **enc:trial-sum.** Tier **M**.

Paper: "For every set `𝒮` of at most `n_rw` rows of at most `⌈M_0/k_*⌉` positions each and with
loads at most `ld_max`, `C(𝒮) = ⌊Σ_{(σ,E)} σ2^{-E}N^tr_{σ,E}⌉ mod 2^{H_𝔟+1}`. Every case has
`-Y^0_max ≤ E ≤ E^0_G`, `0 ≤ N^tr_{σ,E} < 2^{K^0_G}`, and a trial term has at most `q^0_max`
requested positions and transcripts and prefix codes within the bounds of enc:final-sum at
`μ' = 0`."

Formal: for every constant `c_tr` meeting the transcript bound (`TrBound`, the conclusion of
`enc:transcript`), every `KeyData` with `Good`, parameters with `Pos`, exterior branch and list of
rows with `RowHyp`, the numbers taken from `nums c_tr b 0`: (i) the sum over the cases with valid
trial terms (a finite set, by (ii)) of `σ2^{-E}N^tr_{σ,E}` lies within `1/16` of an integer
congruent to `C(𝒮)` modulo `2^{H_𝔟+1}`, and its rounding reduced modulo `2^{H_𝔟+1}` is `C(𝒮)`;
(ii) every valid trial term has `-Y^0_max ≤ E ≤ E^0_G`, at most `q^0_max` requested positions, and
every `N^tr_{σ,E} < 2^{K^0_G}`; (iii) a single prefix code has at most `6·max{w_h, D}` bits,
`w_h` the largest descriptor width `max_d Desc.width`, written here as the width of the test
(at most `max{w_h, D}` by enc:checkprog).

Deviations. The sum over cases is written over the finite set `cases` of pairs
`σ ∈ {±1}`, `-Y^0_max ≤ E ≤ E^0_G` (justified by (ii)). The bit bounds "within the bounds of
enc:final-sum" in `O(·)` form are stated with the final terms (Batch 8c); here the exact bound on
the number of requested positions and on one code. `1/16` is the error the proof establishes
(the statement's rounding needs `< 1/2`). -/
def TrialSumM : Prop :=
  ∀ (ctr : ℕ) (K : KeyData) (P : GParams), K.Good → P.Pos → TrBound K P ctr →
    ∀ b ∈ extBranches K P, ∀ S : List (Row K), RowHyp (P := P) b S →
      let nm := nums (P := P) ctr b 0
      let cases : Finset (ℤ × ℤ) :=
        ({1, -1} : Finset ℤ) ×ˢ Finset.Icc (-(nm.Ymax : ℤ)) nm.EG
      let tot : ℚ := ∑ σE ∈ cases, (σE.1 : ℚ) * (2 : ℚ) ^ (-σE.2) * (Ntr (P := P) b S nm.Rpf σE : ℚ)
      ((∃ m : ℤ, |tot - ((trialCount (P := P) b S : ℚ) + 2 ^ (Hb (P := P) b + 1) * m)| ≤ 1 / 16) ∧
        round tot % 2 ^ (Hb (P := P) b + 1) = (trialCount (P := P) b S : ℤ)) ∧
      (∀ τ : TrialTerm K P S, τ.Cond b S nm.Rpf → τ.Valid b →
        τ.case ∈ cases ∧ τ.Req.card ≤ nm.qmax ∧
        ∀ p h, ∀ e ∈ τ.tests p h, e.2.bits e.1.2.2 ≤ 6 * e.1.2.2) ∧
      ∀ σE, Ntr (P := P) b S nm.Rpf σE < 2 ^ nm.KG

end G

end PaperII.Batch8
