module

public import RingCSP.Cont.KDefs
public import QueryMachines.CombDefs

@[expose] public section

namespace RingCSP.Cont

open Groundwork QueryMachines

/-! ## Sets as lists -/

/-- A finite set of naturals as its increasing list. -/
def sortL (T : Finset ℕ) : List ℕ := T.sort (· ≤ ·)

/-- The membership oracle of `mem` on lists (every query is answered). -/
def memO (mem : Finset ℕ → Bool) (q : List ℕ) : Option Bool := some (mem q.toFinset)

/-! ## The depth-first listing as a query machine

State: `((u, ℓ), stack, acc, pending, done)`. A frame `(S, x)` of the stack: the member `S`
(increasing list) whose children `S ++ [x']`, `x ≤ x' < u`, are still to be tried. `pending`
is the query waiting for its answer. The first query is `[]` (is `∅` a member?). -/

/-- The state of the listing machine. -/
abbrev DfsSt : Type :=
  (ℕ × ℕ) × List (List ℕ × ℕ) × List (List ℕ) × Option (List ℕ) × Bool

/-- Start: ask whether `∅` is a member. -/
def dfsInit (p : ℕ × ℕ) : DfsSt := (p, [], [], some [], false)

/-- An own step (no query pending): stop on an empty stack; pop a frame that is exhausted
(`x ≥ u`) or full (`|S| ≥ ℓ`); otherwise ask for the child `S ++ [x]`. -/
def dfsStep (s : DfsSt) : DfsSt :=
  match s.2.1 with
  | [] => (s.1, [], s.2.2.1, none, true)
  | (S, x) :: rest =>
    if s.1.1 ≤ x ∨ s.1.2 ≤ S.length then (s.1, rest, s.2.2.1, none, false)
    else (s.1, (S, x) :: rest, s.2.2.1, some (S ++ [x]), false)

/-- The answer `v` to the pending query. Empty stack: the root query (`∅`). Otherwise the child
`S ++ [x]` of the top frame: if it is a member, list it and descend into it. -/
def dfsResume (s : DfsSt) (v : Bool) : DfsSt :=
  match s.2.1 with
  | [] => if v then (s.1, [([], 0)], [[]], none, false) else (s.1, [], [], none, true)
  | (S, x) :: rest =>
    if v then (s.1, (S ++ [x], x + 1) :: (S, x + 1) :: rest, s.2.2.1 ++ [S ++ [x]], none, false)
    else (s.1, (S, x + 1) :: rest, s.2.2.1, none, false)

/-- Halted with the listing once `done`. -/
def dfsOut (s : DfsSt) : Option (List (List ℕ)) := if s.2.2.2.2 then some s.2.2.1 else none

/-- The pending query (none once `done`). -/
def dfsAsk (s : DfsSt) : Option (List ℕ) := if s.2.2.2.2 then none else s.2.2.2.1

/-- The depth-first listing machine: input `(u, ℓ)`, result `(dfsList u ℓ mem).map sortL`
against the oracle `memO mem`. -/
def dfsQM : QueryMachine (List ℕ) Bool (ℕ × ℕ) (List (List ℕ)) where
  σ := DfsSt
  init := dfsInit
  step := dfsStep
  out := dfsOut
  ask := dfsAsk
  resume := dfsResume

/-! ## Algorithm 1 on a listing (pure)

`L` lists `𝒮_{≤ℓ}` (sets as lists). Sets `F`, `R`, `S` are lists (only their elements matter). -/

/-- `t` is (as a set) one of the listed sets. -/
def memL (L : List (List ℕ)) (t : List ℕ) : Bool :=
  L.any fun T => T.all (fun y => t.contains y) && t.all (fun y => T.contains y)

/-- The active elements `x < u`, `x ∉ F ∪ R`, `F ∪ {x}` listed. -/
def activeL (u : ℕ) (L : List (List ℕ)) (F R : List ℕ) : List ℕ :=
  (List.range u).filter fun x => !F.contains x && !R.contains x && memL L (x :: F)

/-- `deg(v)`: the listed sets containing `F ∪ {v}` and disjoint from `R`. -/
def degL (L : List (List ℕ)) (F R : List ℕ) (v : ℕ) : ℕ :=
  (L.filter fun T => (v :: F).all (fun y => T.contains y) && !T.any (fun y => R.contains y)).length

/-- The least active element of least degree. -/
def chooseL (u : ℕ) (L : List (List ℕ)) (F R : List ℕ) : Option ℕ :=
  (List.range u).find? fun v => (activeL u L F R).contains v &&
    (activeL u L F R).all fun x => decide (degL L F R v ≤ degL L F R x)

/-- One round of Algorithm 1 on input `S` (state `(F, R)`). -/
def fgStepL (u ℓ d : ℕ) (L : List (List ℕ)) (S : List ℕ) (st : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  if ℓ * d < (activeL u L st.1 st.2).length then
    match chooseL u L st.1 st.2 with
    | some v => if S.contains v then (v :: st.1, st.2) else (st.1, v :: st.2)
    | none => st
  else st

/-- `u` rounds from `F = R = []` (as a fold, for the polynomial-time proof). -/
def fgRunL (u ℓ d : ℕ) (L : List (List ℕ)) (S : List ℕ) : List ℕ × List ℕ :=
  (List.range u).foldl (fun st _ => fgStepL u ℓ d L S st) ([], [])

/-- The container `F ∪ A` of the run on `S`. -/
def contOfL (u ℓ d : ℕ) (L : List (List ℕ)) (S : List ℕ) : List ℕ :=
  (fgRunL u ℓ d L S).1 ++ activeL u L (fgRunL u ℓ d L S).1 (fgRunL u ℓ d L S).2

/-- The containers of the listed sets of size `≤ ℓ − 1`, in the order of the listing. -/
def contsL (u ℓ d : ℕ) (L : List (List ℕ)) : List (List ℕ) :=
  (L.filter fun X => decide (X.length ≤ ℓ - 1)).map (contOfL u ℓ d L)

/-- The specification of the list of containers: `contOf` on the members of size `≤ ℓ − 1`, in
the order of `dfsList`. -/
def contsSpec (u ℓ d : ℕ) (mem : Finset ℕ → Bool) : List (Finset ℕ) :=
  ((dfsList u ℓ mem).filter fun X => decide (X.card ≤ ℓ - 1)).map (contOf u ℓ d mem)

/-! ## The machines -/

/-- The container query machine: input `(u, ℓ, d)`; listing, then `contsL` in one step. -/
def contQM : QueryMachine (List ℕ) Bool (ℕ × ℕ × ℕ) (List (List ℕ)) :=
  QueryMachine.bind (QueryMachine.mapIn (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1)) dfsQM)
    (QueryMachine.lift (Stepped.ofFun fun q : (ℕ × ℕ × ℕ) × List (List ℕ) =>
      contsL q.1.1 q.1.2.1 q.1.2.2 q.2))

/-- The container machine with membership answered by the step machine `O` on
`(context, query)`. -/
def contM {C : Type} [HasSize C] (O : Stepped (C × List ℕ) Bool) :
    Stepped (C × (ℕ × ℕ × ℕ)) (List (List ℕ)) :=
  contQM.plug O

/-- The body input of the fold: the context and the container number `y`. -/
def bodyIn {C : Type} (q : ((C × (ℕ × ℕ × ℕ)) × List (List ℕ)) × ℕ) : C × List ℕ :=
  (q.1.1.1, q.1.2.getD q.2 [])

/-- The containers, then the body `B` on each container (in order), the results folded by `g`
from `c₀ context`. -/
def contFoldM {C β γ : Type} [HasSize C] [HasSize γ] (O : Stepped (C × List ℕ) Bool)
    (B : Stepped (C × List ℕ) β) (g : γ → ℕ → β → γ) (c₀ : C → γ) :
    Stepped (C × (ℕ × ℕ × ℕ)) γ :=
  Stepped.bind (contM O)
    (Stepped.foldRange (fun p : (C × (ℕ × ℕ × ℕ)) × List (List ℕ) => p.2.length)
      (Stepped.mapIn bodyIn B) g (fun p => c₀ p.1.1))

end RingCSP.Cont
