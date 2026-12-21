module

public import RingCSP.SpecSpaceLogW3
public import RingCSP.Group3W.WideDefs

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecWRate RingCSP.Front RingCSP.Group3W

/-- At least `1` and at least the number of registers of every program of `Ps`. -/
def rmax {Q : Type} (Ps : List (List (RInstr Q))) : ℕ := (Ps.map rNumRegs).foldr max 1

/-- The sum of the programs `Ps` (see the module comment). -/
def progSum {Q : Type} (Ps : List (List (RInstr Q))) : List (RInstr Q) :=
  (Ps.flatMap fun P =>
      (List.range (rmax Ps)).map RInstr.zero ++ P ++ [RInstr.add (rmax Ps) (rmax Ps) 0]) ++
    [RInstr.add 0 (rmax Ps) (rmax Ps + 1)]

/-- A formula on `Fin n` as an `RCNF`. -/
def toR {n : ℕ} (F : Clauses n) : RCNF := F.map fun cl => cl.map fun l => (l.1.val, l.2)

/-- An `RCNF` as a formula on `Fin n` (literals of variables `≥ n` dropped). -/
def ofR (n : ℕ) (G : RCNF) : Clauses n :=
  G.map fun cl => cl.filterMap fun l => if h : l.1 < n then some (⟨l.1, h⟩, l.2) else none

/-- The leaf formulas of the width reduction to width `k'`. -/
def leafFs (k' n : ℕ) (F : Clauses n) : List (Clauses n) :=
  (oLeaves k' n (toR F)).map fun y => ofR n (oLeafF y)

end RingCSP.SpaceLogW3
