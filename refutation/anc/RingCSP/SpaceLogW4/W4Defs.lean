module

public import RingCSP.SpecSpaceLogW4
public import RingCSP.Space2.RDefs

@[expose] public section

namespace RingCSP.SpaceLogW4

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW4
  RingCSPSpecWRate RingCSP.Space2

/-! ## Max-SAT -/

section MaxSat

variable {n m : ℕ} (F : Fin m → List (Fin n × Bool))

/-- Literal occurrences `⟨j, i⟩` numbered by `Fin p`. -/
def msOcc : ((j : Fin m) × Fin (F j).length) ≃ Fin (litOcc F) := finSigmaFinEquiv

/-- The clause of occurrence `o`. -/
def msJ (o : Fin (litOcc F)) : Fin m := ((msOcc F).symm o).1

/-- The position of occurrence `o` in its clause. -/
def msI (o : Fin (litOcc F)) : Fin (F (msJ F o)).length := ((msOcc F).symm o).2

/-- The literal of occurrence `o`. -/
def msLit (o : Fin (litOcc F)) : Fin n × Bool := (F (msJ F o)).get (msI F o)

/-- The variable `x` of occurrence `o`. -/
def msX (o : Fin (litOcc F)) : Fin (n + litOcc F) := Fin.castAdd (litOcc F) (msLit F o).1

/-- The auxiliary variable `z_o`. -/
def msZ (o : Fin (litOcc F)) : Fin (n + litOcc F) := Fin.natAdd n o

/-- The previous occurrence of the same clause, if any. -/
def msPrev (o : Fin (litOcc F)) : Option (Fin (litOcc F)) :=
  if h : 0 < (msI F o).val then
    some (msOcc F ⟨msJ F o, ⟨(msI F o).val - 1, by have := (msI F o).isLt; omega⟩⟩)
  else none

/-- Occurrence `o` is the last literal of its clause. -/
def msLast (o : Fin (litOcc F)) : Bool := decide ((msI F o).val + 1 = (F (msJ F o)).length)

/-- The scope of constraint `o`. -/
def msScope (o : Fin (litOcc F)) : Finset (Fin (n + litOcc F)) :=
  {msX F o, msZ F o} ∪ (match msPrev F o with
    | some o' => {msZ F o'}
    | none => ∅)

/-- The chain shape: `n + p` Boolean variables, one constraint per literal occurrence. -/
abbrev msShape : Shape where
  n := n + litOcc F
  m := litOcc F
  dom := fun _ => 2
  dom_pos := fun _ => by norm_num
  scope := msScope F

/-- The Boolean value of variable `v` under a local assignment (false outside the scope). -/
def msVal (o : Fin (litOcc F)) (y : (msShape F).Assign ((msShape F).scope o))
    (v : Fin (n + litOcc F)) : Bool :=
  if h : v ∈ (msShape F).scope o then decide ((y ⟨v, h⟩).val = 1) else false

/-- `z_prev` under `y` (`false` for the first literal). -/
def msPrevVal (o : Fin (litOcc F)) (y : (msShape F).Assign ((msShape F).scope o)) : Bool :=
  match msPrev F o with
  | some o' => msVal F o y (msZ F o')
  | none => false

/-- Constraint `o` is feasible under `y`: `z_o = z_prev ∨ [literal satisfied]`. -/
def msFeas (o : Fin (litOcc F)) (y : (msShape F).Assign ((msShape F).scope o)) : Bool :=
  msVal F o y (msZ F o) == (msPrevVal F o y || (msVal F o y (msX F o) == (msLit F o).2))

/-- Constraint `o` carries the weight of its clause under `y`: last literal and `z_o`. -/
def msHit (o : Fin (litOcc F)) (y : (msShape F).Assign ((msShape F).scope o)) : Bool :=
  msLast F o && msVal F o y (msZ F o)

/-- The costs of the chain shape. -/
def msCost (wt : Fin m → ℕ) : Costs (msShape F) :=
  fun o y => if msFeas F o y then some (if msHit F o y then wt (msJ F o) else 0) else none

/-- The query substitution: a constraint query becomes `0`, `1` or the clause query. -/
def msSub : CQG (msShape F) → RP (WQG m)
  | (none, p) => fun r => [.query r (none, p)]
  | (some ⟨o, y⟩, p) => fun r =>
    if msFeas F o y then
      (if msHit F o y then [.query r (some (msJ F o, true), p)] else [.one r])
    else [.zero r]

end MaxSat

/-! ## Partial Max-`k`-SAT -/

section PartialMaxSat

/-- All Boolean lists of length `L`. -/
def allBools : ℕ → List (List Bool)
  | 0 => [[]]
  | L + 1 => (allBools L).flatMap fun l => [false :: l, true :: l]

variable {n s : ℕ}

/-- The clause "`scope ≠ α` or `y_j = b`" over `n + s` variables. -/
def pmBlock (sc : List (Fin n)) (α : List Bool) (j : Fin s) (b : Bool) :
    List (Fin (n + s) × Bool) :=
  ((sc.zip α).map fun vb => (Fin.castAdd s vb.1, !vb.2)) ++ [(Fin.natAdd n j, b)]

/-- The encoded formula: the hard clauses and the blocking clauses of every soft constraint. -/
def pmClauses (H : Clauses n) (sc : Fin s → List (Fin n)) (tab : Fin s → List Bool → Bool) :
    Clauses (n + s) :=
  H.map (fun cl => cl.map fun l => (Fin.castAdd s l.1, l.2)) ++
    (List.finRange s).flatMap fun j =>
      (allBools (sc j).length).map fun α => pmBlock (sc j) α j (tab j α)

/-- The weights of the encoding: `0` on the original variables, `wt j` on `y_j`. -/
def pmWt {W : ℕ} (wt : Fin s → Fin (W + 1)) : Fin (n + s) → Fin (W + 1) :=
  Fin.append (fun _ : Fin n => 0) wt

/-- The query substitution: a weight query of `x_i` is the constant `[e = 0]`, a weight query of
`y_j` becomes that of soft constraint `j`, a point query stays. -/
def pmSub (W : ℕ) : KQ (n + s) W → RP (KQ s W)
  | .inl (i, e) => fun r =>
    if h : i.val < n then (if (e 0 : ℕ) = 0 then [.one r] else [.zero r])
    else [.query r (.inl (⟨i.val - n, by have := i.isLt; omega⟩, e))]
  | .inr p => fun r => [.query r (.inr p)]

end PartialMaxSat

end RingCSP.SpaceLogW4
