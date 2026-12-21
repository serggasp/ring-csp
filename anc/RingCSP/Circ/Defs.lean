module

public import RingCSP.SpecCircuits
public import RingCSP.Value.VDefs

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSP.Unif RingCSP.Value Groundwork

variable {α : Type}

/-! ### Segments -/

/-- Gate `j` of the circuit (the empty gate out of range). -/
def gateAt (C : Circ α) (j : ℕ) : Gate α := C.gates.getD j ⟨[], []⟩

/-- The gates acting on qubit `i`, in order. -/
def occList (C : Circ α) (i : ℕ) : List ℕ :=
  (List.range C.gates.length).filter fun j => (gateAt C j).qubits.contains i

/-- The number of gates acting on qubit `i`. -/
def tcnt (C : Circ α) (i : ℕ) : ℕ := (occList C i).length

/-- The active qubits: those on which some gate acts, increasing. (Collected from the gates, not
by a scan of `0, …, n − 1`, so that the machine can compute them in polynomial time: `n` is
written in binary.) -/
def actQ (C : Circ α) : List ℕ :=
  (C.gates.flatMap fun g => g.qubits).dedup.mergeSort fun a b => decide (a ≤ b)

/-- The first segment of the active qubit `i`. -/
def segBase (C : Circ α) (i : ℕ) : ℕ :=
  (((actQ C).filter fun i' => decide (i' < i)).map fun i' => tcnt C i' + 1).sum

/-- The number of segments. -/
def nSeg (C : Circ α) : ℕ := (((actQ C).map fun i => tcnt C i + 1)).sum

/-- The gates of arity at least `1`, increasing. -/
def keptG (C : Circ α) : List ℕ :=
  (List.range C.gates.length).filter fun j => !(gateAt C j).qubits.isEmpty

/-- The segment of qubit `q` entering gate `j`. -/
def inSeg (C : Circ α) (j q : ℕ) : ℕ := segBase C q + (occList C q).idxOf j

/-- The segment of qubit `q` leaving gate `j`. -/
def outSeg (C : Circ α) (j q : ℕ) : ℕ := inSeg C j q + 1

/-- The scope of the constraint of gate `j`: its entering, then its leaving segments. -/
def gateScope (C : Circ α) (j : ℕ) : List ℕ :=
  ((gateAt C j).qubits.map (inSeg C j)) ++ ((gateAt C j).qubits.map (outSeg C j))

/-- The scopes: one per kept gate, then the first and the last segment of every active qubit. -/
def cScopes (C : Circ α) : List (List ℕ) :=
  ((keptG C).map (gateScope C)) ++ ((actQ C).map fun i => [segBase C i]) ++
    ((actQ C).map fun i => [segBase C i + tcnt C i])

/-- The shape data of the segment instance (all domains `2`). -/
def cSD (C : Circ α) : SData :=
  ⟨nSeg C, (cScopes C).length, List.replicate (nSeg C) 2, cScopes C⟩

/-- The segment shape. -/
def cShape (C : Circ α) : Shape := shapeOfSD (cSD C)

/-- Its data, with the scopes in increasing order (what the emitter reads). -/
def cSDn (C : Circ α) : SData := sdata (cShape C)

/-! ### Constraint functions -/

/-- The local index of the segments entering gate `j` (first listed qubit least significant). -/
def locIn (C : Circ α) (j : ℕ) (σ : ℕ → Bool) : ℕ :=
  Nat.ofDigits 2 ((gateAt C j).qubits.map fun q => if σ (inSeg C j q) then 1 else 0)

/-- The local index of the segments leaving gate `j`. -/
def locOut (C : Circ α) (j : ℕ) (σ : ℕ → Bool) : ℕ :=
  Nat.ofDigits 2 ((gateAt C j).qubits.map fun q => if σ (outSeg C j q) then 1 else 0)

/-- The value of constraint `c` at the total segment assignment `σ`. -/
def cVal (R : Type) [CommRing R] (C : Circ R) (c : ℕ) (σ : ℕ → Bool) : R :=
  if c < (keptG C).length then
    (gateAt C ((keptG C).getD c 0)).entry (locOut C ((keptG C).getD c 0) σ)
      (locIn C ((keptG C).getD c 0) σ)
  else if c < (keptG C).length + (actQ C).length then
    (if σ (segBase C ((actQ C).getD (c - (keptG C).length) 0)) =
      C.x.getD ((actQ C).getD (c - (keptG C).length) 0) false then 1 else 0)
  else
    (if σ (segBase C ((actQ C).getD (c - (keptG C).length - (actQ C).length) 0) +
        tcnt C ((actQ C).getD (c - (keptG C).length - (actQ C).length) 0)) =
      C.y.getD ((actQ C).getD (c - (keptG C).length - (actQ C).length) 0) false then 1 else 0)

/-- A scope assignment read as a total segment assignment (`false` outside the scope). -/
def asgOf (C : Circ α) (c : Fin (cShape C).m)
    (y : (cShape C).Assign ((cShape C).scope c)) : ℕ → Bool := fun v =>
  if h : v < (cShape C).n then
    (if hv : (⟨v, h⟩ : Fin (cShape C).n) ∈ (cShape C).scope c then
      decide ((y ⟨⟨v, h⟩, hv⟩).val = 1) else false)
  else false

/-- The constraint functions of the segment shape. -/
def cFns (R : Type) [CommRing R] (C : Circ R) : Fns (cShape C) R :=
  fun c y => cVal R C c.val (asgOf C c y)

/-- The product of the entries of the arity-`0` gates. -/
def scalF (R : Type) [CommRing R] (C : Circ R) : R :=
  (((List.range C.gates.length).filter fun j => (gateAt C j).qubits.isEmpty).map
    fun j => (gateAt C j).entry 0 0).prod

/-- `x` and `y` agree on every idle qubit (a qubit outside `actQ`). Read off the lists `x` and
`y`, which have `n` entries under `Circ.Shape`. -/
def idleOK (C : Circ α) : Bool :=
  (List.range (max C.x.length C.y.length)).all fun i =>
    (actQ C).contains i || (C.x.getD i false == C.y.getD i false)

/-- The indicator that `x` and `y` agree on every idle qubit. -/
def idleF (R : Type) [CommRing R] (C : Circ R) : R := if idleOK C then 1 else 0

/-! ### Reading a gate's qubits and the path of states -/

/-- The basis state that agrees with `z` outside `qs` and has local index `v` on `qs`. -/
def setLoc {n : ℕ} (qs : List ℕ) (z : Fin n → Bool) (v : ℕ) : Fin n → Bool := fun i =>
  if i.val ∈ qs then decide (v / 2 ^ qs.idxOf i.val % 2 = 1) else z i

/-- The state of the wires after the first `j` gates, read off a segment assignment (an idle
qubit keeps the value `x_i`). -/
def pathOf (C : Circ α) (σ : ℕ → Bool) (j : ℕ) : Fin C.n → Bool := fun i =>
  if 1 ≤ tcnt C i.val then σ (segBase C i.val + ((occList C i.val).filter
    fun j' => decide (j' < j)).length)
  else C.x.getD i.val false

/-- A full assignment of the segment shape read as a total segment assignment. -/
def segAsg (C : Circ α) (φ : (cShape C).FullAssign) : ℕ → Bool := fun v =>
  if h : v < (cShape C).n then decide ((φ ⟨v, h⟩).val = 1) else false

/-! ### Rings -/

/-- The integer polynomial with coefficient list `l`. -/
noncomputable def polyOf (l : List ℤ) : Polynomial ℤ :=
  (l.mapIdx fun i a => Polynomial.C a * Polynomial.X ^ i).sum

/-- Kronecker evaluation `X ↦ 2^K` into `ZMod (2^N)`. -/
noncomputable def kronHom (K N : ℕ) : Polynomial ℤ →+* ZMod (2 ^ N) :=
  Polynomial.eval₂RingHom (Int.castRingHom (ZMod (2 ^ N))) (2 ^ K)

/-- Reduction `ℤ[X] → ℚ[X]/(φ)`. -/
noncomputable def phiHom (φ : Polynomial ℤ) : Polynomial ℤ →+* Kφ φ :=
  (AdjoinRoot.mk _).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

/-! ### The operator bound of part `it:circ-approx` -/

/-- `Σ_r ‖(M v)_r‖² ≤ c² Σ_x ‖v_x‖²`: the elementary operator bound (the form of
`RingCSPSpecCircuits.IsContraction`). -/
def OpB {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (c : ℝ)
    (M : Matrix ι κ ℂ) : Prop :=
  ∀ v : κ → ℂ, ∑ r, ‖Matrix.mulVec M v r‖ ^ 2 ≤ c ^ 2 * ∑ x, ‖v x‖ ^ 2

end RingCSP.Circ
