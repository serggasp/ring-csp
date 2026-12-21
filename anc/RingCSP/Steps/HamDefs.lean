module

public import RingCSP.SpecSteps
public import RingCSP.Cont.TMDefs

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM

/-- The evaluator of `PropHamCsp`. -/
def evF (q : List ℕ × ℕ × List ℕ) : Bool := (tEvG q.1 q.2.1 q.2.2).isSome

/-- The groups. -/
def grpF (G : Digraph) (v : ℕ) : ℕ := v % tZ G.n

/-- The block `(ℓ, p, q)`. -/
def blkF (G : Digraph) (r : List ℕ) (b : ℕ × ℕ × ℕ) : Finset (Fin (tNv G r)) :=
  if b ∈ bList (tDelta G.n) (tZ G.n) then
    univ.filter fun x => bOff G r b ≤ x.val ∧ x.val < bOff G r b + bBits G r b
  else ∅

/-- The decoding of block `b` (`some ∅` for blocks outside `bList`). -/
def decF (G : Digraph) (r : List ℕ) (b : ℕ × ℕ × ℕ) (φ : Fin (tNv G r) → Bool) :
    Option (Finset (ℕ × ℕ × ℕ)) :=
  if b ∈ bList (tDelta G.n) (tZ G.n) then (bSet G r (bitsFn (tNv G r) φ) b).map List.toFinset
  else some ∅

/-- The scope of constraint `h`. -/
def scopeF (G : Digraph) (r : List ℕ) (h : ℕ) : List (Fin (tNv G r)) :=
  (tScope G r h).filterMap fun x => if hx : x < tNv G r then some ⟨x, hx⟩ else none

/-! ## Computable forms (version 1) -/

/-- The digraph of the data. -/
def datG (nats : List ℕ) : Digraph := toDig (parseDigRest nats).1

/-- The guard `n ≤ |arcs|` of the data. -/
def datOK (nats : List ℕ) : Prop := (datG nats).n ≤ (datG nats).arcs.length

instance (nats : List ℕ) : Decidable (datOK nats) := by unfold datOK; infer_instance

/-- Membership in the instances (the guesses `tGuesses`), guarded. -/
def inKF (p : List ℕ × List ℕ) : Bool :=
  if datOK p.1 then
    decide (p.2.length = tDelta (datG p.1).n * tZ (datG p.1).n * tZ (datG p.1).n ∧
      (∀ a ∈ p.2, a ≤ (datG p.1).n) ∧
      GuessOK (datG p.1).n (tDelta (datG p.1).n) (tZ (datG p.1).n) p.2)
  else false

/-- The number of groups (`1` if the guard fails). -/
def zF (nats : List ℕ) : ℕ := if datOK nats then tZ (datG nats).n else 1

/-- The group of `v` (`0` if the guard fails). -/
def grpN (p : List ℕ × ℕ) : ℕ := if datOK p.1 then p.2 % tZ (datG p.1).n else 0

/-- The number of variables of instance `r`. -/
def nvF (p : List ℕ × List ℕ) : ℕ := if datOK p.1 then tNv (datG p.1) p.2 else 0

/-- The number of constraints of instance `r`. -/
def nconF (p : List ℕ × List ℕ) : ℕ := if datOK p.1 then tZ (datG p.1).n else 0

/-- The scope of constraint `h` of instance `r`, as numbers. -/
def scopeL (p : List ℕ × List ℕ × ℕ) : List ℕ :=
  if datOK p.1 then (tScope (datG p.1) p.2.1 p.2.2).filter (· < tNv (datG p.1) p.2.1) else []

/-- The decoding of block `b` of instance `r` from the list of values of the variables. -/
def decL (p : List ℕ × List ℕ × (ℕ × ℕ × ℕ) × List Bool) : Option (List (ℕ × ℕ × ℕ)) :=
  if datOK p.1 then
    if p.2.2.1 ∈ bList (tDelta (datG p.1).n) (tZ (datG p.1).n) then
      bSet (datG p.1) p.2.1 (fun x => (p.2.2.2.getD x false).toNat) p.2.2.1
    else some []
  else none

end RingCSP.Steps
