/-
Smoke test: checks that Algolean's query model and Mathlib's ring basics
can be imported together and used to define a query type, a model and a program.
-/
module

public import Algolean.QueryModel
public import Mathlib.Algebra.Ring.Basic

@[expose] public section

namespace RingCSP.Smoke

open Algolean.Algorithms

/-- Queries for ring operations over a commutative ring `R`, plus calls to an
oracle `f : ι → R`. Each query returns an element of `R`. -/
inductive RingQuery (R : Type) (ι : Type) : Type → Type where
  | add (x y : R) : RingQuery R ι R
  | mul (x y : R) : RingQuery R ι R
  | oracle (i : ι) : RingQuery R ι R

/-- Unit-cost model: ring operations are evaluated in `R`, oracle calls use `f`,
and every query costs `1`. -/
def ringModel {R ι : Type} [CommRing R] (f : ι → R) : Model (RingQuery R ι) ℕ where
  evalQuery
    | .add x y => x + y
    | .mul x y => x * y
    | .oracle i => f i
  cost _ := 1

/-- A trivial program: compute `f i * f j + f i`. -/
def smokeProg {R ι : Type} [CommRing R] (i j : ι) : Prog (RingQuery R ι) R := do
  let a ← (RingQuery.oracle i : RingQuery R ι R)
  let b ← (RingQuery.oracle j : RingQuery R ι R)
  let c ← (RingQuery.mul a b : RingQuery R ι R)
  (RingQuery.add c a : RingQuery R ι R)

example {R ι : Type} [CommRing R] (f : ι → R) (i j : ι) :
    (smokeProg i j).eval (ringModel f) = f i * f j + f i := rfl

example {R ι : Type} [CommRing R] (f : ι → R) (i j : ι) :
    (smokeProg (R := R) i j).time (ringModel f) = 4 := rfl

end RingCSP.Smoke
