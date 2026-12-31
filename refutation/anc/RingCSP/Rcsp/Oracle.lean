module

public import RingCSP.Spec

/-!
# Straight-line programs over an abstract oracle type (definitions only)

`OInstr O` is like `RingCSPSpec.Instr S`, except that `eval` reads an arbitrary oracle `o : O`.
A value `OVal O` is a function defined uniformly over all commutative rings and oracle
answers `env : O → R`. `OCost v T` says that some program of length at most `T` computes `v`.

This file contains definitions only; the cost calculus is proved in `RingCSP/Rcsp/Oracle*.lean`.
-/

@[expose] public section

namespace RingCSP.Rcsp

open RingCSPSpec

/-- One instruction; operands are indices of earlier results. -/
inductive OInstr (O : Type) where
  | zero
  | one
  | neg (i : ℕ)
  | add (i j : ℕ)
  | mul (i j : ℕ)
  | eval (o : O)

/-- A value defined uniformly over all commutative rings and all oracle answers. -/
abbrev OVal (O : Type) : Type 1 := (R : Type) → [CommRing R] → (O → R) → R

/-- The value of one instruction given the earlier results (out-of-range operands read 0). -/
def ostep {O R : Type} [CommRing R] (env : O → R) (regs : List R) : OInstr O → R
  | .zero => 0
  | .one => 1
  | .neg i => -(regs.getD i 0)
  | .add i j => regs.getD i 0 + regs.getD j 0
  | .mul i j => regs.getD i 0 * regs.getD j 0
  | .eval o => env o

/-- All results of a program, in order. -/
def orun {O R : Type} [CommRing R] (env : O → R) (P : List (OInstr O)) : List R :=
  P.foldl (fun regs ins => regs ++ [ostep env regs ins]) []

/-- `P` computes `v`: its last result is `v R env` for every ring and every `env`. -/
def OComputes {O : Type} (P : List (OInstr O)) (v : OVal O) : Prop :=
  ∀ (R : Type) [CommRing R] (env : O → R), (orun env P).getLast? = some (v R env)

/-- `v` has a program of length at most `T`. -/
def OCost {O : Type} (v : OVal O) (T : ℕ) : Prop :=
  ∃ P : List (OInstr O), OComputes P v ∧ P.length ≤ T

namespace OVal

variable {O : Type}

/-- Pointwise equality of values. -/
def Eq (v w : OVal O) : Prop := ∀ (R : Type) [CommRing R] (env : O → R), v R env = w R env

def zero : OVal O := fun _ _ _ => 0
def one : OVal O := fun _ _ _ => 1
/-- The answer of the oracle `o`. -/
def ev (o : O) : OVal O := fun _ _ env => env o
def neg (a : OVal O) : OVal O := fun R _ env => -a R env
def add (a b : OVal O) : OVal O := fun R _ env => a R env + b R env
def mul (a b : OVal O) : OVal O := fun R _ env => a R env * b R env
/-- An integer constant, read in `R`. -/
def intC (n : ℤ) : OVal O := fun R _ _ => (n : R)
def sum {ι : Type} (s : Finset ι) (a : ι → OVal O) : OVal O :=
  fun R _ env => ∑ i ∈ s, a i R env
def prod {ι : Type} (s : Finset ι) (a : ι → OVal O) : OVal O :=
  fun R _ env => ∏ i ∈ s, a i R env
/-- Substitution: answer each oracle `o'` of `v` by the value `g o'` over the oracles `O`. -/
def subst {O' : Type} (v : OVal O') (g : O' → OVal O) : OVal O :=
  fun R _ env => v R (fun o' => g o' R env)

end OVal

/-- The oracles of a `RingCSPSpec.Shape`: a constraint and an assignment to its scope. -/
abbrev SOracle (S : Shape) : Type := (c : Fin S.m) × S.Assign (S.scope c)

/-- The partition function of `S` as a value over the oracles of `S`. -/
def specZ (S : Shape) : OVal (SOracle S) :=
  fun R _ env => partitionFn S R (fun c y => env ⟨c, y⟩)

end RingCSP.Rcsp
