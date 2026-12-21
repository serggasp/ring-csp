module

public import RingCSP.Front.PolyTDefs
public import RingCSP.Alg.SizeDefs
public import CountKSat.Defs
public import CountKSatRate.Defs
public import UniformInK.Top.Defs
public import PaddedDescent.Params
public import Algolean.Problems.SingleTapeTM.Encodings.SAT

@[expose] public section

namespace RingCSP.Main

open Groundwork Groundwork.Sparsify CountKSat UniformInK RingCSP.Front Algolean.Problems.SAT

/-! ### The walk -/

/-- The input of the walk: `((τ, n in unary), formula)`. -/
abbrev SIn : Type := (ℕ × List Unit) × RCNF

/-- A node of the walk: `((τ, n in unary), node of the counting tree)`. -/
abbrev SNode : Type := (ℕ × List Unit) × CNode

/-- One step of the counting sparsification tree, with the threshold `τ` read from the node. -/
def spStep (k : ℕ) (y : SNode) : Option (SNode × SNode) :=
  (stepC (thetaU y.1.1) k y.2).map fun lh => ((y.1, lh.1), (y.1, lh.2))

/-- The root of the walk. -/
def spRoot (p : SIn) : SNode := (p.1, rootC (p.1.2, p.2))

/-- The input of the walk at precision `s`, on `n` variables. -/
def spIn (s n : ℕ) (ψ : RCNF) : SIn := ((PaddedDescent.tauOf s, List.replicate n ()), ψ)

/-- The leaves of the walk at precision `s` (depth `bsumU τ k · n`, as in `UniformInK.StTreeU`). -/
def spLeaves (k s n : ℕ) (ψ : RCNF) : List SNode :=
  leaves (spStep k) (bsumU (PaddedDescent.tauOf s) k * n) (spRoot (spIn s n ψ))

/-! ### The leaf sub-machine -/

/-- The formula of a leaf: the unit clauses of the side list, then the formula. -/
def leafG (y : SNode) : RCNF := CountKSatRate.leafM y.2

/-- The compressed leaf formula (on `|occ (leafG y)|` variables, all occurring). -/
def leafC (y : SNode) : RCNF := (leafG y).compress

/-- The input of Phase A's leaf machine: `(2^(n'+1), G')`. -/
def leafIn (y : SNode) : ℕ × RCNF := (2 ^ ((leafG y).occ.length + 1), leafC y)

/-- The count of `G'` on `n'` variables, times `2^(n - n')`. -/
def leafOut (p : SNode × ℕ) : ℕ := 2 ^ (p.1.1.2.length - (leafG p.1).occ.length) * p.2

/-- The leaf sub-machine: `numSat n (leafG y)`. -/
def leafT : Stepped SNode ℕ :=
  Stepped.bind (Stepped.mapIn leafIn RingCSP.Alg.leafM) (Stepped.ofFun leafOut)

/-- The summing walk. -/
def walkT (k : ℕ) : Stepped SIn ℕ := walkSum (spStep k) spRoot leafT

/-! ### The whole machine -/

/-- The selector: count `0` (garbage or an empty clause) or the input of the walk. -/
def preSel (sch : ℕ → ℕ) (w : List Bool) : ℕ ⊕ SIn :=
  (frontW w).elim (.inl 0) fun t =>
    bif t.1 then .inl 0 else .inr ((PaddedDescent.tauOf (sch t.2.1.length), t.2.1), t.2.2)

/-- The counting machine. -/
def countM (k : ℕ) (sch : ℕ → ℕ) : Stepped (List Bool) ℕ :=
  Stepped.branch (preSel sch) (Stepped.ofFun id) (walkT k)

/-- The counting machine followed by the output map `outF`. -/
def mainM (k : ℕ) (sch : ℕ → ℕ) (outF : ℕ → List Bool) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (countM k sch) outF

/-! ### Inputs and measures -/

/-- The input word of the `Stepped` machine for the formula `F`. -/
def encWord (F : RingCSPSpec.Formula) : List Bool := (encoding.encode F).flatMap code8

/-- The number of code symbols of `F` (`|encodingOver.encode F| = 8 · encLen F`). -/
def encLen (F : RingCSPSpec.Formula) : ℕ := (encoding.encode F).length

/-- The leaves of the walk on `F`. -/
def lvs (k : ℕ) (sch : ℕ → ℕ) (F : RingCSPSpec.Formula) : List SNode :=
  spLeaves k (sch (nVars F)) (nVars F) (ren F)

/-- The largest leaf measure `2 · tsz (leafRoot G')`. -/
def tLeaf (k : ℕ) (sch : ℕ → ℕ) (F : RingCSPSpec.Formula) : ℕ :=
  ((lvs k sch F).map fun y => 2 * RingCSP.Alg.tsz (RingCSP.Alg.leafRoot (leafC y))).foldr max 0

/-- The number of steps of `mainM` on `F` (one step if `F` has an empty clause). -/
def mainT (k : ℕ) (sch : ℕ → ℕ) (F : RingCSPSpec.Formula) : ℕ :=
  bif hasEmpty F then 1 else (lvs k sch F).length * (tLeaf k sch F + 4) + 1

/-- A bound on the size of every stack (and node) of the walk. -/
def stackSz (k s n m : ℕ) : ℕ :=
  (2 ^ betaU k s * n + 1) * (2 ^ (k + 1) * (k + 2) * (m + n + s + 3) ^ 2) + 1

/-- The leaf exponent for `m` clauses of width `≤ k`. -/
noncomputable def leafExp (c : ℝ) (k m : ℕ) : ℝ :=
  c * ((k : ℝ) * m) / (Real.logb 2 (2 + (m : ℝ))) ^ ((1 : ℝ) / 61)

/-- The precision schedule of `CorRatesUniform`. -/
def schU (k n : ℕ) : ℕ := max (s0U k) (Nat.log 2 (Nat.log 2 n) / (1000 * k))

end RingCSP.Main
