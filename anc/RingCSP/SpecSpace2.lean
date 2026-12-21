/-
Ring CSP paper, Lean specification: the polynomial-space clauses that `RingCSPSpecSpace.lean` does
not state (statements only, no proofs).

`prop:space`: "All algorithms in this paper use polynomial space." `RingCSPSpecSpace.lean` states it
for `thm:rcsp`, `prop:rcsp-rate`, `thm:rcsp-sqrt` (register programs). This file states it, for
the SAME algorithm that meets the time bound, for

* the operations-model results (register programs, as `RingCSPSpecSpace`): `thm:weighted-rate`,
  `cor:linear-constraints`(b), `cor:parity-isolation`, `cor:connected` (the paper);
* the single-tape results whose step machines already have states of polynomial size (tier A):
  `cor:main`, `cor:rates`(b), ETH, `cor:boolean`, `cor:weighted` (also its weighted model
  count), `cor:wide`;
* the single-tape results that need a polynomial-space uniform Ring CSP engine (tier B, the
  segment variant of `prop:space`'s proof): `thm:setcover`, `thm:tsp`, `thm:subset-cycles`,
  `cor:chromatic`, `cor:value`, `cor:rates`(a).

Every statement `XSpace` repeats the time statement `X` of its specification file (same
quantifiers, same time bound) and adds a space bound for the same object (the same machine and
run, or the same register program). The propositions `Implies…` at the end (`XSpace → X`) are
proof targets: immediate for the machine statements (drop the space conjunct); for the register
statements by a translation (see "Operations model" below).

## Space of a single-tape machine

Cslib has no space notion for single-tape machines (its `MultiTape/Space.lean` counts work tapes
of multi-tape machines and ignores input and output). We use Cslib's
`SingleTapeTM.Cfg.spaceUsed` = `BiTape.spaceUsed` = `1 + |left| + |right|`: the HULL of the
non-blank cells and the head, i.e. the number of cells from the leftmost to the rightmost of them
(the stacks of a `BiTape` never end in a blank). It is not the number of cells visited so far: a
cell that is written blank again and left behind stops counting; with an all-blank tape the head
position carries no information, so this is no loophole. `cfgAt M l i` is the configuration after
`i` steps from `initCfg l` (`none` after the halting configuration). `RunsInSpace M l s`: every
configuration of the run on `l` has hull at most `s`. `OutputsWithinTimeSpace M l l' t s` is
`M.OutputsWithinTime l l' t ∧ RunsInSpace M l s`: ONE run (the machine is deterministic), time
and space bounded together. All space bounds have the form `c · (P + 1)^e` with the constants of
the time bound.

Not vacuous: all cells count, the input and the output included (the paper does not count the
input; this only adds `|input|`, which every bound contains). Since `spaceUsed` changes by at most
one per step, time `t` gives space `≤ |input| + t + 1`; the time bounds are exponential, so the
polynomial space bounds are NOT implied by them.

## Operations model

Register programs (`RingCSPSpecSpace.RInstr`, `rrun`): every result overwrites a register; the space
is the number of registers (every register index named is `< Sp`, or `rNumRegs`). A ring element
is one unit (`thm:weighted-rate`, the ring is unknown) or, in the bit-cost statements,
`(bit size of a ring element) × (number of registers)` (`cor:linear-constraints`(b): `n + 2` bits
per element of `ℤ/2^{n+1}`; `cor:parity-isolation`, `cor:connected`: `D + 1` bits per element of
`𝔽₂[t]/(t^{D+1})`). Time is charged per instruction as in `RingCSPSpecProg.oModel` (`(bits)^2` per
multiplication, `bits` per other instruction or query): `rBitCost`.

Strength (as `RingCSPSpecSpace`): for tree-shaped computations a polynomial register bound is close to
automatic, so the content of the register statements is essentially a formula-size bound: the
time bounds hold with every recomputation counted (no table of intermediate results, and no table
of precomputed query values, is kept).

Translation (`ImpliesOps`). A register program becomes an `OInstr` program instruction for
instruction: an operand register is replaced by the index of its last write, and a register not
written yet by the current position (an out-of-range index, which `runO` reads as `0`, the start
value of every register: no leading `zero` is needed). The time statements read the LAST result
(`getLast?`, `getLastD`), so one instruction copying register `0` is appended (`add i₀ i_∞`, with
an out-of-range `i_∞`): length and cost grow by one instruction, which the time bounds absorb with
a larger constant (`wrBound`, `tBound` are `≥ 2^{(positive)·c}`). For
`cor:linear-constraints`(b) the output map points at the last writes, and nothing is appended.

## Deviations from the paper

1. "Polynomial space" is read as polynomial in the quantities of the polynomial factor of the
   time bound: `n + W + |input|` for `thm:setcover` (exactly the paper's `poly(n, m, W)`);
   `n + |input| + W` for `thm:tsp`, `thm:subset-cycles` (the paper's algorithms store ring
   elements with `nW + 1` coefficients, so they use space polynomial in `W`, not in `log W`);
   `|input| + h` for `cor:value` (`h` is written in binary, but the algorithm works with
   polynomials of degree `≈ h`); `n` and `W` for `cor:parity-isolation`, `cor:connected`
   (ring elements of `D + 1 = (2n²+1)(nW+1) + 1` bits); `|input|` otherwise.
2. Space bounds are `c · (P + 1)^e` with the `c, e` of the time bound (no restriction: all are
   existential), every tape cell counted (see above).
3. Operations model: as `RingCSPSpecSpace`, deviations 1–2 (bookkeeping and integer constants are
   program text and not charged). For `thm:weighted-rate` the register bound is polynomial in
   `N + ν`.
4. Operations model: the space statements are about register programs; the time statements of
   `RingCSPSpecWRate`/`RingCSPSpecParity` follow from them through the translation above, with a larger
   constant. The register programs may recompute a substituted query at each use instead of
   precomputing all of them (the time programs precompute them).
5. `cor:linear-constraints`(b): the paper's "polynomial space" for the `(nW+1)^s` outputs, held in
   one element of a truncated polynomial ring, is read as `(n + 2)^c (nW + 2)^{c s}` bits.
6. `cor:parity-isolation`, `cor:connected`: the costs of register runs are static (they depend on
   the program, not on `w` or `ω`), so the hypotheses on `w` and the quantifier over `ω` of the
   second bound of `RingCSPSpecParity` are dropped (a harmless strengthening). The constant `c` is
   shared by the time bound `tBound c` and the space bound `sBound c`.
7. `thm:packing` is not stated: its statement claims no space bound; `prop:space`'s blanket
   sentence ("all algorithms") covers it in the paper, so this is a coverage gap, recorded here.
   The planned proof (greedy representative sets over a basis of dimension `C(p+q, p)`) is not in
   polynomial space.
8. Not stated here: `cor:bounded`, `cor:tensor`, `cor:structured`, `cor:genfun`,
   `cor:large-constraints`, `cor:costs`, the `RingCSPSpecProg` bit-cost versions and the uniform
   versions of `RingCSPSpecUniform`.
-/
module

public import RingCSP.SpecSpace
public import RingCSP.SpecCont
public import RingCSP.SpecChrom
public import RingCSP.SpecGroup3
public import RingCSP.SpecValue
public import RingCSP.SpecRatesA
public import RingCSP.SpecParity

@[expose] public section

namespace RingCSPSpecSpace2

open RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace Algolean.Problems.SAT

/-! ## Space of single-tape machines -/

section TM

variable {Γ : Type} [Inhabited Γ] [Fintype Γ]

/-- The configuration after `i` steps from `initCfg l`; `none` once the machine has halted. -/
def cfgAt (M : Cslib.Turing.SingleTapeTM Γ) (l : List Γ) : ℕ → Option M.Cfg
  | 0 => some (M.initCfg l)
  | i + 1 => (cfgAt M l i).bind M.step

/-- Every configuration of the run on `l` uses at most `s` tape cells (from the leftmost to the
rightmost non-blank cell, the head cell included; input and output cells count). -/
def RunsInSpace (M : Cslib.Turing.SingleTapeTM Γ) (l : List Γ) (s : ℕ) : Prop :=
  ∀ (i : ℕ) (c : M.Cfg), cfgAt M l i = some c →
    Cslib.Turing.SingleTapeTM.Cfg.spaceUsed M c ≤ s

/-- On input `l`, `M` halts with output `l'` within `t` steps, and its run uses at most `s`
cells. One run: time and space of the same machine on the same input. -/
def OutputsWithinTimeSpace (M : Cslib.Turing.SingleTapeTM Γ) (l l' : List Γ) (t s : ℕ) : Prop :=
  M.OutputsWithinTime l l' t ∧ RunsInSpace M l s

end TM

/-! ## Tier A: `cor:main`, `cor:rates`(b), ETH (`RingCSPSpec`) -/

/-- `CountsWithin` with a space bound `S F` for the same run. -/
def CountsWithinTS {Γ : Type} [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
    (M : Cslib.Turing.SingleTapeTM Γ) (k : ℕ) (out : Bool → Γ) (T S : Formula → ℕ) : Prop :=
  ∀ F : Formula, IsKCNF k F →
    OutputsWithinTimeSpace M ((encodingOver (Γ := Γ)).encode F)
      ((natWord (countSat F)).map out) (T F) (S F)

/-- The space bound `(|input| + 1)^d` (used as `c · inSpace`). -/
noncomputable def inSpace (Γ : Type) [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
    (d : ℕ) (F : Formula) : ℕ :=
  (((encodingOver (Γ := Γ)).encode F).length + 1) ^ d

/-- `cor:main` with polynomial space. -/
def CorMainCountSpace : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ δ : ℝ, 0 < δ →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (out : Bool → Γ) (c d : ℕ),
      Function.Injective out ∧
        CountsWithinTS M k out (timeBound Γ δ c d) (fun F => c * inSpace Γ d F)

/-- `cor:rates`(b) with polynomial space: one machine; the space degree `d` does not depend on
`δ`. -/
def CorRatesUniformSpace : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (out : Bool → Γ) (d : ℕ),
      Function.Injective out ∧
      ∀ δ : ℝ, 0 < δ → ∃ c : ℕ,
        CountsWithinTS M k out (timeBound Γ δ c d) (fun F => c * inSpace Γ d F)

/-- ETH is false, in polynomial space. -/
def EthFalseSpace : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (yes : List Γ) (c d : ℕ),
      ∀ F : Formula, IsKCNF 3 F →
        ∃ output : List Γ,
          OutputsWithinTimeSpace M ((encodingOver (Γ := Γ)).encode F) output
            (timeBound Γ δ c d F) (c * inSpace Γ d F) ∧
          (output = yes ↔ F ∈ CNF.satisfiable)

/-! ## Tier A: `cor:weighted`, `cor:wide`, `cor:boolean` (`RingCSPSpecGroup3`) -/

section Group3

open RingCSPSpecGroup3

/-- `WComputesWithin` with a space bound for the same run. -/
def WComputesWithinTS {Γ : Type} [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
    (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (P : WInst → Prop) (T S : WInst → ℕ) :
    Prop :=
  ∀ I : WInst, I.WellFormed → P I →
    OutputsWithinTimeSpace M ((encNats I.nats).map enc) ((intWord I.Z).map enc) (T I) (S I)

/-- `cor:weighted` with polynomial space `c (|input| + 1)^e`. -/
def CorWeightedSpace : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ δ : ℝ, 0 < δ →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      WComputesWithinTS M enc
        (fun I => (∀ cl ∈ I.F, cl.length ≤ k) ∧ ∀ c ∈ I.C, c.scope.length ≤ k)
        (wBound δ c e fun I => I.n + I.totalWidth)
        (fun I => c * ((encNats I.nats).length + 1) ^ e)

/-- `cor:weighted`, weighted model count, with polynomial space. -/
def CorWeightedModelCountSpace : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ δ : ℝ, 0 < δ →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      WComputesWithinTS M enc
        (fun I => (∀ cl ∈ I.F, cl.length ≤ k) ∧ (∀ c ∈ I.C, c.scope.length = 1) ∧
          (I.C.map fun c => c.scope).Nodup)
        (wBound δ c e fun I => I.n)
        (fun I => c * ((encNats I.nats).length + 1) ^ e)

/-- `cor:wide` with polynomial space (the branching tree traversed depth first, `prop:space`). -/
def CorWideSpace : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ c₀ : ℕ, 1 ≤ c₀ → ∀ δ : ℝ, 0 < δ →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      WComputesWithinTS M enc
        (fun I => (∀ c ∈ I.C, c.scope.length ≤ k) ∧
          (I.F.filter fun cl => k < cl.length).length ≤ c₀ * (I.n + I.totalWidth))
        (wBound δ c e fun I => I.n + I.totalWidth)
        (fun I => c * ((encNats I.nats).length + 1) ^ e)

/-- `cor:boolean` with polynomial space. -/
def CorBooleanSpace : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ d : ℕ, 2 ≤ d → ∀ δ : ℝ, 0 < δ →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : CSPInst, I.WellFormed → (∀ x ∈ I.dom, x ≤ d) → (∀ c ∈ I.C, c.scope.length ≤ r) →
        OutputsWithinTimeSpace M ((encNats I.nats).map enc) ((natWord I.numSol).map enc)
          (cBound δ c e I) (c * ((encNats I.nats).length + 1) ^ e)

end Group3

/-! ## Tier B: `thm:setcover`, `thm:tsp`, `thm:subset-cycles` (`RingCSPSpecCont`) -/

section Cont

open RingCSPSpecCont

/-- `thm:setcover`, time AND space: space `c (n + W + |input| + 1)^e` = the paper's
`poly(n, m, W)` (deviation 1). -/
def ThmSetCoverSpace : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ (I : SCInst) (k : ℕ), I.WellFormed → 2 ≤ I.n → 1 ≤ k →
        (k : ℝ) / Real.sqrt (Real.logb 2 I.n) ≤ 1 / 3 →
        (∀ i < I.m, (I.setOf i).card ≤ k) →
        ∃ o : Option ℕ, IsOptMin o I.IsCover I.weight ∧
          OutputsWithinTimeSpace M ((encNats I.nats).map enc) ((optWord o).map enc)
            (scBound c₀ c e k I) (c * (I.n + I.W + (encNats I.nats).length + 1) ^ e)

/-- The space bound of `thm:tsp`/`thm:subset-cycles`: `c (n + |input| + W + 1)^e` (deviation 1). -/
def tspSpace (c e n W len : ℕ) : ℕ := c * (n + len + W + 1) ^ e

/-- `thm:tsp`, first statement, time and space. -/
def ThmTspMinSpace : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ G : Digraph, G.WellFormed → 2 ≤ G.n →
        ∃ o : Option ℕ, IsOptMin o G.IsHam G.hamWt ∧
          OutputsWithinTimeSpace M ((encNats G.nats).map enc) ((optWord o).map enc)
            (tspBound c₀ c e G.n G.W (encNats G.nats).length)
            (tspSpace c e G.n G.W (encNats G.nats).length)

/-- `thm:tsp`, second statement (counts by weight, `O(n log² n)` arcs), time and space. -/
def ThmTspCountSpace : Prop :=
  ∀ a : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ G : Digraph, G.WellFormed → 2 ≤ G.n →
        (G.arcs.length : ℝ) ≤ a * G.n * Real.logb 2 (G.n + 4) ^ 2 →
          OutputsWithinTimeSpace M ((encNats G.nats).map enc) ((encNats G.hamCounts).map enc)
            (tspBound c₀ c e G.n G.W (encNats G.nats).length)
            (tspSpace c e G.n G.W (encNats G.nats).length)

/-- `thm:tsp`, time and space: both statements. -/
def ThmTspSpace : Prop := ThmTspMinSpace ∧ ThmTspCountSpace

/-- `thm:subset-cycles`, Longest Cycle, time and space. -/
def ThmLongestCycleSpace : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : VDigraph, I.WellFormed →
        ∃ o : Option ℕ, IsOptMax o I.IsCycle List.length ∧
          OutputsWithinTimeSpace M ((encNats I.nats).map enc) ((optWord o).map enc)
            (tspBound c₀ c e I.G.n I.G.W (encNats I.nats).length)
            (tspSpace c e I.G.n I.G.W (encNats I.nats).length)

/-- `thm:subset-cycles`, Prize-Collecting TSP, time and space. -/
def ThmPCTspSpace : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : VDigraph, I.WellFormed →
        ∃ o : Option ℕ, IsOptMin o I.IsCycle I.pcCost ∧
          OutputsWithinTimeSpace M ((encNats I.nats).map enc) ((optWord o).map enc)
            (tspBound c₀ c e I.G.n I.G.W (encNats I.nats).length)
            (tspSpace c e I.G.n I.G.W (encNats I.nats).length)

/-- `thm:subset-cycles`, Orienteering with budget `b`, time and space. -/
def ThmOrienteeringSpace : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ (b : ℕ) (I : VDigraph), I.WellFormed →
        ∃ o : Option ℕ, IsOptMax o (fun c => I.IsCycle c ∧ I.cycWt c ≤ b) I.prize ∧
          OutputsWithinTimeSpace M ((encNats (b :: I.nats)).map enc) ((optWord o).map enc)
            (tspBound c₀ c e I.G.n I.G.W (encNats (b :: I.nats)).length)
            (tspSpace c e I.G.n I.G.W (encNats (b :: I.nats)).length)

/-- `thm:subset-cycles`, time and space: the three problems. -/
def ThmSubsetCyclesSpace : Prop :=
  ThmLongestCycleSpace ∧ ThmPCTspSpace ∧ ThmOrienteeringSpace

end Cont

/-! ## Tier B: `cor:chromatic`, `cor:value`, `cor:rates`(a) -/

/-- `cor:chromatic`, time and space `c (|input| + 1)^e`. -/
def CorChromaticSpace : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ G : RingCSPSpecChrom.Graph, G.WellFormed →
        OutputsWithinTimeSpace M ((RingCSPSpecChrom.chInput G).map enc)
          ((natWord G.chrom).map enc) (RingCSPSpecChrom.chBound c₀ c e G)
          (c * ((RingCSPSpecChrom.chInput G).length + 1) ^ e)

/-- `cor:value`, time and space `c (|input| + h + 1)^e` (`h` in unary, deviation 1). -/
def CorValueSpace : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ r : ℕ, 1 ≤ r → ∀ d : ℕ, 2 ≤ d →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ (h : ℕ) (I : RingCSPSpecValue.VInst), 1 ≤ h → I.WellFormed → (∀ k ∈ I.dom, k ≤ d) →
        (∀ c ∈ I.C, c.scope.length ≤ r) →
        ∃ b : Bool, (b = true ↔ I.HasCost h) ∧
          OutputsWithinTimeSpace M ((RingCSPSpecValue.vInput h I).map enc) [enc b]
            (RingCSPSpecValue.vBound c₀ r d c e h I)
            (c * ((RingCSPSpecValue.vInput h I).length + h + 1) ^ e)

/-- `cor:rates`(a), time and space; the space degree `d` is the absolute degree of the time
bound. -/
def CorRatesASpace : Prop :=
  ∃ (c₀ : ℝ) (d : ℕ), 0 < c₀ ∧ ∀ k : ℕ, 2 ≤ k →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (out : Bool → Γ) (c : ℕ),
      Function.Injective out ∧
      CountsWithinTS M k out (RingCSPSpecRatesA.ratesABound Γ c₀ k c d) (fun F => c * inSpace Γ d F)

/-! ## Register programs: generic definitions -/

/-- The number of registers of a program: one more than the largest register index named
(`0` for a program that names none). -/
def rNumRegs {Q : Type} (P : List (RInstr Q)) : ℕ :=
  ((P.flatMap RInstr.regs).map (· + 1)).foldr max 0

/-- The bit cost of a register program: `cm` per multiplication, `co` per other instruction or
query (the costs of `RingCSPSpecProg.oModel`). -/
def rBitCost {Q : Type} (cm co : ℕ) (P : List (RInstr Q)) : ℕ :=
  (P.map fun
    | .mul _ _ _ => cm
    | _ => co).sum

/-! ## `thm:weighted-rate` (`RingCSPSpecWRate`), register programs -/

section WR

open RingCSPSpecWRate

/-- An algorithm: a register program with constraint-value queries for every instance and `ν`. -/
abbrev WRRAlg : Type := (I : WRInst) → (ν : ℕ) → List (RInstr I.Query)

/-- The register program `A I ν` has at most `T` instructions, names only registers `< Sp`, and
ends with `Z_C(F)` in register `0`, over every commutative ring with `2^ν = 0` and every choice of
constraint values. -/
def WRRComputesWithin (A : WRRAlg) (I : WRInst) (ν : ℕ) (T Sp : ℝ) : Prop :=
  ((A I ν).length : ℝ) ≤ T ∧ (∀ ins ∈ A I ν, ∀ i ∈ ins.regs, (i : ℝ) < Sp) ∧
  ∀ (R : Type) [CommRing R], (2 : R) ^ ν = 0 → ∀ f : I.Vals R,
    rrun (I.oracle f) (A I ν) 0 = I.Z R f

/-- `thm:weighted-rate` in polynomial space: the time bound of `ThmWeightedRate` and
`a (N + ν + 1)^d` registers, for the same register program. As in `RingCSPSpecSpace`, the register
bound is close to automatic for tree-shaped programs: the content is mainly that the length bound
holds with every recomputation counted (formula size). -/
def ThmWeightedRateSpace : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, 0 < c ∧ ∃ (a d : ℕ) (A : WRRAlg),
    ∀ (I : WRInst) (ν : ℕ), 1 ≤ ν → I.IsKCNF k → I.WidthLE k →
      WRRComputesWithin A I ν (wrBound c I.size ν + 2 * I.m)
        ((a : ℝ) * ((I.size : ℝ) + ν + 1) ^ d)

/-- `cor:linear-constraints`(b) in polynomial space: register programs over `ℤ/2^{n+1}` reading
the weights through `linOracle`; output register `out … v` holds `N_v`; bit cost as
`CorLinearRate`; at most `(n + 2)^c (nW + 2)^{c s}` bits of registers (`n + 2` bits each), the
same `c` (deviation 5). Formula-size caveat as for `ThmWeightedRateSpace`. -/
def CorLinearRateSpace : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∃ (A : (n s W : ℕ) → Clauses n → List (RInstr (LinQuery n s W)))
      (out : (n s W : ℕ) → Clauses n → RingCSPSpecProg.Exps s (n * W) → ℕ),
    ∀ (n s W : ℕ) (F : Clauses n) (a : Fin s → Fin n → Fin (W + 1)),
      1 ≤ s → 1 ≤ W → (∀ cl ∈ F, cl.length ≤ k) →
        (∀ v : RingCSPSpecProg.Exps s (n * W),
          rrun (linOracle a (n + 1)) (A n s W F) (out n s W F v) = (numV F a v : ZMod (2 ^ (n + 1)))) ∧
        ((rBitCost ((n + 2) ^ 2) (n + 2) (A n s W F) : ℕ) : ℝ) ≤ linBound c n s W ∧
        (((n + 2) * rNumRegs (A n s W F) : ℕ) : ℝ) ≤
          ((n : ℝ) + 2) ^ c * ((n : ℝ) * W + 2) ^ (c * s)

end WR

/-! ## `cor:parity-isolation`, `cor:connected` (`RingCSPSpecParity`), register programs -/

section Par

open RingCSPSpecParity

/-- A run: the ring size `D`, the block length `B` and a register program over
`𝔽₂[t]/(t^{D+1})`. -/
structure RPProg (n : ℕ) where
  D : ℕ
  B : ℕ
  prog : List (RInstr (DQ n))

/-- The result of a run: the order of register `0` at the end, divided by `B`. -/
noncomputable def RPProg.result {n : ℕ} (p : RPProg n) (w : Fin n → ℕ)
    (ω : Fin n → Fin (2 * n)) : WithTop ℕ :=
  WithTop.map (fun i => i / p.B) (ordT (rrun (dOracle p.D w ω) p.prog 0))

/-- The bit cost of a run: `(D+1)^2` per multiplication, `D+1` per other instruction or query,
plus `D+1` for reading off the result (as `PProg.cost`). -/
def RPProg.cost {n : ℕ} (p : RPProg n) : ℕ :=
  rBitCost ((p.D + 1) ^ 2) (p.D + 1) p.prog + (p.D + 1)

/-- The bit space of a run: `D + 1` bits per register. -/
def RPProg.space {n : ℕ} (p : RPProg n) : ℕ := (p.D + 1) * rNumRegs p.prog

/-- An algorithm's answer for one input: a list of runs, executed one after the other. -/
abbrev RPAlg (n : ℕ) : Type := List (RPProg n)

/-- The output: the least result of the runs (`⊤` for none). -/
noncomputable def RPAlg.output {n : ℕ} (A : RPAlg n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    WithTop ℕ :=
  (A.map fun p => p.result w ω).foldr min ⊤

/-- The total cost of the runs. -/
def RPAlg.cost {n : ℕ} (A : RPAlg n) : ℕ := (A.map RPProg.cost).sum

/-- The space: the largest space of a run (the runs are executed one at a time; the running
minimum is one number, dominated by `D + 1`). -/
def RPAlg.space {n : ℕ} (A : RPAlg n) : ℕ := (A.map RPProg.space).foldr max 0

/-- The space bound `c (n + 1)^c (W + 1)^c` bits. -/
noncomputable def sBound (c : ℝ) (n W : ℕ) : ℝ := c * ((n : ℝ) + 1) ^ c * ((W : ℝ) + 1) ^ c

/-- `cor:parity-isolation` in polynomial space: `CorParityIsolation` for register runs, and the
space of the same runs at most `c (n+1)^c (W+1)^c` bits, with the SAME `c` as the time bound
`tBound c`. Costs are static, so the second bound has no hypotheses on `w`, `ω` (deviation 6).
Formula-size caveat as for `ThmWeightedRateSpace`. -/
def CorParityIsolationSpace : Prop :=
  ∀ k b : ℕ, 2 ≤ k → 1 ≤ b →
    ∃ c : ℝ, 0 < c ∧ ∃ A : (n W : ℕ) → PInst n → RPAlg n,
      (∀ (n W : ℕ) (I : PInst n) (𝓕 : Finset (Finset (Fin n))) (w : Fin n → ℕ),
        I.IsKCNF k → I.N ≤ b * n → (∀ v, w v ≤ W) →
        (∀ X, Odd (I.extCount X) ↔ X ∈ 𝓕) →
        (∀ ω, wStar 𝓕 w ≤ (A n W I).output w ω) ∧
        1 / 2 ≤ prob (fun ω => (A n W I).output w ω = wStar 𝓕 w) ∧
        ((A n W I).cost : ℝ) ≤ tBound c (rateLL n) W ∧
        ((A n W I).space : ℝ) ≤ sBound c n W) ∧
      ∀ b' : ℕ, ∃ c' : ℝ, 0 < c' ∧
        ∀ (n W : ℕ) (I : PInst n),
          I.IsKCNF k → I.N ≤ b * n → I.F.length ≤ b' * n →
          ((A n W I).cost : ℝ) ≤ tBound c' (rateS n) W

/-- `cor:connected` (the paper) in polynomial space: `CorConnected` for register runs, space at
most `c (n+1)^c (W+1)^c` bits with the SAME `c` as the time bound; static costs (deviation 6);
formula-size caveat as for `ThmWeightedRateSpace`. -/
def CorConnectedSpace : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : (n W : ℕ) → SimpleGraph (Fin n) → ConnProb n → RPAlg n,
    (∀ (n W : ℕ) (G : SimpleGraph (Fin n)) (p : ConnProb n) (w : Fin n → ℕ), (∀ v, w v ≤ W) →
      (∀ ω, optW G p w ≤ (A n W G p).output w ω) ∧
      1 / 2 ≤ prob (fun ω => (A n W G p).output w ω = optW G p w) ∧
      ((A n W G p).cost : ℝ) ≤ tBound c (rateLL n) W ∧
      ((A n W G p).space : ℝ) ≤ sBound c n W) ∧
    ∀ a : ℕ, ∃ c' : ℝ, 0 < c' ∧
      ∀ (n W : ℕ) (G : SimpleGraph (Fin n)) (p : ConnProb n),
        G.edgeSet.ncard ≤ a * n →
        ((A n W G p).cost : ℝ) ≤ tBound c' (rateS n) W

end Par

/-! ## The space statements extend the time statements (proof targets) -/

/-- Tier A. -/
def ImpliesTierA : Prop :=
  (CorMainCountSpace → CorMainCount) ∧ (CorRatesUniformSpace → CorRatesUniform) ∧
    (EthFalseSpace → EthFalse) ∧ (CorWeightedSpace → RingCSPSpecGroup3.CorWeighted) ∧
    (CorWeightedModelCountSpace → RingCSPSpecGroup3.CorWeightedModelCount) ∧
    (CorWideSpace → RingCSPSpecGroup3.CorWide) ∧ (CorBooleanSpace → RingCSPSpecGroup3.CorBoolean)

/-- Tier B. -/
def ImpliesTierB : Prop :=
  (ThmSetCoverSpace → RingCSPSpecCont.ThmSetCover) ∧ (ThmTspSpace → RingCSPSpecCont.ThmTsp) ∧
    (ThmSubsetCyclesSpace → RingCSPSpecCont.ThmSubsetCycles) ∧
    (CorChromaticSpace → RingCSPSpecChrom.CorChromatic) ∧
    (CorValueSpace → RingCSPSpecValue.CorValue) ∧ (CorRatesASpace → RingCSPSpecRatesA.CorRatesA)

/-- Operations model (via the register → straight-line translation of the header: one appended
instruction, absorbed by a larger constant). -/
def ImpliesOps : Prop :=
  (ThmWeightedRateSpace → RingCSPSpecWRate.ThmWeightedRate) ∧
    (CorLinearRateSpace → RingCSPSpecWRate.CorLinearRate) ∧
    (CorParityIsolationSpace → RingCSPSpecParity.CorParityIsolation) ∧
    (CorConnectedSpace → RingCSPSpecParity.CorConnected)

end RingCSPSpecSpace2
