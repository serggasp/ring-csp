/-
Ring CSP paper, Lean specification: the polynomial-space clauses of `thm:tsp` and
`thm:subset-cycles` with a space bound that does not depend on the weight bound `W` (statements
only, no proofs).

`RingCSPSpecSpace2` states polynomial space for `thm:tsp` and `thm:subset-cycles` as space
`c (n + |input| + W + 1)^e` (its deviation 1): the algorithms of the paper store ring elements
with `n W + 1` coefficients. Here the space bound is `c (n + |input| + 1)^e`: polynomial in the
input length (`W` is written in binary, so `log W ≤ |input|`) and in `n` (which may exceed the
input length when vertices occur nowhere, as in `RingCSPSpecCont`). The time bound is the one of
`RingCSPSpecCont` (`tspBound`, with its pseudo-polynomial factor `(n + |input| + W + 1)^e`), for the
SAME machine and the SAME run (`OutputsWithinTimeSpace`, every tape cell counted, as in
`RingCSPSpecSpace2`).

How (`lem:space-w`): the generating polynomial is evaluated at the `q − 1`
Teichmüller points of `ℤ/q^K` (`q` a prime `> m e + 1` found by trial division, `K` the digit
width), and one coefficient at a time is read off by a discrete Fourier sum; a ring element has
`K log₂ q` bits, polynomial in `n + |input|`. Time grows by a factor polynomial in `n W`.

## Deviations from the paper

1. "Polynomial space" independent of `W` is read as space `c (n + |input| + 1)^e`, the constants
   `c, e` shared with the time bound (both existential), all cells counted (the input and the
   output included).
2. `thm:tsp`, counts: the output (the counts of the `n W + 1` weights) has about
   `(n W + 1) · n log₂ n` bits and lies on the tape, so no `W`-free bound can hold for it. The
   space bound is OUTPUT-SENSITIVE: `c (n + |input| + |output| + 1)^e`, `|output|` the length of
   the output word `encNats G.hamCounts` (the working space beyond the output is `W`-free).
3. The paper's remark does not claim the time bound for the `W`-free algorithm beyond "the same
   up to a factor polynomial in `n W`"; the time bound stated here is exactly `tspBound` of
   `RingCSPSpecCont`, which contains such a factor.
4. The propositions `Implies…` (`W`-free space → the space statements of `RingCSPSpecSpace2`) are
   proof targets: immediate (monotonicity) except for the counts, where `|output|` is bounded
   by a polynomial in `n + |input| + W` (every count is at most `n^n`).
-/
module

public import RingCSP.SpecSpace2

@[expose] public section

namespace RingCSPSpecSpace3

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecSpace2

/-- The `W`-free space bound `c (n + |input| + 1)^e`. -/
def wfSpace (c e n len : ℕ) : ℕ := c * (n + len + 1) ^ e

/-- The output-sensitive `W`-free space bound `c (n + |input| + |output| + 1)^e` (deviation 2). -/
def wfSpaceOut (c e n len out : ℕ) : ℕ := c * (n + len + out + 1) ^ e

/-- `thm:tsp`, first statement: time `tspBound`, space `c (n + |input| + 1)^e`, one run. -/
def ThmTspMinSpaceW : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ G : Digraph, G.WellFormed → 2 ≤ G.n →
        ∃ o : Option ℕ, IsOptMin o G.IsHam G.hamWt ∧
          OutputsWithinTimeSpace M ((encNats G.nats).map enc) ((optWord o).map enc)
            (tspBound c₀ c e G.n G.W (encNats G.nats).length)
            (wfSpace c e G.n (encNats G.nats).length)

/-- `thm:tsp`, second statement (counts by weight, `O(n log² n)` arcs): time `tspBound`, space
`c (n + |input| + |output| + 1)^e` (deviation 2), one run. -/
def ThmTspCountSpaceW : Prop :=
  ∀ a : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ G : Digraph, G.WellFormed → 2 ≤ G.n →
        (G.arcs.length : ℝ) ≤ a * G.n * Real.logb 2 (G.n + 4) ^ 2 →
          OutputsWithinTimeSpace M ((encNats G.nats).map enc) ((encNats G.hamCounts).map enc)
            (tspBound c₀ c e G.n G.W (encNats G.nats).length)
            (wfSpaceOut c e G.n (encNats G.nats).length (encNats G.hamCounts).length)

/-- `thm:tsp` with `W`-free space: both statements. -/
def ThmTspSpaceW : Prop := ThmTspMinSpaceW ∧ ThmTspCountSpaceW

/-- `thm:subset-cycles`, Longest Cycle, with `W`-free space. -/
def ThmLongestCycleSpaceW : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : VDigraph, I.WellFormed →
        ∃ o : Option ℕ, IsOptMax o I.IsCycle List.length ∧
          OutputsWithinTimeSpace M ((encNats I.nats).map enc) ((optWord o).map enc)
            (tspBound c₀ c e I.G.n I.G.W (encNats I.nats).length)
            (wfSpace c e I.G.n (encNats I.nats).length)

/-- `thm:subset-cycles`, Prize-Collecting TSP, with `W`-free space. -/
def ThmPCTspSpaceW : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : VDigraph, I.WellFormed →
        ∃ o : Option ℕ, IsOptMin o I.IsCycle I.pcCost ∧
          OutputsWithinTimeSpace M ((encNats I.nats).map enc) ((optWord o).map enc)
            (tspBound c₀ c e I.G.n I.G.W (encNats I.nats).length)
            (wfSpace c e I.G.n (encNats I.nats).length)

/-- `thm:subset-cycles`, Orienteering with budget `b`, with `W`-free space (the budget is part
of the input, so `log b ≤ |input|`). -/
def ThmOrienteeringSpaceW : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ (b : ℕ) (I : VDigraph), I.WellFormed →
        ∃ o : Option ℕ, IsOptMax o (fun c => I.IsCycle c ∧ I.cycWt c ≤ b) I.prize ∧
          OutputsWithinTimeSpace M ((encNats (b :: I.nats)).map enc) ((optWord o).map enc)
            (tspBound c₀ c e I.G.n I.G.W (encNats (b :: I.nats)).length)
            (wfSpace c e I.G.n (encNats (b :: I.nats)).length)

/-- `thm:subset-cycles` with `W`-free space: the three problems. -/
def ThmSubsetCyclesSpaceW : Prop :=
  ThmLongestCycleSpaceW ∧ ThmPCTspSpaceW ∧ ThmOrienteeringSpaceW

/-- The `W`-free statements give the statements of `RingCSPSpecSpace2` (proof target, deviation 4). -/
def ImpliesSpace2W : Prop :=
  (ThmTspMinSpaceW → ThmTspMinSpace) ∧ (ThmTspCountSpaceW → ThmTspCountSpace) ∧
    (ThmLongestCycleSpaceW → ThmLongestCycleSpace) ∧ (ThmPCTspSpaceW → ThmPCTspSpace) ∧
    (ThmOrienteeringSpaceW → ThmOrienteeringSpace)

end RingCSPSpecSpace3
