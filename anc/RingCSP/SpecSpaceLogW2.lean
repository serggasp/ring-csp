/-
Ring CSP paper, Lean specification: phases 2 and 3 of the space bounds in `log W` (statements only,
no proofs).

## What the paper says

* `prop:space`(`it:space-costs`): computing the coefficients one at a time (`lem:space-w`), the
  algorithms of `cor:genfun`(`it:genfun-costs`), of the rows (G), (K) and (S) of `tab:weighted`
  and of every row of `tab:further` but the last meet their time bounds in space polynomial in
  the input size and in `log W`, and that of `cor:value` in space polynomial in the input size.
  The proof: each algorithm reads its output off the coefficients of a polynomial of degree at
  most `D` (polynomial in the input size and `W`; `W = h` in `cor:value` after its costs are
  capped), evaluated at the Teichmüller points of `𝔾_{2,ν,β}`; "the coefficients modulo `2^ν`
  determine the output ...; they are written out, or compared with the best value found so far,
  as they are computed".
* `cor:genfun`(`it:genfun-costs`): costs in `{0, …, W} ∪ {∞}`; the least and the largest cost of
  a feasible assignment, and the number `N_a` of feasible assignments of each cost `a`, in time
  `2^{O(L/√log(2+L/B))} poly(W)`.
* `cor:value`: decide whether some assignment has cost at least `h`, in time
  `2^{O(d^r r log d · h/√log(2+h))}` (Lean: `RingCSPSpecValue.CorValue`).
* `sec:weighted-problems`, `tab:weighted`. Integer weights in `{0, …, W}`; "the partition function
  gives the number of solutions of each cost ... so the optimum and the number of optimal
  solutions follow". Rows (G): `cor:genfun` and `cor:small-width`(`it:sw-structured`), time
  `2^{O(p/√log(2+p))}` times `poly(W, size)`: Max-Cut (edge weights; `p` = edges), Max-`k`-SAT
  (clause weights; clauses), Max-SAT (clauses of any width; literal occurrences), Max 2-CSP
  (domains `≤ d`, binary and unary scores; binary constraints), Minimum and Maximum Bisection
  (edges). Rows (K): `thm:weighted-rate` over `𝕋^s_{ν,D}`, time `2^{O(p log log p/√log p)}`
  times `poly(W, size)`: Independent Set, Clique, Vertex Cover (vertex weights; vertices),
  `d`-Hitting Set and Min-Ones `k`-SAT (element weights; elements), Partial Max-`k`-SAT
  (variables), Minimum-Cost `q`-Colouring (vertices). Rows (S): `cor:costs`, time `O_δ(2^{δp})`:
  Dominating Set (also independent and total), Hitting Set with `≤ An` large sets, Set Cover with
  `≤ Am` elements. The encodings: one Boolean variable per vertex, element, set or clause; for
  Max-Cut the constraint `t^{wt(uv)[x_u ≠ x_v]}`; for Max-`k`-SAT the value `t^{wt(c)}` on the
  satisfying assignments of `c` and `1` on the others; for bisections a second indeterminate
  `t_2^{x_v}` for every vertex; for (K) the clauses `¬x_u ∨ ¬x_v` (edges or non-edges), the
  weight constraint `t^{wt(v) x_v}`; for the colouring `x_{v,i}`, "exactly one colour" and
  `t^{cost(v,i) x_{v,i}}`, `qn` variables, width `q`.
* `tab:further`: Vertex Cover by the weight `h` (the half-integral LP optimum of [Nemhauser and Trotter](https://doi.org/10.1007/BF01580444)), Independent Set /
  Dominating Set of size `h` in graphs of maximum degree `Δ`, CSPs with circuit constraints, the
  connected problems (phase 1), the number of list edge colourings, and (last row, excluded) the
  least-cost list edge colouring through the reduction of
  [Zamir](https://hexagonmath.org/2612.00667v1).

## What is stated here (phase 2)

Single-tape Turing machine (the model of `RingCSPSpecSpace2`, every cell counted):
* `CorValueSpaceLogW` (`cor:value`): `RingCSPSpecSpace2.CorValueSpace` (same quantifiers, same time
  bound `vBound`) with the space `c (|input| + 1)^e` in place of `c (|input| + h + 1)^e`; `h`
  is written in binary in the input. `ImpliesValueLogW` (proof target): it implies
  `CorValueSpace`.

Register programs at bit costs over `𝔾_{2,ν,β}` (the model of `RingCSPSpecSpaceLogW`, its deviations
1–5 apply: bookkeeping and program text free, the Teichmüller point `y_p` and the powers
`y_p^{w}` are oracle answers at cost `νβ + 1`, the modulus `f` is any admissible one, time = SUM
of the costs of the programs, space = the largest space of a program):
* `CorGenfunMinMaxLogW` (`cor:genfun`(`it:genfun-costs`), least and largest cost): a list of runs
  with labels (`QAlg`; the labels are arbitrary, correctness of `outMin` and `outMax` is what is
  required), one per cost `a ≤ m W`, each with a label and a program over `𝔾_{2,ν,β}`
  (`ν = costNu S`, `β = costBeta S W`); the least (`QAlg.outMin`) and the largest (`QAlg.outMax`)
  label of a run whose register `0` ends nonzero are the least and the largest cost of a
  feasible assignment (`⊤`, `⊥` if none); total cost `2^{c L/√log₂(2 + L/B)} (L + W + 2)^c`,
  space `c (L+1)^c (log₂(W+2))^c`. The counts `N_a` themselves are `CorGenfunCostsLogW` of
  phase 1.
* Rows (K) of `tab:weighted`, the counts by weight, as instances of
  `cor:linear-constraints`(`it:linear-rate`) with `s = 1` (the encodings of the paper; the
  weights are read through the coefficient queries `[w_i = e]` of `linOracleG` and the point
  queries, as in `CorLinearRateLogW`): `TabKVertexLogW` (Independent Set, Clique, Vertex Cover;
  `ν = n + 1`), `TabKHittingLogW` (`d`-Hitting Set), `TabKMinOnesLogW` (Min-Ones `k`-SAT; a restatement of `CorLinearRateLogW` at `s = 1` up to
  reindexing),
  `TabKColourLogW` (Minimum-Cost `q`-Colouring, `qn` variables, `ν = qn + 1`). Time
  `linBound c n 1 W = 2^{c(n+1) log₂log₂(n+4)/√log₂(n+4)} (nW + 2)^c` (summed over the targets
  `a ≤ n W`), space `logSpace c n 1 W = c (n + log₂(nW+2) + 2)^c`, `c` after `d`, `k`, `q`.
* Rows (G) of `tab:weighted`, the counts by cost, as instances of `cor:genfun`(`it:genfun-costs`)
  (the encodings of the paper; one constraint per edge, clause or binary constraint, plus one
  unary constraint per variable in the 2-CSP and bisection rows): `TabGMaxCutLogW`,
  `TabGMaxKSatLogW`, `TabGMax2CspLogW`, `TabGBisectionLogW`. Time `gBound c m W =
  2^{c m/√log₂(2+m)} (m + W + 2)^c` (summed over the targets), space `gSpaceB c m W =
  c (m+1)^c (log₂(W+2))^c`, `m` the parameter of the row (edges, clauses, binary constraints).
  Bisections use one indeterminate: the exponent `(n+1)·(cut weight) + |X|` (a mixed-radix
  substitution, base `n + 1`: `t_2 ↦ t`, `t ↦ t^{n+1}` of `KronSubst`, exact as `|X| ≤ n`). The
  score bounds of the 2-CSP range over all of `ℕ`: harmless, recorded.

## Models and deviations

1. As `RingCSPSpecSpaceLogW`, deviations 1–5 (register model, free program text, oracle answers for
   the point and its powers, every admissible `f`, one program per target, the time a sum and
   the space a maximum, space bounds in `n` or `m` and `log₂ W` rather than "the input size").
2. `cor:value`: space `c (|input| + 1)^e`, every cell counted; `c, e` after `r, d` (as the time
   bound). The paper's "space polynomial in the input size" exactly. The paper proves `cor:value`
   over `ℤ/q^K` with `β = 1` and a prime `q ≥ |R| e + 2`, not `q = 2`, `β ≥ 2`; the statement
   `CorValueSpaceLogW` has `h` in binary, which is stronger than a unary-`h` reading.
3. The rows ask for the number of solutions of each cost; the optimum follows (least or largest
   `a` with a nonzero count), as `CorGenfunMinMaxLogW` shows for `cor:genfun`. Row-wise optimum
   statements are not stated. The weights are in `{0, …, W}` (no negative weights; the paper
   shifts them, `rem:negative-costs`).
4. Hypotheses beyond the paper's rows. (G) rows: at least one edge, clause or binary constraint,
   and every vertex (variable) lies in one of them; clauses are nonempty. A vertex in no edge
   doubles every count and changes no cost; the paper's Max 2-CSP multiplies in a factor
   `Σ_a t^{u_x(a)}` for each such variable, which a program over `𝔾_{2,ν,β}` with the black box
   of phase 1 cannot do without a larger `ν`. These cases are therefore excluded, so `n ≤ 2m`
   (resp. `n ≤ k m`). Max 2-CSP: domains of size `2 … d`, so `2 ≤ dom` (removing a variable of
   domain `1` shifts `a` by its unary score), and the two ends of a binary constraint are
   distinct. Edges join distinct vertices; repeated edges and repeated clauses are allowed; in
   Max-`k`-SAT, repeated and complementary literals within a clause are allowed. Also `1 ≤ W`
   in the (G) rows. The hypothesis `1 ≤ m` in the (G) rows is not a gap in the paper's scope for
   Max-Cut and Max-`k`-SAT: it is the `ν` mismatch with the phase-1 black box (counts `2^i N'`
   would need lifting a program to a larger ring). For all four rows the bounds in `m` and `W`
   alone force `n = O(m)`, since any nonempty program costs at least `νβ + 1 ≥ n + 2`. A faithful
   version would need `(n+1)^c` in both bounds (future work).
5. (K) rows: `W ≥ 1`; `ν = n + 1` (`qn + 1` for the colouring), `β = betaFor 1 (nW)`
   (`betaFor 1 (qnW)`), the ring of `CorLinearRateLogW`; the time bound has the same `c` for
   both factors (deviation 6 of `RingCSPSpecWRate`). Vertex Cover is the positive 2-CNF of the edges
   (the paper: complements of independent sets; same counts up to `a ↦ w(V) − a`). Hitting
   sets: the sets are lists of elements (repetitions allowed) of length `≤ d`; an empty set has
   no hitting set. The time bounds of the (K) rows do not depend on the number of sets or
   clauses: the distinct ones are at most `n^d` or `(2n+1)^k`, and the program text is free and
   can deduplicate.
6. (G) rows: `ν = n + 1` (`Nat.size (Π dom)` for the 2-CSP) and `β = betaFor 1 (m' W')` with
   `m'` the number of constraints of the encoding and `W'` its cost bound, the ring of
   `CorGenfunCostsLogW` for the encoded shape: `β` is that of the phase-1 black box for the
   encoded shape, not the paper's least `β`; in the colouring and 2-CSP rows it exceeds the
   paper's least choice. The oracle answers the constraint values of the
   encoding: `wOracleG` gives `y_p^{[b] wt_j}` for an edge or clause `j` and a bit `b` (cut,
   resp. satisfied), and `y_p`; `csp2OracleG` gives `y_p` to the power of a binary or unary
   score. For bisections the oracle is `wOracleG` with the weights `(n+1) wt_j` (the program does
   not raise `y^{wt_j}` to the power `n + 1` itself; deviation 1 already makes such powers
   oracle answers).
7. Not stated here (later phases): the Max-SAT row of (G) and the
   sparse forms of (K) and (S) (`cor:small-width`(`it:sw-structured`) over `𝔾_{2,ν,β}`), Partial
   Max-`k`-SAT (indicator variables), the (S) rows (a W-free form of the `cor:costs` machine),
   and the rows of `tab:further` other than the connected one (phase 1); the last row of
   `tab:further` is not stated at all (as `RingCSPSpecSpaceLogW`, deviation 7). The time statements
   over `𝕋^s_{ν,D}` (`prop:space`(`it:space-ring`)) for the rows are not stated: the statements
   here bound the time of the algorithm over `𝔾_{2,ν,β}`, which is the one `it:space-costs`
   speaks of.
-/
module

public import RingCSP.SpecSpaceLogW

@[expose] public section

namespace RingCSPSpecSpaceLogW2

open RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW

/-! ## `cor:value` (single-tape) -/

/-- `cor:value` with space polynomial in the input size: `RingCSPSpecSpace2.CorValueSpace` with the
space `c (|input| + 1)^e` (`h` in binary). -/
def CorValueSpaceLogW : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ r : ℕ, 1 ≤ r → ∀ d : ℕ, 2 ≤ d →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ (h : ℕ) (I : RingCSPSpecValue.VInst), 1 ≤ h → I.WellFormed → (∀ k ∈ I.dom, k ≤ d) →
        (∀ c ∈ I.C, c.scope.length ≤ r) →
        ∃ b : Bool, (b = true ↔ I.HasCost h) ∧
          OutputsWithinTimeSpace M ((RingCSPSpecValue.vInput h I).map enc) [enc b]
            (RingCSPSpecValue.vBound c₀ r d c e h I)
            (c * ((RingCSPSpecValue.vInput h I).length + 1) ^ e)

/-- The statement in polynomial space implies the earlier one (proof target). -/
def ImpliesValueLogW : Prop := CorValueSpaceLogW → CorValueSpace

/-! ## Lists of runs with a nonzero test -/

/-- A run: a label and a register program. -/
structure QRun (Q : Type) where
  a : ℕ
  prog : List (RInstr Q)

/-- An algorithm's answer for one input: a list of runs, executed one at a time. -/
abbrev QAlg (Q : Type) : Type := List (QRun Q)

/-- The least label of a run whose register `0` ends nonzero (`⊤` for none). -/
noncomputable def QAlg.outMin {Q G : Type} [CommRing G] (env : Q → G) (A : QAlg Q) :
    WithTop ℕ := by
  classical
  exact (A.map fun p => if rrun env p.prog 0 = 0 then (⊤ : WithTop ℕ) else (p.a : WithTop ℕ)).foldr
    min ⊤

/-- The largest label of a run whose register `0` ends nonzero (`⊥` for none). -/
noncomputable def QAlg.outMax {Q G : Type} [CommRing G] (env : Q → G) (A : QAlg Q) :
    WithBot ℕ := by
  classical
  exact (A.map fun p => if rrun env p.prog 0 = 0 then (⊥ : WithBot ℕ) else (p.a : WithBot ℕ)).foldr
    max ⊥

/-- The total bit cost of the runs over `𝔾_{2,ν,β}`. -/
def QAlg.cost {Q : Type} (ν β : ℕ) (A : QAlg Q) : ℕ := (A.map fun p => gCost ν β p.prog).sum

/-- The bit space: the largest space of a run. -/
def QAlg.space {Q : Type} (ν β : ℕ) (A : QAlg Q) : ℕ :=
  (A.map fun p => gSpace ν β p.prog).foldr max 0

/-! ## `cor:genfun`(`it:genfun-costs`): the least and the largest cost -/

/-- `φ` is feasible: all its costs are finite. -/
def Feasible (S : Shape) (cost : Costs S) (φ : S.FullAssign) : Prop :=
  ∀ j, cost j (fun x => φ x) ≠ none

/-- The cost of `φ` (the finite costs added up). -/
def totCost (S : Shape) (cost : Costs S) (φ : S.FullAssign) : ℕ :=
  ∑ j, (cost j (fun x => φ x)).getD 0

/-- The least cost of a feasible assignment (`⊤` if there is none). -/
noncomputable def minCost (S : Shape) (cost : Costs S) : WithTop ℕ := by
  classical
  exact (Finset.univ.filter (Feasible S cost)).inf fun φ => ((totCost S cost φ : ℕ) : WithTop ℕ)

/-- The largest cost of a feasible assignment (`⊥` if there is none). -/
noncomputable def maxCost (S : Shape) (cost : Costs S) : WithBot ℕ := by
  classical
  exact (Finset.univ.filter (Feasible S cost)).sup fun φ => ((totCost S cost φ : ℕ) : WithBot ℕ)

/-- `cor:genfun`(`it:genfun-costs`), least and largest cost, in space polynomial in `L` and
`log W`: for every reduced shape and `W ≥ 1` a list of runs over `𝔾_{2,ν,β}` (`ν = costNu S`,
`β = costBeta S W`, every admissible `f`) whose least and largest label with a nonzero result are
the least and the largest cost of a feasible assignment, for all costs in `{0, …, W} ∪ {∞}`;
total bit cost `≤ 2^{c L/√log₂(2 + L/B)} (L + W + 2)^c`, space `≤ c (L+1)^c (log₂(W+2))^c`. -/
def CorGenfunMinMaxLogW : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : (S : Shape) → ℕ → QAlg (CQG S),
    ∀ S : Shape, S.Reduced → ∀ W : ℕ, 1 ≤ W →
      (∀ cost : Costs S, (∀ j y b, cost j y = some b → b ≤ W) →
        ∀ f : Polynomial ℤ, IsGaloisModulus 2 (costBeta S W) f →
          (A S W).outMin (costOracleG S cost (costNu S) (costBeta S W) f) = minCost S cost ∧
          (A S W).outMax (costOracleG S cost (costNu S) (costBeta S W) f) = maxCost S cost) ∧
      (((A S W).cost (costNu S) (costBeta S W) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) *
          (S.totalWidth + W + 2) ^ c ∧
      (((A S W).space (costNu S) (costBeta S W) : ℕ) : ℝ) ≤
        c * (S.totalWidth + 1) ^ c * (Real.logb 2 ((W : ℝ) + 2)) ^ c

/-! ## Rows (K) of `tab:weighted` -/

section TabK

open RingCSPSpecWRate

/-- The queries of a (K) row: those of `CorLinearRateLogW` with `s = 1` (the coefficient query
`(i, e)`: is the weight of variable `i` equal to `e`; and the point `p`). -/
abbrev KQ (n W : ℕ) : Type := LinQG n 1 W

/-- The oracle of a (K) row over `𝔾_{2,ν,β}`: `linOracleG` with the one-row matrix `w`. -/
noncomputable def kOracleG {n W : ℕ} (w : Fin n → Fin (W + 1)) (ν β : ℕ) (f : Polynomial ℤ) :
    KQ n W → GalRing 2 ν f :=
  linOracleG (fun _ : Fin 1 => w) ν β f

/-- The weight `Σ_{v ∈ X} w(v)` of a set of vertices or elements. -/
def wSum {n W : ℕ} (w : Fin n → Fin (W + 1)) (X : Finset (Fin n)) : ℕ := ∑ v ∈ X, (w v : ℕ)

/-- The three vertex problems of the first (K) row. -/
inductive VProb where
  | indep
  | clique
  | cover

/-- `X` is an independent set, a clique, or a vertex cover of `G`. -/
def VProb.Holds {n : ℕ} (G : SimpleGraph (Fin n)) : VProb → Finset (Fin n) → Prop
  | .indep, X => ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v
  | .clique, X => ∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.Adj u v
  | .cover, X => ∀ u v, G.Adj u v → u ∈ X ∨ v ∈ X

/-- The number of solutions of weight `a`. -/
noncomputable def vCount {n W : ℕ} (G : SimpleGraph (Fin n)) (P : VProb)
    (w : Fin n → Fin (W + 1)) (a : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun X : Finset (Fin n) => P.Holds G X ∧ wSum w X = a).card

/-- Row (K) Independent Set, Clique, Vertex Cover with vertex weights, the number of solutions of
each weight `a ≤ n W`: register programs over `𝔾_{2,n+1,β}`, `β = betaFor 1 (nW)`, total cost
`≤ linBound c n 1 W`, space `≤ logSpace c n 1 W`. -/
def TabKVertexLogW : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∃ A : (n W : ℕ) → SimpleGraph (Fin n) → VProb → ℕ → List (RInstr (KQ n W)),
    ∀ (n W : ℕ) (G : SimpleGraph (Fin n)) (P : VProb), 1 ≤ W →
      (∀ (w : Fin n → Fin (W + 1)) (f : Polynomial ℤ), IsGaloisModulus 2 (betaFor 1 (n * W)) f →
        ∀ a : ℕ, a ≤ n * W →
        ∃ u : ZMod (2 ^ (n + 1)),
          algebraMap (ZMod (2 ^ (n + 1))) (GalRing 2 (n + 1) f) u =
            rrun (kOracleG w (n + 1) (betaFor 1 (n * W)) f) (A n W G P a) 0 ∧
          u.val = vCount G P w a) ∧
      (∑ a ∈ Finset.range (n * W + 1),
          ((gCost (n + 1) (betaFor 1 (n * W)) (A n W G P a) : ℕ) : ℝ)) ≤ linBound c n 1 W ∧
      ∀ a : ℕ, a ≤ n * W →
        ((gSpace (n + 1) (betaFor 1 (n * W)) (A n W G P a) : ℕ) : ℝ) ≤ logSpace c n 1 W

/-- The number of hitting sets of weight `a` of a list of sets (lists of elements). -/
noncomputable def hsCount {n W : ℕ} (Fs : List (List (Fin n))) (w : Fin n → Fin (W + 1))
    (a : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun X : Finset (Fin n) =>
    (∀ s ∈ Fs, ∃ v ∈ s, v ∈ X) ∧ wSum w X = a).card

/-- Row (K) `d`-Hitting Set with element weights, the number of hitting sets of each weight. -/
def TabKHittingLogW : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c : ℝ, 0 < c ∧
    ∃ A : (n W : ℕ) → List (List (Fin n)) → ℕ → List (RInstr (KQ n W)),
    ∀ (n W : ℕ) (Fs : List (List (Fin n))), 1 ≤ W → (∀ s ∈ Fs, s.length ≤ d) →
      (∀ (w : Fin n → Fin (W + 1)) (f : Polynomial ℤ), IsGaloisModulus 2 (betaFor 1 (n * W)) f →
        ∀ a : ℕ, a ≤ n * W →
        ∃ u : ZMod (2 ^ (n + 1)),
          algebraMap (ZMod (2 ^ (n + 1))) (GalRing 2 (n + 1) f) u =
            rrun (kOracleG w (n + 1) (betaFor 1 (n * W)) f) (A n W Fs a) 0 ∧
          u.val = hsCount Fs w a) ∧
      (∑ a ∈ Finset.range (n * W + 1),
          ((gCost (n + 1) (betaFor 1 (n * W)) (A n W Fs a) : ℕ) : ℝ)) ≤ linBound c n 1 W ∧
      ∀ a : ℕ, a ≤ n * W →
        ((gSpace (n + 1) (betaFor 1 (n * W)) (A n W Fs a) : ℕ) : ℝ) ≤ logSpace c n 1 W

/-- The number of satisfying assignments of `F` of weight `Σ_{φ(i)} w(i) = a`. -/
noncomputable def moCount {n W : ℕ} (F : Clauses n) (w : Fin n → Fin (W + 1)) (a : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun φ : Fin n → Bool =>
    (∀ cl ∈ F, ∃ l ∈ cl, φ l.1 = l.2) ∧ (∑ i, if φ i then (w i : ℕ) else 0) = a).card

/-- Row (K) Min-Ones `k`-SAT with variable weights, the number of satisfying assignments of each
weight. -/
def TabKMinOnesLogW : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∃ A : (n W : ℕ) → Clauses n → ℕ → List (RInstr (KQ n W)),
    ∀ (n W : ℕ) (F : Clauses n), 1 ≤ W → (∀ cl ∈ F, cl.length ≤ k) →
      (∀ (w : Fin n → Fin (W + 1)) (f : Polynomial ℤ), IsGaloisModulus 2 (betaFor 1 (n * W)) f →
        ∀ a : ℕ, a ≤ n * W →
        ∃ u : ZMod (2 ^ (n + 1)),
          algebraMap (ZMod (2 ^ (n + 1))) (GalRing 2 (n + 1) f) u =
            rrun (kOracleG w (n + 1) (betaFor 1 (n * W)) f) (A n W F a) 0 ∧
          u.val = moCount F w a) ∧
      (∑ a ∈ Finset.range (n * W + 1),
          ((gCost (n + 1) (betaFor 1 (n * W)) (A n W F a) : ℕ) : ℝ)) ≤ linBound c n 1 W ∧
      ∀ a : ℕ, a ≤ n * W →
        ((gSpace (n + 1) (betaFor 1 (n * W)) (A n W F a) : ℕ) : ℝ) ≤ logSpace c n 1 W

/-- The weight of the variable `x_{v,i}` (numbered by `finProdFinEquiv`): the cost of colour `i`
at `v`. -/
def colW {n q W : ℕ} (cost : Fin n → Fin q → Fin (W + 1)) : Fin (n * q) → Fin (W + 1) :=
  fun x => cost (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2

/-- The number of proper `q`-colourings of `G` of cost `Σ_v cost(v, col v) = a`. -/
noncomputable def colCount {n q W : ℕ} (G : SimpleGraph (Fin n))
    (cost : Fin n → Fin q → Fin (W + 1)) (a : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun col : Fin n → Fin q =>
    (∀ u v, G.Adj u v → col u ≠ col v) ∧ (∑ v, (cost v (col v) : ℕ)) = a).card

/-- Row (K) Minimum-Cost `q`-Colouring with vertex–colour costs, the number of proper colourings
of each cost `a ≤ n W`: programs over `𝔾_{2,qn+1,β}`, `β = betaFor 1 (qnW)`, reading the costs
through the coefficient queries of the variables `x_{v,i}`; time `linBound c n 1 W`, space
`logSpace c n 1 W`, `c` after `q`. -/
def TabKColourLogW : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ c : ℝ, 0 < c ∧
    ∃ A : (n W : ℕ) → SimpleGraph (Fin n) → ℕ → List (RInstr (KQ (n * q) W)),
    ∀ (n W : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ W →
      (∀ (cost : Fin n → Fin q → Fin (W + 1)) (f : Polynomial ℤ),
        IsGaloisModulus 2 (betaFor 1 (n * q * W)) f →
        ∀ a : ℕ, a ≤ n * W →
        ∃ u : ZMod (2 ^ (n * q + 1)),
          algebraMap (ZMod (2 ^ (n * q + 1))) (GalRing 2 (n * q + 1) f) u =
            rrun (kOracleG (colW cost) (n * q + 1) (betaFor 1 (n * q * W)) f) (A n W G a) 0 ∧
          u.val = colCount G cost a) ∧
      (∑ a ∈ Finset.range (n * W + 1),
          ((gCost (n * q + 1) (betaFor 1 (n * q * W)) (A n W G a) : ℕ) : ℝ)) ≤
        linBound c n 1 W ∧
      ∀ a : ℕ, a ≤ n * W →
        ((gSpace (n * q + 1) (betaFor 1 (n * q * W)) (A n W G a) : ℕ) : ℝ) ≤ logSpace c n 1 W

end TabK

/-! ## Rows (G) of `tab:weighted` -/

/-- The time bound `2^{c m/√log₂(2+m)} (m + W + 2)^c` of a (G) row. -/
noncomputable def gBound (c : ℝ) (m W : ℕ) : ℝ :=
  (2 : ℝ) ^ (c * m / Real.sqrt (Real.logb 2 (2 + m))) * ((m : ℝ) + W + 2) ^ c

/-- The space bound `c (m+1)^c (log₂(W+2))^c` of a (G) row. -/
noncomputable def gSpaceB (c : ℝ) (m W : ℕ) : ℝ :=
  c * ((m : ℝ) + 1) ^ c * (Real.logb 2 ((W : ℝ) + 2)) ^ c

/-- Queries of an edge or clause row: `(some (j, b), p)`, the value of constraint `j` with bit `b`
(cut, satisfied) at the point `p`; `(none, p)`, the point `p`. -/
abbrev WQG (m : ℕ) : Type := Option (Fin m × Bool) × ℕ

/-- The oracle over `𝔾_{2,ν,β}`: `y_p^{wt_j}` for `b = true`, `1` for `b = false`; `y_p`. -/
noncomputable def wOracleG {m : ℕ} (wt : Fin m → ℕ) (ν β : ℕ) (f : Polynomial ℤ) :
    WQG m → GalRing 2 ν f
  | (none, p) => teichPt 2 ν β f p
  | (some (j, b), p) => teichPt 2 ν β f p ^ (if b then wt j else 0)

/-- The weight of the cut `(X, V ∖ X)` of the edges `E` (`E j` an edge with its two ends). -/
def cutW {n m : ℕ} (E : Fin m → Fin n × Fin n) (wt : Fin m → ℕ) (X : Finset (Fin n)) : ℕ :=
  ∑ j, if decide ((E j).1 ∈ X) = decide ((E j).2 ∈ X) then 0 else wt j

/-- The number of vertex sets `X` with cut weight `a`. -/
noncomputable def cutCount {n m : ℕ} (E : Fin m → Fin n × Fin n) (wt : Fin m → ℕ) (a : ℕ) : ℕ :=
  (Finset.univ.filter fun X : Finset (Fin n) => cutW E wt X = a).card

/-- Every vertex is an end of an edge. -/
def Covering {n m : ℕ} (E : Fin m → Fin n × Fin n) : Prop := ∀ v, ∃ j, (E j).1 = v ∨ (E j).2 = v

/-- Row (G) Max-Cut with edge weights, the number of cuts of each weight `a ≤ m W`: programs
over `𝔾_{2,n+1,β}`, `β = betaFor 1 (mW)`; time `gBound c m W`, space `gSpaceB c m W`. -/
def TabGMaxCutLogW : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∃ A : (n m : ℕ) → (Fin m → Fin n × Fin n) → (W a : ℕ) → List (RInstr (WQG m)),
    ∀ (n m : ℕ) (E : Fin m → Fin n × Fin n) (W : ℕ), 1 ≤ m → 1 ≤ W →
      (∀ j, (E j).1 ≠ (E j).2) → Covering E →
      (∀ (wt : Fin m → ℕ), (∀ j, wt j ≤ W) →
        ∀ f : Polynomial ℤ, IsGaloisModulus 2 (betaFor 1 (m * W)) f →
        ∀ a : ℕ, a ≤ m * W →
        ∃ u : ZMod (2 ^ (n + 1)),
          algebraMap (ZMod (2 ^ (n + 1))) (GalRing 2 (n + 1) f) u =
            rrun (wOracleG wt (n + 1) (betaFor 1 (m * W)) f) (A n m E W a) 0 ∧
          u.val = cutCount E wt a) ∧
      (∑ a ∈ Finset.range (m * W + 1),
          ((gCost (n + 1) (betaFor 1 (m * W)) (A n m E W a) : ℕ) : ℝ)) ≤ gBound c m W ∧
      ∀ a : ℕ, a ≤ m * W →
        ((gSpace (n + 1) (betaFor 1 (m * W)) (A n m E W a) : ℕ) : ℝ) ≤ gSpaceB c m W

/-- The satisfied weight of `φ`: the sum of the weights of the clauses it satisfies. -/
def satW {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (wt : Fin m → ℕ) (φ : Fin n → Bool) : ℕ :=
  ∑ j, if (F j).any (fun l => φ l.1 == l.2) then wt j else 0

/-- The number of assignments of satisfied weight `a`. -/
def satCount {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (wt : Fin m → ℕ) (a : ℕ) : ℕ :=
  (Finset.univ.filter fun φ : Fin n → Bool => satW F wt φ = a).card

/-- Row (G) Max-`k`-SAT with clause weights, the number of assignments of each satisfied weight
`a ≤ m W`: clauses nonempty, of at most `k` literals, every variable in some clause; programs
over `𝔾_{2,n+1,β}`, `β = betaFor 1 (mW)`; time `gBound c m W`, space `gSpaceB c m W`, `c` after
`k`. -/
def TabGMaxKSatLogW : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∃ A : (n m : ℕ) → (Fin m → List (Fin n × Bool)) → (W a : ℕ) → List (RInstr (WQG m)),
    ∀ (n m : ℕ) (F : Fin m → List (Fin n × Bool)) (W : ℕ), 1 ≤ m → 1 ≤ W →
      (∀ j, F j ≠ []) → (∀ j, (F j).length ≤ k) → (∀ x, ∃ j, ∃ l ∈ F j, l.1 = x) →
      (∀ (wt : Fin m → ℕ), (∀ j, wt j ≤ W) →
        ∀ f : Polynomial ℤ, IsGaloisModulus 2 (betaFor 1 (m * W)) f →
        ∀ a : ℕ, a ≤ m * W →
        ∃ u : ZMod (2 ^ (n + 1)),
          algebraMap (ZMod (2 ^ (n + 1))) (GalRing 2 (n + 1) f) u =
            rrun (wOracleG wt (n + 1) (betaFor 1 (m * W)) f) (A n m F W a) 0 ∧
          u.val = satCount F wt a) ∧
      (∑ a ∈ Finset.range (m * W + 1),
          ((gCost (n + 1) (betaFor 1 (m * W)) (A n m F W a) : ℕ) : ℝ)) ≤ gBound c m W ∧
      ∀ a : ℕ, a ≤ m * W →
        ((gSpace (n + 1) (betaFor 1 (m * W)) (A n m F W a) : ℕ) : ℝ) ≤ gSpaceB c m W

/-- Queries of a 2-CSP: `(some (inl (j, α, β')), p)`, the binary score of constraint `j` at
`(α, β')`; `(some (inr (x, α)), p)`, the unary score of `x` at `α`; `(none, p)`, the point. -/
abbrev CQ2 (n m : ℕ) : Type := Option ((Fin m × ℕ × ℕ) ⊕ (Fin n × ℕ)) × ℕ

/-- The oracle of a 2-CSP over `𝔾_{2,ν,β}`: `y_p` to the power of the score. -/
noncomputable def csp2OracleG {n m : ℕ} (bs : Fin m → ℕ → ℕ → ℕ) (us : Fin n → ℕ → ℕ) (ν β : ℕ)
    (f : Polynomial ℤ) : CQ2 n m → GalRing 2 ν f
  | (none, p) => teichPt 2 ν β f p
  | (some (.inl (j, α, α')), p) => teichPt 2 ν β f p ^ bs j α α'
  | (some (.inr (x, α)), p) => teichPt 2 ν β f p ^ us x α

/-- The score of an assignment: the binary scores of the constraints `E j` and the unary scores. -/
def csp2Score {n m : ℕ} (dom : Fin n → ℕ) (E : Fin m → Fin n × Fin n) (bs : Fin m → ℕ → ℕ → ℕ)
    (us : Fin n → ℕ → ℕ) (φ : (x : Fin n) → Fin (dom x)) : ℕ :=
  (∑ j, bs j (φ (E j).1) (φ (E j).2)) + ∑ x, us x (φ x)

/-- The number of assignments of score `a`. -/
def csp2Count {n m : ℕ} (dom : Fin n → ℕ) (E : Fin m → Fin n × Fin n) (bs : Fin m → ℕ → ℕ → ℕ)
    (us : Fin n → ℕ → ℕ) (a : ℕ) : ℕ :=
  (Finset.univ.filter fun φ : (x : Fin n) → Fin (dom x) => csp2Score dom E bs us φ = a).card

/-- Row (G) Max 2-CSP with domains of size `2, …, d`, binary scores on the pairs `E j` and unary
scores on every variable, all in `{0, …, W}`, every variable in some pair; the number of
assignments of each score `a ≤ (m + n) W`: programs over `𝔾_{2,ν,β}`, `ν = size(Π dom)`,
`β = betaFor 1 ((m + n) W)`; time `gBound c m W`, space `gSpaceB c m W`, `c` after `d`. -/
def TabGMax2CspLogW : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, 0 < c ∧
    ∃ A : (n m : ℕ) → (Fin n → ℕ) → (Fin m → Fin n × Fin n) → (W a : ℕ) →
      List (RInstr (CQ2 n m)),
    ∀ (n m : ℕ) (dom : Fin n → ℕ) (E : Fin m → Fin n × Fin n) (W : ℕ), 1 ≤ m → 1 ≤ W →
      (∀ x, 2 ≤ dom x ∧ dom x ≤ d) → (∀ j, (E j).1 ≠ (E j).2) → Covering E →
      (∀ (bs : Fin m → ℕ → ℕ → ℕ) (us : Fin n → ℕ → ℕ), (∀ j α α', bs j α α' ≤ W) →
        (∀ x α, us x α ≤ W) →
        ∀ f : Polynomial ℤ, IsGaloisModulus 2 (betaFor 1 ((m + n) * W)) f →
        ∀ a : ℕ, a ≤ (m + n) * W →
        ∃ u : ZMod (2 ^ Nat.size (∏ x, dom x)),
          algebraMap (ZMod (2 ^ Nat.size (∏ x, dom x))) (GalRing 2 (Nat.size (∏ x, dom x)) f) u =
            rrun (csp2OracleG bs us (Nat.size (∏ x, dom x)) (betaFor 1 ((m + n) * W)) f)
              (A n m dom E W a) 0 ∧
          u.val = csp2Count dom E bs us a) ∧
      (∑ a ∈ Finset.range ((m + n) * W + 1),
          ((gCost (Nat.size (∏ x, dom x)) (betaFor 1 ((m + n) * W)) (A n m dom E W a) : ℕ) : ℝ)) ≤
        gBound c m W ∧
      ∀ a : ℕ, a ≤ (m + n) * W →
        ((gSpace (Nat.size (∏ x, dom x)) (betaFor 1 ((m + n) * W)) (A n m dom E W a) : ℕ) : ℝ) ≤
          gSpaceB c m W

/-- The number of vertex sets `X` with `|X| = s` and cut weight `a`. -/
noncomputable def bisCount {n m : ℕ} (E : Fin m → Fin n × Fin n) (wt : Fin m → ℕ) (a s : ℕ) :
    ℕ :=
  (Finset.univ.filter fun X : Finset (Fin n) => X.card = s ∧ cutW E wt X = a).card

/-- The degree bound `β` of the bisection rows: `betaFor 1 ((m + n)(n + 1) W)`. -/
def bisBeta (n m W : ℕ) : ℕ := betaFor 1 ((m + n) * ((n + 1) * W))

/-- Row (G) Minimum and Maximum Bisection with edge weights: the number of vertex sets of each
size `s ≤ n` and cut weight `a ≤ m W` (a bisection has `s = ⌊n/2⌋`), every vertex an end of an
edge; programs over `𝔾_{2,n+1,β}`, `β = bisBeta n m W`, oracle `wOracleG` with the weights
`(n+1) wt_j`; time `gBound c m W` (summed over all `(a, s)`), space `gSpaceB c m W`. -/
def TabGBisectionLogW : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∃ A : (n m : ℕ) → (Fin m → Fin n × Fin n) → (W a s : ℕ) → List (RInstr (WQG m)),
    ∀ (n m : ℕ) (E : Fin m → Fin n × Fin n) (W : ℕ), 1 ≤ m → 1 ≤ W →
      (∀ j, (E j).1 ≠ (E j).2) → Covering E →
      (∀ (wt : Fin m → ℕ), (∀ j, wt j ≤ W) →
        ∀ f : Polynomial ℤ, IsGaloisModulus 2 (bisBeta n m W) f →
        ∀ a s : ℕ, a ≤ m * W → s ≤ n →
        ∃ u : ZMod (2 ^ (n + 1)),
          algebraMap (ZMod (2 ^ (n + 1))) (GalRing 2 (n + 1) f) u =
            rrun (wOracleG (fun j => (n + 1) * wt j) (n + 1) (bisBeta n m W) f)
              (A n m E W a s) 0 ∧
          u.val = bisCount E wt a s) ∧
      (∑ a ∈ Finset.range (m * W + 1), ∑ s ∈ Finset.range (n + 1),
          ((gCost (n + 1) (bisBeta n m W) (A n m E W a s) : ℕ) : ℝ)) ≤ gBound c m W ∧
      ∀ a s : ℕ, a ≤ m * W → s ≤ n →
        ((gSpace (n + 1) (bisBeta n m W) (A n m E W a s) : ℕ) : ℝ) ≤ gSpaceB c m W

end RingCSPSpecSpaceLogW2
