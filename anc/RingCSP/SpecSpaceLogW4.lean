/-
Ring CSP paper, Lean specification: phase 4 of the space bounds in `log W`, the two rows of
`tab:weighted` that phases 2 and 3 leave open: Max-SAT with clauses of any width (G) and Partial
Max-`k`-SAT (K) (statements only, no proofs).

## What the paper says

* `tab:weighted`, row (G) Max-SAT: clause weights in `{0, …, W}`, clauses of any width, parameter
  `p` the number of literal occurrences. The constraint of a clause `c` has value `t^{wt(c)}` on
  its satisfying assignments and `1` on the others; it has bond dimension `2` (`rem:bond-two`), so
  the row is `cor:small-width`(`it:sw-structured`) over the ring of the proof of `cor:genfun`, in
  time `2^{O(p/√log(2+p))}` times a polynomial in `W` and the instance size.
* `tab:weighted`, row (K) Partial Max-`k`-SAT: any hard `k`-clauses, soft constraints of width at
  most `k` and total width at most `A n`, parameter `n` the number of variables; the soft
  constraints are the constraints of `𝒞` of `thm:weighted-rate`, in time
  `2^{O(n log log n/√log n)}` times a polynomial in `W` and the instance size.
* `prop:space`(`it:space-costs`): computing the coefficients one at a time, the rows (G) and (K)
  of `tab:weighted` meet their time bounds in space polynomial in the input size and `log W`.

## What is stated here

The register model over the Galois ring `𝔾_{2,ν,β}` of `RingCSPSpecSpaceLogW` and `RingCSPSpecSpaceLogW2`
(model A of `RingCSPSpecSpaceLogW3`): one register program per target `a`, register `0` ends with the
image of `u ∈ ℤ/2^ν` with `u.val` the number of solutions of cost `a`; the SUM of the bit costs
over all targets is bounded, and the space of every program. Weights are read only through
queries; the program may depend on the instance structure (clauses, scopes, tables) and on `a`,
not on the weights nor on the modulus `f` (every admissible `f`).

* `TabGMaxSatLogW` (row (G) Max-SAT): the queries and oracle `wOracleG` of
  `RingCSPSpecSpaceLogW2.TabGMaxKSatLogW` (the value `y_p^{wt_j}` or `1` of clause `j` at the point
  `p`, and the point), the count `satCount`, the hypotheses of `TabGMaxKSatLogW` without the
  width bound `k`; time `gBound c p W` and space `gSpaceB c p W` with `p = litOcc F`, the number
  of literal occurrences.
* `TabKPartialMaxSatLogW` (row (K) Partial Max-`k`-SAT): hard clauses `H` of at most `k`
  literals, soft constraints `j < s` with scope lists `sc j` (nonempty, at most `k` variables,
  total length at most `A n`) and tables `tab j : List Bool → Bool` (constraint `j` is satisfied
  by `φ` iff `tab j ((sc j).map φ)`), soft weights `wt j ∈ {0, …, W}` read through the
  coefficient queries `KQ s W` and the oracle `kOracleG` of the (K) rows of `RingCSPSpecSpaceLogW2`;
  the count `pmCount` of assignments satisfying every hard clause with soft weight `a`, for every
  `a ≤ s W`; time `linBound c n 1 W`, space `logSpace c n 1 W`, `c` after `k` and `A`.

## Deviations

1. The register model of `RingCSPSpecSpaceLogW` (its deviations 1–5): oracle answers and the
   Teichmüller points are free beyond their query cost, program text is free and non-uniform in
   the instance structure, the search for `f` is not charged, and space is in terms of the
   parameter and `log₂ W`, not of the input size (the input is queried, not stored). No size
   factor of the instance appears in the bounds: in this model the text of the program, which
   carries the instance structure, is free; the paper's polynomial factor in the instance size is
   absorbed. In the Max-SAT row the instance size is at most `p` plus the variables, and every
   variable occurs.
2. `ν` and `β` are those of the encodings the proofs use, not the least ones: Max-SAT over
   `𝔾_{2,n+p+1,β}` with `β = betaFor 1 (p W)` (the paper's bond variables become `p` auxiliary
   Boolean variables, one per literal occurrence, and the cost bound `p W ≥ m W` is the one of the
   encoded shape); Partial Max-`k`-SAT over `𝔾_{2,n+s+1,β}` with `β = betaFor 1 ((n+s) W)`
   (one indicator variable per soft constraint). Both are polynomial in the parameter and
   `log W` (`n ≤ p`; `s ≤ A n`), so the space claim is unaffected, and the counts are `≤ 2^n`, so
   the exactness clause holds a fortiori.
3. Max-SAT: clauses may repeat literals or contain a variable with both signs; every variable
   occurs in some clause and `m ≥ 1` (the paper's reduction drops unused variables, each a
   factor `2`); the targets are `a ≤ m W`.
4. Partial Max-`k`-SAT: `A` and `k` are natural numbers (`⌈A⌉` for a real `A`); soft scopes are
   nonempty (a constant soft constraint is a fixed shift of the cost) and may repeat a variable
   (the table then reads the same value twice). Hard clauses may be empty (then nothing is
   counted). The bounds are in `n` only, with `s ≤ A n` absorbed in `c`. The number of hard
   clauses is not bounded: as in the (K) rows of `RingCSPSpecSpaceLogW2` (its deviation 5), the free
   program text carries them, and the paper's polynomial factor in the instance size is
   absorbed. A soft constraint has value `t^{wt j}` where its table holds and `1` elsewhere (the
   usual Partial Max-SAT reading); the paper allows any constraints of `𝒞`, with `t`-powers of
   several weights, which is not stated here.
5. Max-SAT at `n = 0`: the hypotheses (`m ≥ 1`, nonempty clauses over `Fin 0`) are
   contradictory, as in `TabGMaxKSatLogW`; Partial Max-`k`-SAT at `n = 0` forces `s = 0`.
-/
module

public import RingCSP.SpecSpaceLogW2

@[expose] public section

namespace RingCSPSpecSpaceLogW4

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecWRate

/-! ## Row (G) Max-SAT of `tab:weighted` -/

/-- The number `p = Σ_j |F j|` of literal occurrences. -/
def litOcc {n m : ℕ} (F : Fin m → List (Fin n × Bool)) : ℕ := ∑ j, (F j).length

/-- Row (G) Max-SAT with clause weights and clauses of any width, the number of assignments of
each satisfied weight `a ≤ m W`: clauses nonempty, every variable in some clause; programs over
`𝔾_{2,n+p+1,β}`, `p = litOcc F`, `β = betaFor 1 (pW)`; time `gBound c p W`, space
`gSpaceB c p W`. -/
def TabGMaxSatLogW : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∃ A : (n m : ℕ) → (Fin m → List (Fin n × Bool)) → (W a : ℕ) → List (RInstr (WQG m)),
    ∀ (n m : ℕ) (F : Fin m → List (Fin n × Bool)) (W : ℕ), 1 ≤ m → 1 ≤ W →
      (∀ j, F j ≠ []) → (∀ x, ∃ j, ∃ l ∈ F j, l.1 = x) →
      (∀ (wt : Fin m → ℕ), (∀ j, wt j ≤ W) →
        ∀ f : Polynomial ℤ, IsGaloisModulus 2 (betaFor 1 (litOcc F * W)) f →
        ∀ a : ℕ, a ≤ m * W →
        ∃ u : ZMod (2 ^ (n + litOcc F + 1)),
          algebraMap (ZMod (2 ^ (n + litOcc F + 1))) (GalRing 2 (n + litOcc F + 1) f) u =
            rrun (wOracleG wt (n + litOcc F + 1) (betaFor 1 (litOcc F * W)) f) (A n m F W a) 0 ∧
          u.val = satCount F wt a) ∧
      (∑ a ∈ Finset.range (m * W + 1),
          ((gCost (n + litOcc F + 1) (betaFor 1 (litOcc F * W)) (A n m F W a) : ℕ) : ℝ)) ≤
        gBound c (litOcc F) W ∧
      ∀ a : ℕ, a ≤ m * W →
        ((gSpace (n + litOcc F + 1) (betaFor 1 (litOcc F * W)) (A n m F W a) : ℕ) : ℝ) ≤
          gSpaceB c (litOcc F) W

/-! ## Row (K) Partial Max-`k`-SAT of `tab:weighted` -/

/-- Soft constraint `j` is satisfied by `φ`: its table at the values of its scope. -/
def softSat {n s : ℕ} (sc : Fin s → List (Fin n)) (tab : Fin s → List Bool → Bool)
    (φ : Fin n → Bool) (j : Fin s) : Bool :=
  tab j ((sc j).map φ)

/-- The soft weight of `φ`: the sum of the weights of the soft constraints it satisfies. -/
def softW {n s W : ℕ} (sc : Fin s → List (Fin n)) (tab : Fin s → List Bool → Bool)
    (wt : Fin s → Fin (W + 1)) (φ : Fin n → Bool) : ℕ :=
  ∑ j, if softSat sc tab φ j then (wt j : ℕ) else 0

/-- The number of assignments that satisfy every hard clause and have soft weight `a`. -/
noncomputable def pmCount {n s W : ℕ} (H : Clauses n) (sc : Fin s → List (Fin n))
    (tab : Fin s → List Bool → Bool) (wt : Fin s → Fin (W + 1)) (a : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun φ : Fin n → Bool =>
    (∀ cl ∈ H, ∃ l ∈ cl, φ l.1 = l.2) ∧ softW sc tab wt φ = a).card

/-- Row (K) Partial Max-`k`-SAT, the number of assignments satisfying the hard clauses of each
soft weight `a ≤ s W`: hard clauses of at most `k` literals; `s` soft constraints, each a
nonempty scope of at most `k` variables with a table, of total scope length at most `A n`; soft
weights read through the coefficient queries `KQ s W`; programs over `𝔾_{2,n+s+1,β}`,
`β = betaFor 1 ((n+s) W)`; time `linBound c n 1 W`, space `logSpace c n 1 W`, `c` after `k`
and `A`. -/
def TabKPartialMaxSatLogW : Prop :=
  ∀ k A : ℕ, 1 ≤ k → 1 ≤ A → ∃ c : ℝ, 0 < c ∧
    ∃ Alg : (n s W : ℕ) → Clauses n → (Fin s → List (Fin n)) → (Fin s → List Bool → Bool) →
      ℕ → List (RInstr (KQ s W)),
    ∀ (n s W : ℕ) (H : Clauses n) (sc : Fin s → List (Fin n)) (tab : Fin s → List Bool → Bool),
      1 ≤ W → (∀ cl ∈ H, cl.length ≤ k) → (∀ j, sc j ≠ []) → (∀ j, (sc j).length ≤ k) →
      ∑ j, (sc j).length ≤ A * n →
      (∀ (wt : Fin s → Fin (W + 1)) (f : Polynomial ℤ),
        IsGaloisModulus 2 (betaFor 1 ((n + s) * W)) f →
        ∀ a : ℕ, a ≤ s * W →
        ∃ u : ZMod (2 ^ (n + s + 1)),
          algebraMap (ZMod (2 ^ (n + s + 1))) (GalRing 2 (n + s + 1) f) u =
            rrun (kOracleG wt (n + s + 1) (betaFor 1 ((n + s) * W)) f) (Alg n s W H sc tab a) 0 ∧
          u.val = pmCount H sc tab wt a) ∧
      (∑ a ∈ Finset.range (s * W + 1),
          ((gCost (n + s + 1) (betaFor 1 ((n + s) * W)) (Alg n s W H sc tab a) : ℕ) : ℝ)) ≤
        linBound c n 1 W ∧
      ∀ a : ℕ, a ≤ s * W →
        ((gSpace (n + s + 1) (betaFor 1 ((n + s) * W)) (Alg n s W H sc tab a) : ℕ) : ℝ) ≤
          logSpace c n 1 W

end RingCSPSpecSpaceLogW4
