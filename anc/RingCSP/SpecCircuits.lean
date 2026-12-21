/-
Ring CSP paper, Lean specification: `thm:circuits` (quantum circuits with arbitrary gates) on
single-tape Turing machines (statements only, no proofs).

## The statement of `thm:circuits`

A quantum circuit on `n` qubits with `m` gates is a product `U = G_m ⋯ G_1` in which every gate
`G_j` is a complex `2^{k_j} × 2^{k_j}` matrix acting on `k_j` of the qubits, extended by the identity
on the others; gates need not be unitary. For `x, y ∈ {0,1}^n` the amplitude `⟨y|U|x⟩` is the entry
of `U` in row `y` and column `x`. Fix a number field `K = ℚ(ϑ) ⊆ ℂ`, `ϑ` an algebraic integer
with minimal polynomial `φ`; an element of `K` is given by its rational coordinates in the basis
`1, ϑ, …, ϑ^{deg φ − 1}`, and its height is the largest bit length of a numerator or denominator
of a coordinate. Gates are approximable if every entry can be approximated within `2^{-b'}` in
time `poly(b')`. Let `k ≥ 1`, `m ≥ 1`, every gate act on at most `k` qubits.

* (a) `it:circ-exact`: if all entries lie in `K` and have height at most `b ≥ 1`, then `⟨y|U|x⟩`
  can be computed exactly in time `2^{O(km/√log(2+m))} poly(n, b)`, the constant depending on
  `K` and `ϑ`.
* (b) `it:circ-approx`: if the gates are approximable and have operator norm at most `1`, then for
  every `ε ∈ (0,1)` the amplitude can be computed within `ε` in time
  `2^{O(km/√log(2+m))} poly(n, log(1/ε))`.

Both algorithms are deterministic. For a fixed finite gate set, (a) is the bound of Gheorghiu and
Gupte, "Subexponential-Time Classical Sampling of Quantum Circuits from Not ETH"
(https://hexagonmath.org/2611.01287v1).

The proof of (a) builds a read-twice instance (one Boolean variable per wire segment, one
constraint per gate with the entries of `q_j G_j`, `q_j` the common denominator, and one
constraint each fixing the first and last segment of every qubit to `x_i`, `y_i`), applies
`cor:small-width` (item `it:sw-tensor`) over `(ℤ/2^N)[t]/(φ)` with `N = O(4^k b m + k m)`, lifts
the coordinates, divides by `q_1 ⋯ q_m`, and converts operations to running time with `rem:cost`.
The proof of (b) rounds the entries to multiples of `2^{-b}`, `b = ⌈log(m/ε)⌉ + k + 3`, bounds the
error by telescoping (`‖G_j‖ ≤ 1`, `‖G̃_j − G_j‖ ≤ 2^{k+1−b}`), and applies (a) over `ℚ(i)`.

## Model

As `RingCSPSpecCont`, `RingCSPSpecGroup3` and `RingCSPSpecHamSparse`: a Cslib single-tape Turing machine, every
step counts, one machine fixed before the instance (in (a): one machine for each `φ`), inputs and
outputs are binary words written in the tape alphabet `Γ` through an injective `enc : Bool → Γ`,
and `OutputsWithinTime` bounds the running time. Single-tape machines are deterministic.

## Circuits and amplitudes (`Gate`, `Circ`, `amp`)

A gate (`Gate α`) is a list `qubits` of distinct qubits `< n` (its arity `k_j` is the length) and
its matrix as a row-major list of `4^{k_j}` entries: entry `(r, c)` is `mat[r · 2^{k_j} + c]`. A
basis state is `z : Fin n → Bool`; its local index on the gate is `Σ_i 2^i z(qubits[i])` (the
first qubit of the list is the least significant bit, as in `RingCSPSpecGroup3.WConstr.val`). The
extended gate (`gateMat`) has entry `(y, x)` equal to `G[local y, local x]` if `y` and `x` agree
on every qubit outside `qubits`, and `0` otherwise; this is `G_j ⊗ I` up to the order of the
tensor factors. `circMat` is the product `G_m ⋯ G_1` (the list of gates is in the order
`G_1, …, G_m`, so the first gate acts first) and `amp C` is its entry in row `y` and column `x`.
`amp` is defined over every commutative ring; it is a mathematical object (a sum over `2^n`
basis states in every product), not an algorithm. A circuit (`Circ α`) carries `n`, `x`, `y` (as
lists of `n` bits; bit `i` is qubit `i`) and its gates.

## Part (a): `CircExact`

`φ ∈ ℤ[t]` is monic of degree `d ≥ 1`, and the ring is `Kφ φ = ℚ[t]/(φ)` (`AdjoinRoot`). An entry
is a list of `d` rationals, its coordinates; `ofCoords φ l = Σ_i l_i t^i`. The height of a
rational is the larger of the bit lengths (`Nat.size`) of its numerator and denominator (Lean's
`ℚ` is in lowest terms with positive denominator). Input:
`encNats (n :: m :: x ++ y ++ gates)` with bits as `0, 1` and every gate written as its arity,
its qubits, and its entries, every coordinate as `zcode num, den`. Output: a common denominator
`D ≥ 1` and the `d` numerators `N_0, …, N_{d−1}`, written as `encNats (D :: zcode N_0 :: ⋯)`; the
`i`-th coordinate of `⟨y|U|x⟩` is `N_i/D`, and the fractions need NOT be reduced (the machine may
output the product of the denominators of the gate entries as `D`). Coordinates in `ℚ[t]/(φ)` are
unique (the powers `1, t, …, t^{d−1}` form a basis, `AdjoinRoot.powerBasis'`), so the VALUE of the
output is determined, but the output WORD is not: `(N, D)` and `(2N, 2D)` are both accepted. Time:
`c · ⌈2^{c₀ k m/√log₂(2+m)}⌉ · (n + b + 1)^e`; `c₀ > 0`, `c`, `e` and the machine depend on `φ`
only.

## Part (b): `CircApprox`

The true gates are complex matrices (`Gate ℂ`) with operator norm at most `1`
(`IsContraction`: `Σ_r |(G v)_r|² ≤ Σ_r |v_r|²` for every `v ∈ ℂ^{2^{k_j}}`). No approximability
hypothesis is imposed: part (b) is stated for ALL complex gates of operator norm at most `1` (see
deviation 3). The machine receives `s` (the target error is `ε = 2^{-s}`), a precision
`p ≥ s + ⌈log₂ m⌉ + k + 3`, and the circuit with every entry replaced by a dyadic Gaussian rational
`(a + i a')/2^p` (`a, a' ∈ ℤ`) whose real and imaginary parts are within `2^{-p}` of those of the
true entry (`Approximates`). Input: `encNats (s :: p :: n :: m :: x ++ y ++ gates)`, every entry as
`zcode a, zcode a'`. The machine may ignore `s`: `p` alone determines the accuracy it must reach,
and `s` is kept in the input because the paper's algorithm is given `ε` and chooses the precision
(deviation 3). Output: two numerators `N₁, N₂ ∈ ℤ` and a common denominator `D ≥ 1`, written as
`encNats (D :: zcode N₁ :: zcode N₂ :: [])`, with `z = (N₁ + i N₂)/D` within `2^{-s}` of the
amplitude `⟨y|U|x⟩` of the TRUE circuit; the fractions need NOT be reduced, and the output word is
far from unique (any `z` within `2^{-s}` is accepted). Time:
`c · ⌈2^{c₀ k m/√log₂(2+m)}⌉ · (n + p + 1)^e`, constants absolute.

## Auxiliary statements for the proof layer

Two named `Prop`s are offered for convenience, neither of which is part of `ThmCircuits`:
`OfCoordsInj` (coordinates of length `d` determine the element of `ℚ[t]/(φ)`, so the value of the
output of (a) is well defined) and `AmpMap` (`amp` commutes with ring homomorphisms, entrywise).
They are statements only; the proof layer proves them if it needs them.

## Deviations from the paper

1. **Ring of part (a).** The paper fixes a number field `K = ℚ(ϑ) ⊆ ℂ` with `ϑ` an algebraic
   integer and `φ` its minimal polynomial. Here `φ` is any monic integer polynomial of degree
   `≥ 1`, not necessarily irreducible, and the amplitude is computed in `ℚ[t]/(φ)`, which is a
   field iff `φ` is irreducible over `ℚ`. The proof needs only that `ℤ[t]/(φ)` is a free
   `ℤ`-module with basis `1, t, …, t^{d−1}` (true for every monic `φ`), that reduction modulo
   `2^N` acts on coordinates, and that multiplication by `t` has integer coefficients bounded in
   terms of `φ`; it never divides by a non-rational element. For the minimal polynomial `φ` of
   `ϑ`, the map `t ↦ ϑ` is an injective ring homomorphism `ℚ[t]/(φ) → ℂ` onto `K`, and amplitudes
   commute with ring homomorphisms (entrywise), so the coordinates of the amplitude in `ℚ[t]/(φ)`
   are those of `⟨y|U|x⟩ ∈ K` in the basis `1, ϑ, …`. The statement is therefore the paper's for
   every `K` and `ϑ`, and slightly more general. This last link is INFORMAL: the isomorphism
   `ℚ[t]/(φ) ≅ K = ℚ(ϑ) ⊆ ℂ` for the minimal polynomial `φ` of `ϑ` is not part of what is
   formalised, and neither is the number field `K` itself; the Lean statement speaks only about
   `Kφ φ = ℚ[t]/(φ)`. The transport is `AdjoinRoot.lift` with `t ↦ ϑ` together with `AmpMap`
   (amplitudes commute with ring homomorphisms), which the proof layer may state and prove, but
   the identification of the output with the coordinates of an element of a subfield of `ℂ` is a
   step the reader makes.
2. **Time bound of part (a).** `2^{O(km/√log(2+m))} poly(n, b)` becomes
   `c · ⌈2^{c₀ k m/√log₂(2+m)}⌉ · (n + b + 1)^e` with `c₀ > 0`, `c`, `e` depending on `φ` only (the
   paper: the constant in the exponent depends on `K` and `ϑ`). `k` and `m` do not enter the
   polynomial factor: as in the paper, `poly(4^k, m)` is absorbed into the exponential
   (`4^k m ≤ 2^{O(km/√log(2+m))}` for `m ≥ 1`). `b` and `k` are hypotheses (upper bounds on the
   heights and on the arities), not part of the input, as in the paper. Logarithms are binary
   (`Real.logb 2`).
   The form `(n + b + 1)^e` chosen here is EQUIVALENT, up to the constants `c`, `c₀`, `e`, to the
   form `(|input| + 1)^e` in which the polynomial factor is a polynomial in the length of the input
   word. In one direction, the input length is at least `n` and at most `poly(n, m, 4^k, b')`,
   where `b'` is the largest height actually occurring (at most `4^k d` coordinates of height
   `≤ b'` per gate, at most `k` qubit indices `< n` per gate, `2n` bits for `x, y`), so
   `(|input| + 1)^e ≤ poly(n, b') · poly(4^k, m)`, and `poly(4^k, m)` is absorbed into
   `2^{c₀ k m/√log₂(2+m)}` (the absorption `4^k m ≤ 2^{O(km/√log₂(2+m))}` above). In the other
   direction, `b` may be much larger than the input (nothing forbids a huge `b` with small entries),
   but the machine can read from the input the largest height `b'` actually occurring and the
   largest arity `k'`, and `(n + b' + 1)^e ≤ (|input| + 1)^e`; the bound is monotone in `b` and in
   `k`, so a machine meeting the `(|input| + 1)^e` form for `(k', b')` meets the `(n + b + 1)^e`
   form for every admissible `(k, b)`. The `(n + b + 1)^e` form is kept because it is the paper's
   `poly(n, b)`; a proof may go through the `(|input| + 1)^e` form and then use this argument.
   Part (b) is different: there the dependence on the precision `p` is deliberate and is NOT
   absorbed into the input length, because `p` is given in binary, so `|input|` may be as small as
   about `log p` while the running time must be allowed to grow polynomially in `p`.
3. **Model of approximable gates (part (b)).** The paper's machine obtains, for any `b'` it
   chooses, approximations within `2^{-b'}` of the entries in time `poly(b')` each. Cslib's
   single-tape machines have no oracles, so here the caller supplies the approximations, already
   rounded: the input carries a precision `p` and entries `(a + i a')/2^p` within `2^{-p}` of the
   true entries in the real and the imaginary part, which is what the rounding step of the proof
   produces (from approximations within `2^{-p-1}`). The `m 4^k` approximation calls and the
   rounding are therefore not charged; in the paper they cost `m 4^k poly(k, log(m/ε))`, which its
   bound absorbs. The precision is any `p ≥ s + ⌈log₂ m⌉ + k + 3` (the paper's
   `b = ⌈log(m/ε)⌉ + k + 3`, with `⌈log₂(m/ε)⌉ ≤ s + ⌈log₂ m⌉` for `ε = 2^{-s}`), and `s` is kept
   in the input only to mirror the paper's interface; the machine may ignore it. The time is
   `c · ⌈2^{c₀ k m/√log₂(2+m)}⌉ · (n + p + 1)^e`: for the least admissible `p` this is the paper's
   `2^{O(km/√log(2+m))} poly(n, log(1/ε))` (the factor `poly(k, log m)` is absorbed into the
   exponential), and a caller may supply more precision at a polynomial cost. The error analysis
   (operator norm `≤ 1`, Frobenius bound, telescoping) is part of what must be proved: the
   statement speaks about the amplitude of the TRUE complex gates.
   Because the approximations are supplied, the hypothesis "the gates are approximable" is not
   needed and is NOT imposed: the statement holds for every complex circuit whose gates have
   operator norm at most `1`, which is a strengthening of the paper's part (b), offset by the
   `m 4^k` approximation calls and the rounding, which are not charged. The notion "approximable"
   itself is therefore NOT formalised anywhere in this file, and the step from this statement to
   the paper's `it:circ-approx` is INFORMAL: given approximable gates and `ε = 2^{-s}`, one calls
   the approximation procedure at precision `p + 1` for `p = s + ⌈log₂ m⌉ + k + 3`, rounds the
   `2 m 4^k` returned values to multiples of `2^{-p}` (which gives approximations within `2^{-p}`,
   so `Approximates p`), and feeds the result to the machine of `CircApprox`; the cost of those
   calls, `m 4^k poly(k, log(m/ε))`, is what the paper's bound absorbs and what is not accounted
   for here.
   Alternative not taken: an Algolean query program (`Prog` with oracle queries, as in
   `RingCSPSpecProg.lean`) that asks for the approximations at a precision of its choice. Its
   continuations are free Lean functions, so the bookkeeping (and here the whole exact computation
   over `ℚ(i)`) would be uncharged (the hole described in the headers of `RingCSPSpecProg.lean` and
   `RingCSPSpecCont.lean`); a faithful oracle model would need oracle Turing machines, which Cslib does
   not provide.
4. **Precision of part (b).** `ε ∈ (0,1)` becomes `ε = 2^{-s}` for an integer `s ≥ 0` (given in
   the input). Any `ε ∈ (0,1)` is reduced to `s = ⌈log₂(1/ε)⌉`, which changes the time by a
   constant factor. `s = 0` (`ε = 1`) is allowed, a harmless extension. The error bound is `≤`
   (the paper's proof gives `<`).
5. **Operator norm.** "Operator norm at most `1`" is stated for the `2^{k_j} × 2^{k_j}` gate
   matrix with respect to the Euclidean norm, explicitly as `‖G v‖₂² ≤ ‖v‖₂²` (`IsContraction`),
   not through Mathlib's `Matrix.l2OpNorm` (a scoped instance); the two are equivalent. The
   extended gate `G_j ⊗ I` then also has norm `≤ 1` (to be proved).
6. **Encodings and unreduced output.** The rationals of the INPUT of (a) are written as
   `zcode num, den` (`zcode` of `RingCSPSpecHamSparse`, a bijection `ℤ → ℕ`) and are in lowest terms,
   because Lean's `ℚ` is. The OUTPUT is not: the machine is not required to reduce fractions, since
   a gcd computation is cheap but reducing is no part of the algorithm. The output of (a) is a
   denominator `D ≥ 1` and `d` numerators `N_i` with `i`-th coordinate `N_i/D` (the natural `D` is
   `q_1 ⋯ q_m`, the product of the denominators of the gate entries; no least common multiple is
   needed), and the output of (b) is `D ≥ 1`, `N₁`, `N₂` with `(N₁ + i N₂)/D` within `2^{-s}`. A
   single common denominator for all `d` coordinates suffices, again because the algorithm divides
   the integer coordinates of `P` by one number. Consequently the output WORD of (a) is not
   determined by the input, although its VALUE is; the specification quantifies existentially over
   `(N, D)`, so a prover may choose any representation. In (b) the machine is likewise not required
   to output a dyadic number or one of small height (a proof through (a) outputs the exact
   amplitude of the rounded circuit, whose height is `O(m(p + k))`).
7. **Circuits.** Gates act on lists of distinct qubits in any order; the order fixes the local
   index (first qubit least significant). Gates of arity `0` (scalars) are allowed and counted in
   `m`; idle qubits are allowed (the input lists `x` and `y` in full, so `n ≤ |input|`). The
   matrices are row-major lists; rows are indexed by the output state `y`, columns by the input
   state `x`. Non-unitary gates are allowed in (a) (as in the paper); in (b) gates have operator
   norm `≤ 1`, as in the paper. `k` is a hypothesis, not part of the input.
8. **Not stated.** The remark after `thm:circuits` on space (through `prop:space`) and the
   comparisons with other bounds are not part of the theorem and are not stated.
-/
module

public import RingCSP.SpecHamSparse

@[expose] public section

namespace RingCSPSpecCircuits

open RingCSPSpecUniform RingCSPSpecHamSparse Polynomial

/-! ## Gates, circuits and amplitudes -/

/-- A gate: the qubits it acts on (distinct, in order) and its matrix as a row-major list. -/
structure Gate (α : Type) where
  qubits : List ℕ
  mat : List α

namespace Gate

variable {α : Type} (g : Gate α)

/-- The number of qubits the gate acts on. -/
def arity : ℕ := g.qubits.length

/-- The dimension `2^{k_j}` of the gate matrix. -/
def dim : ℕ := 2 ^ g.arity

/-- The entry in row `r` and column `c` (`0` outside the list). -/
def entry [Zero α] (r c : ℕ) : α := g.mat.getD (r * g.dim + c) 0

/-- The gate matrix as a `2^{k_j} × 2^{k_j}` matrix. -/
def smallMat [Zero α] : Matrix (Fin g.dim) (Fin g.dim) α := fun r c => g.entry r c

/-- The gate with its entries mapped by `f`. -/
def map {β : Type} (f : α → β) : Gate β := ⟨g.qubits, g.mat.map f⟩

end Gate

/-- A circuit on `n` qubits with input state `x`, output state `y` and gates `G_1, …, G_m` in
this order. -/
structure Circ (α : Type) where
  n : ℕ
  x : List Bool
  y : List Bool
  gates : List (Gate α)

/-- The basis state given by a list of bits (bit `i` is qubit `i`). -/
def basisOf (n : ℕ) (l : List Bool) : Fin n → Bool := fun i => l.getD i false

/-- The value (`0` or `1`) of qubit `q` in the basis state `z` (`0` for `q ≥ n`). -/
def bitAt {n : ℕ} (z : Fin n → Bool) (q : ℕ) : ℕ :=
  if h : q < n then (if z ⟨q, h⟩ then 1 else 0) else 0

/-- The local index `Σ_i 2^i z(qs[i])` of the basis state `z` on the qubits `qs`. -/
def localIdx {n : ℕ} (qs : List ℕ) (z : Fin n → Bool) : ℕ := Nat.ofDigits 2 (qs.map (bitAt z))

/-- The gate extended by the identity on the other qubits: entry `(y, x)` is the gate entry at the
local indices if `y` and `x` agree outside the gate's qubits, and `0` otherwise. -/
def gateMat (R : Type) [CommRing R] (n : ℕ) (g : Gate R) :
    Matrix (Fin n → Bool) (Fin n → Bool) R := fun y x =>
  if ∀ i : Fin n, (i : ℕ) ∉ g.qubits → y i = x i then
    g.entry (localIdx g.qubits y) (localIdx g.qubits x)
  else 0

/-- The circuit matrix `U = G_m ⋯ G_1` (`G_1` is the head of the list). -/
def circMat (R : Type) [CommRing R] (n : ℕ) (gs : List (Gate R)) :
    Matrix (Fin n → Bool) (Fin n → Bool) R :=
  (gs.reverse.map (gateMat R n)).prod

/-- The amplitude `⟨y|U|x⟩`: the entry of `U` in row `y` and column `x`. -/
def amp {R : Type} [CommRing R] (C : Circ R) : R :=
  circMat R C.n C.gates (basisOf C.n C.y) (basisOf C.n C.x)

namespace Circ

variable {α : Type} (C : Circ α)

/-- The number `m` of gates. -/
def m : ℕ := C.gates.length

/-- `x` and `y` have `n` bits; every gate acts on distinct qubits `< n` and has `4^{k_j}`
entries. -/
def Shape : Prop :=
  C.x.length = C.n ∧ C.y.length = C.n ∧
    ∀ g ∈ C.gates, g.qubits.Nodup ∧ (∀ q ∈ g.qubits, q < C.n) ∧ g.mat.length = 4 ^ g.arity

/-- Every gate acts on at most `k` qubits. -/
def ArityLE (k : ℕ) : Prop := ∀ g ∈ C.gates, g.arity ≤ k

/-- The circuit with its entries mapped by `f`. -/
def map {β : Type} (f : α → β) : Circ β := ⟨C.n, C.x, C.y, C.gates.map fun g => g.map f⟩

/-- The description as a list of numbers, every entry written by `f`: `n`, `m`, the bits of `x`
and `y`, then per gate its arity, its qubits and its entries. -/
def nats (f : α → List ℕ) : List ℕ :=
  [C.n, C.gates.length] ++ C.x.map (fun b => if b then 1 else 0) ++
    C.y.map (fun b => if b then 1 else 0) ++
    (C.gates.map fun g => g.qubits.length :: g.qubits ++ (g.mat.map f).flatten).flatten

end Circ

/-- The running-time exponent `k m/√log₂(2 + m)`. -/
noncomputable def circExp (k m : ℕ) : ℝ := k * m / Real.sqrt (Real.logb 2 (2 + m))

/-- A rational as two numbers: `zcode` of the numerator, then the denominator. -/
def ratNats (q : ℚ) : List ℕ := [zcode q.num, q.den]

/-! ## Part (a): exact amplitudes over `ℚ[t]/(φ)` -/

/-- The ring `ℚ[t]/(φ)`. -/
abbrev Kφ (φ : ℤ[X]) : Type := AdjoinRoot (φ.map (Int.castRingHom ℚ))

/-- The element `Σ_i l_i t^i` of `ℚ[t]/(φ)` with coordinates `l`. -/
noncomputable def ofCoords (φ : ℤ[X]) (l : List ℚ) : Kφ φ :=
  (l.mapIdx fun i a => algebraMap ℚ (Kφ φ) a * AdjoinRoot.root _ ^ i).sum

/-- The height of a rational: the larger bit length of its numerator and denominator. -/
def heightQ (q : ℚ) : ℕ := max (Nat.size q.num.natAbs) (Nat.size q.den)

/-- Every entry has `d` coordinates. -/
def CoordsLen (d : ℕ) (C : Circ (List ℚ)) : Prop := ∀ g ∈ C.gates, ∀ l ∈ g.mat, l.length = d

/-- Every coordinate of every entry has height at most `b`. -/
def HeightLE (b : ℕ) (C : Circ (List ℚ)) : Prop :=
  ∀ g ∈ C.gates, ∀ l ∈ g.mat, ∀ q ∈ l, heightQ q ≤ b

/-- The input word of part (a). -/
def exactInput (C : Circ (List ℚ)) : List Bool := encNats (C.nats fun l => l.flatMap ratNats)

/-- The output word of part (a): the common denominator `D`, then the numerators `N_0, …,
`N_{d−1}` (as `zcode`). The `i`-th coordinate is `N_i/D`; the fractions need not be reduced. -/
def exactOutput (N : List ℤ) (D : ℕ) : List Bool := encNats (D :: N.map zcode)

/-- The element of `ℚ[t]/(φ)` with coordinates `N_i/D`. -/
noncomputable def ofFrac (φ : ℤ[X]) (N : List ℤ) (D : ℕ) : Kφ φ :=
  ofCoords φ (N.map fun a => (a : ℚ) / (D : ℚ))

/-- The time bound `c · ⌈2^{c₀ k m/√log₂(2+m)}⌉ · (n + b + 1)^e`. -/
noncomputable def exactBound (c₀ : ℝ) (c e k b : ℕ) (C : Circ (List ℚ)) : ℕ :=
  c * ⌈(2 : ℝ) ^ (c₀ * circExp k C.m)⌉₊ * (C.n + b + 1) ^ e

/-- Paper `thm:circuits`, part `it:circ-exact`: for every monic `φ ∈ ℤ[t]` of degree `d ≥ 1`
(deviation 1), one machine computes the `d` coordinates of `⟨y|U|x⟩ ∈ ℚ[t]/(φ)` as `d` numerators
over one common denominator `D ≥ 1`, not necessarily reduced (deviation 6), for every circuit
with `m ≥ 1` gates on at most `k ≥ 1` qubits each and entries of height at most `b ≥ 1`, within
`c · ⌈2^{c₀ k m/√log₂(2+m)}⌉ · (n + b + 1)^e` steps; `c₀, c, e` depend on `φ` only. -/
def CircExact : Prop :=
  ∀ φ : ℤ[X], φ.Monic → 1 ≤ φ.natDegree →
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
        (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
        Function.Injective enc ∧
        ∀ (C : Circ (List ℚ)) (k b : ℕ), C.Shape → CoordsLen φ.natDegree C →
          1 ≤ k → C.ArityLE k → 1 ≤ C.m → 1 ≤ b → HeightLE b C →
          ∃ (N : List ℤ) (D : ℕ), 1 ≤ D ∧ N.length = φ.natDegree ∧
            ofFrac φ N D = amp (C.map (ofCoords φ)) ∧
            M.OutputsWithinTime ((exactInput C).map enc) ((exactOutput N D).map enc)
              (exactBound c₀ c e k b C)

/-! ## Part (b): approximate amplitudes -/

/-- The gate has operator norm at most `1`: `‖G v‖₂² ≤ ‖v‖₂²` for every `v ∈ ℂ^{2^{k_j}}`. -/
def IsContraction (g : Gate ℂ) : Prop :=
  ∀ v : Fin g.dim → ℂ, ∑ r, ‖Matrix.mulVec g.smallMat v r‖ ^ 2 ≤ ∑ r, ‖v r‖ ^ 2

/-- The dyadic Gaussian rational `(a + i a')/2^p` is within `2^{-p}` of `z` in the real and in
the imaginary part. -/
def Close (p : ℕ) (z : ℂ) (a : ℤ × ℤ) : Prop :=
  |z.re - (a.1 : ℝ) / 2 ^ p| ≤ ((2 : ℝ) ^ p)⁻¹ ∧ |z.im - (a.2 : ℝ) / 2 ^ p| ≤ ((2 : ℝ) ^ p)⁻¹

/-- `A` is `T` with every entry replaced by a dyadic Gaussian rational within `2^{-p}`: same `n`,
`x`, `y`, the same qubits for every gate, entries `Close`. -/
def Approximates (p : ℕ) (T : Circ ℂ) (A : Circ (ℤ × ℤ)) : Prop :=
  T.n = A.n ∧ T.x = A.x ∧ T.y = A.y ∧
    List.Forall₂ (fun g a => g.qubits = a.qubits ∧ List.Forall₂ (Close p) g.mat a.mat)
      T.gates A.gates

/-- The input word of part (b): `s`, `p`, then the rounded circuit, every entry as
`zcode a, zcode a'`. -/
def approxInput (s p : ℕ) (A : Circ (ℤ × ℤ)) : List Bool :=
  encNats (s :: p :: A.nats fun a => [zcode a.1, zcode a.2])

/-- The output word of part (b): the common denominator `D`, then the numerators `N₁, N₂` (as
`zcode`). The value is `(N₁ + i N₂)/D`; the fractions need not be reduced. -/
def gaussOutput (N₁ N₂ : ℤ) (D : ℕ) : List Bool := encNats [D, zcode N₁, zcode N₂]

/-- The complex number `(N₁ + i N₂)/D`. -/
noncomputable def gaussVal (N₁ N₂ : ℤ) (D : ℕ) : ℂ :=
  ((N₁ : ℂ) + (N₂ : ℂ) * Complex.I) / (D : ℂ)

/-- The time bound `c · ⌈2^{c₀ k m/√log₂(2+m)}⌉ · (n + p + 1)^e`. -/
noncomputable def approxBound (c₀ : ℝ) (c e k p : ℕ) (A : Circ (ℤ × ℤ)) : ℕ :=
  c * ⌈(2 : ℝ) ^ (c₀ * circExp k A.m)⌉₊ * (A.n + p + 1) ^ e

/-- Paper `thm:circuits`, part `it:circ-approx` (with the input model of deviation 3): one machine,
given `s`, a precision `p ≥ s + ⌈log₂ m⌉ + k + 3` and the circuit with entries rounded within
`2^{-p}`, outputs a Gaussian rational `(N₁ + i N₂)/D` (`D ≥ 1`, not necessarily reduced,
deviation 6) within `2^{-s}` of the amplitude `⟨y|U|x⟩` of the TRUE
circuit `T` (gates of operator norm at most `1`, `m ≥ 1` gates on at most `k ≥ 1` qubits each),
within `c · ⌈2^{c₀ k m/√log₂(2+m)}⌉ · (n + p + 1)^e` steps; the constants are absolute. -/
def CircApprox : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ (T : Circ ℂ) (A : Circ (ℤ × ℤ)) (k s p : ℕ), T.Shape → 1 ≤ k → T.ArityLE k →
        1 ≤ T.m → (∀ g ∈ T.gates, IsContraction g) → s + Nat.clog 2 T.m + k + 3 ≤ p →
        Approximates p T A →
        ∃ (N₁ N₂ : ℤ) (D : ℕ), 1 ≤ D ∧ ‖gaussVal N₁ N₂ D - amp T‖ ≤ ((2 : ℝ) ^ s)⁻¹ ∧
          M.OutputsWithinTime ((approxInput s p A).map enc) ((gaussOutput N₁ N₂ D).map enc)
            (approxBound c₀ c e k p A)

/-- Paper `thm:circuits`: both parts. -/
def ThmCircuits : Prop := CircExact ∧ CircApprox

/-! ## Auxiliary statements for the proof layer (not part of `ThmCircuits`) -/

/-- Coordinates of length `deg φ` determine the element of `ℚ[t]/(φ)`: the powers
`1, t, …, t^{d−1}` form a basis (`AdjoinRoot.powerBasis'`). With this, the VALUE of the output of
part (a) is determined by the input, although the output word is not (deviation 6). -/
def OfCoordsInj : Prop :=
  ∀ φ : ℤ[X], φ.Monic → ∀ l l' : List ℚ, l.length = φ.natDegree → l'.length = φ.natDegree →
    ofCoords φ l = ofCoords φ l' → l = l'

/-- Amplitudes commute with ring homomorphisms, entrywise. Used in deviation 1 (to transport the
coordinates to `K = ℚ(ϑ) ⊆ ℂ` through `AdjoinRoot.lift`) and in part (b) (to pass between the
rounded circuit over `ℚ(i)` and its image in `ℂ`). -/
def AmpMap : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (C : Circ R),
    f (amp C) = amp (C.map ⇑f)

/-! ## Sanity checks -/

/-- The one-qubit identity gate. -/
def idGate {R : Type} [One R] [Zero R] : Gate R := ⟨[0], [1, 0, 0, 1]⟩

/-- The one-qubit `X` gate. -/
def xGate {R : Type} [One R] [Zero R] : Gate R := ⟨[0], [0, 1, 1, 0]⟩

example : amp (R := ℤ) ⟨1, [false], [false], [idGate]⟩ = 1 := by decide
example : amp (R := ℤ) ⟨1, [false], [true], [idGate]⟩ = 0 := by decide
example : amp (R := ℤ) ⟨1, [false], [true], [xGate]⟩ = 1 := by decide
example : amp (R := ℤ) ⟨1, [false], [false], [xGate, xGate]⟩ = 1 := by decide

/-- `CNOT` with control the first listed qubit (least significant local bit) and target the
second. -/
def cnotGate {R : Type} [One R] [Zero R] (ctl tgt : ℕ) : Gate R :=
  ⟨[ctl, tgt], [1, 0, 0, 0,  0, 0, 0, 1,  0, 0, 1, 0,  0, 1, 0, 0]⟩

/-- `X` on qubit `q`. -/
def xOn {R : Type} [One R] [Zero R] (q : ℕ) : Gate R := ⟨[q], [0, 1, 1, 0]⟩

-- extension by the identity: `X` on qubit 1 leaves qubit 0 alone
example : amp (R := ℤ) ⟨2, [true, false], [true, true], [xOn 1]⟩ = 1 := by decide
example : amp (R := ℤ) ⟨2, [true, false], [false, true], [xOn 1]⟩ = 0 := by decide
-- the first gate of the list acts first: `X` on qubit 0, then `CNOT` from 0 to 1
example : amp (R := ℤ) ⟨2, [false, false], [true, true], [xOn 0, cnotGate 0 1]⟩ = 1 := by decide
example : amp (R := ℤ) ⟨2, [false, false], [true, false], [xOn 0, cnotGate 0 1]⟩ = 0 := by decide
-- the order of the listed qubits fixes the local index
example : amp (R := ℤ) ⟨2, [false, true], [true, true], [cnotGate 1 0]⟩ = 1 := by decide

-- a non-symmetric one-qubit gate pins the row/column convention: `E = |0⟩⟨1|` has the single
-- nonzero entry in row `0`, column `1`, so the amplitude is `1` exactly for `x = 1`, `y = 0`
def eGate {R : Type} [One R] [Zero R] : Gate R := ⟨[0], [0, 1, 0, 0]⟩

example : amp (R := ℤ) ⟨1, [true], [false], [eGate]⟩ = 1 := by decide
example : amp (R := ℤ) ⟨1, [false], [true], [eGate]⟩ = 0 := by decide
example : amp (R := ℤ) ⟨1, [false], [false], [eGate]⟩ = 0 := by decide
example : amp (R := ℤ) ⟨1, [true], [true], [eGate]⟩ = 0 := by decide

-- the order of the product: gates `[A, B]` give `B · A`, with
-- `A = [[1, 2], [3, 4]]`, `B = [[5, 6], [7, 8]]`, `B · A = [[23, 34], [31, 46]]`
def aGate : Gate ℤ := ⟨[0], [1, 2, 3, 4]⟩
def bGate : Gate ℤ := ⟨[0], [5, 6, 7, 8]⟩

example : amp ⟨1, [false], [false], [aGate, bGate]⟩ = 23 := by decide
example : amp ⟨1, [true], [false], [aGate, bGate]⟩ = 34 := by decide
example : amp ⟨1, [false], [true], [aGate, bGate]⟩ = 31 := by decide
example : amp ⟨1, [true], [true], [aGate, bGate]⟩ = 46 := by decide
-- the other order gives `A · B = [[19, 22], [43, 50]]`
example : amp ⟨1, [false], [false], [bGate, aGate]⟩ = 19 := by decide
example : amp ⟨1, [true], [true], [bGate, aGate]⟩ = 50 := by decide

-- arity-0 gates are scalars and multiply into the amplitude: `7 · 3 = 21` on `n = 0` qubits
example : amp (R := ℤ) ⟨0, [], [], [⟨[], [7]⟩, ⟨[], [3]⟩]⟩ = 21 := by decide
example : amp (R := ℤ) ⟨1, [true], [true], [⟨[], [7]⟩, xGate, xGate]⟩ = 7 := by decide

example : (⟨1, [false], [true], [⟨[0], [[1], [0], [0], [1]]⟩]⟩ : Circ (List ℚ)).nats
    (fun l => l.flatMap ratNats) = [1, 1, 0, 1, 1, 0, 2, 1, 0, 1, 0, 1, 2, 1] := by decide

-- the output words of the two parts (unreduced fractions are allowed)
example : exactOutput [3, -4] 2 = encNats [2, 6, 7] := by decide
example : gaussOutput 3 (-4) 2 = encNats [2, 6, 7] := by decide

end RingCSPSpecCircuits
