/-
Paper II (`../paper/main.tex`, statements unchanged since): the named
proposition for `lem:vertex-encoding` (iii) that batch 3 uses as a hypothesis.

Status: **draft, written with batch 3**. `lem:vertex-encoding` (iii) rests on
`cor:components-width`, hence on `thm:tandon-width` (batch 5). Several bounds of section 4
(`cor:connected-sets` (ii), first bound; `cor:sigma-rho`, both bounds;
`cor:connected-partitions`, second number, first bound) are proved through (iii). Batch 3 needs a
name for it now: the T statements that use it take `LemVertexEncodingIIIT M` as an explicit
hypothesis, exactly like `TandonHyp M` and `ThmTandonWidthT M`. Batch 5 states and reviews
`cor:components-width` and `lem:vertex-encoding` (iii); if its statement differs from
`LemVertexEncodingIIIT`, it must prove that its statement implies `LemVertexEncodingIIIT M`, so that
the batch-3 statements stay meaningful.

Modelling.
* `WVEData t` holds the data of (iii): Boolean variables `Fin nX`, which are *exactly* the variables
  of `X_∨` (vertex variables and clause variables: `XVeeExact`); auxiliary variables `Fin na` with
  domains `Fin (adom y)` (a Boolean variable outside `X_∨` is an auxiliary variable with domain
  size `2`); wide constraints (`WCons`, every constraint outside `𝒞_∨`); clauses; `t` graphs with
  vertex variables in `X_∨`; and the vertex-encoding data `V, x_v, θ, 𝓕, κ` of the lemma.
* Finite inputs (DESIGN.md §2.3, form (a)): wide constraints are given by their *tables* (functions
  on finite types); the family requires the table encoding `encLen` to be at most `(S+L+1)^c`. This
  is the special case of the paper's "given as in thm:tandon-width" in which the description is the
  list of tables (from a table, `q_c` (a common denominator) and the values are computed in
  polynomial time). It suffices for every use in batch 3, whose wide constraints have width
  `O(log n)` (`cor:sigma-rho`) or bounded width. So `LemVertexEncodingIIIT` is *weaker* than (iii)
  (it claims (iii) on fewer inputs); the full statement of batch 5 implies it.
* `L` and `B_w` are real (`log₂ |Dom_y|`); exponents `EWr`, `EW'r` of `TandonWidth.lean`.
* Space (`(S+L)^{O(1)}`) is out of scope (DESIGN.md §2.6).
-/
import PaperII.Spec.Batch2

namespace PaperII.VEWide

open PaperII.Batch2

/-- A wide constraint on Boolean variables `Fin nX` and auxiliary variables `Fin na`
(auxiliary variable `y` with domain `Fin (adom y)`). -/
structure WCons (nX na : ℕ) (adom : Fin na → ℕ) where
  /-- Boolean variables of the scope (variables of `X_∨`). -/
  bscope : Finset (Fin nX)
  /-- Auxiliary variables of the scope. -/
  ascope : Finset (Fin na)
  /-- The constraint function. -/
  f : (bscope → Bool) → ((y : ascope) → Fin (adom y)) → ℚ

/-- The data of `lem:vertex-encoding` (iii): an instance as in `cor:components-width` (Boolean
variables `X_∨ = Fin nX`, auxiliary variables, wide constraints, clauses, `t` graphs with vertex
variables), and `V = Fin nV`, `x_v`, `θ`, `𝓕`, `κ` as in the lemma. -/
structure WVEData (t : ℕ) where
  /-- Number of variables of `X_∨` (Boolean). -/
  nX : ℕ
  /-- Number of auxiliary variables. -/
  na : ℕ
  /-- Domain sizes of the auxiliary variables. -/
  adom : Fin na → ℕ
  /-- The constraints outside `𝒞_∨` (wide constraints). -/
  wide : List (WCons nX na adom)
  /-- The clauses `𝒞_∨`. -/
  clauses : List (Clause nX)
  /-- Numbers of vertices of the graphs. -/
  nv : Fin t → ℕ
  /-- The graphs. -/
  G : (i : Fin t) → SimpleGraph (Fin (nv i))
  /-- Decidable adjacency. -/
  dec : ∀ i, DecidableRel (G i).Adj
  /-- The variable of each vertex. -/
  var : (i : Fin t) → Fin (nv i) → Fin nX
  /-- Number of vertices of `V`. -/
  nV : ℕ
  /-- The variables `x_v`. -/
  xV : Fin nV → Fin nX
  /-- The value `θ`. -/
  θ : Bool
  /-- The family `𝓕`. -/
  F : List (Finset (Fin nV))
  /-- The costs. -/
  κ : Fin nV → ℕ

namespace WVEData

variable {t : ℕ} (A : WVEData t)

/-- `n = n_1 + ⋯ + n_t`. -/
def n : ℕ := ∑ i, A.nv i

/-- `m = m_1 + ⋯ + m_t`. -/
noncomputable def m : ℕ := ∑ i, (A.G i).edgeSet.ncard

/-- `S = n + |X_∨| + |𝓕|` (part (iii)). -/
def S : ℕ := A.n + A.nX + A.F.length

/-- `S' = S + |𝒞_∨| + Σ_{F ∈ 𝓕} |F| + m`. -/
noncomputable def S' : ℕ := A.S + A.clauses.length + (A.F.map Finset.card).sum + A.m

/-- The Boolean variables are exactly `X_∨`: every one is a vertex variable or lies in a clause. -/
def XVeeExact : Prop :=
  ∀ x : Fin A.nX, (∃ i v, A.var i v = x) ∨ ∃ c ∈ A.clauses, c.x = x ∨ c.x' = x

/-- Every auxiliary variable lies in some wide constraint (the paper's convention for bounds in total
width, as in `WideDescs.Valid`). -/
def AuxUsed : Prop := ∀ y : Fin A.na, ∃ c ∈ A.wide, y ∈ c.ascope

/-- Width `|bscope| + Σ_{y ∈ ascope} log₂ |Dom_y|` of a wide constraint. -/
noncomputable def cwidth (c : WCons A.nX A.na A.adom) : ℝ :=
  c.bscope.card + ∑ y ∈ c.ascope, Real.logb 2 (A.adom y)

/-- Total width `L`. -/
noncomputable def L : ℝ := (A.wide.map A.cwidth).sum

/-- Largest width `B_w` (`0` if there is no wide constraint). -/
noncomputable def Bw : ℝ := (A.wide.map A.cwidth).foldr max 0

/-- The value of a wide constraint at a full assignment. -/
def cval (c : WCons A.nX A.na A.adom) (φ : Fin A.nX → Bool) (b : (y : Fin A.na) → Fin (A.adom y)) :
    ℚ :=
  c.f (fun x => φ x) (fun y => b y)

/-- The weight: clauses (as `0/1`) times the wide constraint values. -/
def weight (φ : Fin A.nX → Bool) (b : (y : Fin A.na) → Fin (A.adom y)) : ℚ :=
  (if ∀ c ∈ A.clauses, c.holds φ then 1 else 0) * (A.wide.map fun c => A.cval c φ b).prod

/-- Determined auxiliary variables (`def:wide`, with the variables of `X_∨` as integer variables and
the constraints outside `𝒞_∨` as wide constraints): for every assignment of `X_∨`, all extensions at
which every wide constraint is nonzero agree on every auxiliary variable in at least two wide
constraints. -/
def Determined : Prop :=
  ∀ (φ : Fin A.nX → Bool) (b b' : (y : Fin A.na) → Fin (A.adom y)),
    (∀ c ∈ A.wide, A.cval c φ b ≠ 0) → (∀ c ∈ A.wide, A.cval c φ b' ≠ 0) →
    ∀ y, 2 ≤ (A.wide.filter fun c => decide (y ∈ c.ascope)).length → b y = b' y

/-- `k_i(φ)`. -/
noncomputable def kSel (φ : Fin A.nX → Bool) (i : Fin t) : ℕ :=
  kInd (A.G i) {v | φ (A.var i v) = true}

/-- `U_φ = {v : φ(x_v) = θ}`. -/
def U (φ : Fin A.nX → Bool) : Finset (Fin A.nV) := Finset.univ.filter fun v => φ (A.xV v) = A.θ

open Classical in
/-- `Φ_𝓘(s, h, a)` for the data of (iii): the sum of the weights of the full assignments `(φ, b)`
with `|U_φ| = s`, `κ(U_φ) = h`, `k_i(φ) = a_i` and `U_φ ∩ F ≠ ∅` for `F ∈ 𝓕`. -/
noncomputable def Phi (s h : ℤ) (a : Fin t → ℤ) : ℚ :=
  ∑ φ ∈ Finset.univ.filter (fun φ : Fin A.nX → Bool =>
      ((A.U φ).card : ℤ) = s ∧ (costOf A.κ (A.U φ) : ℤ) = h ∧ (∀ i, (A.kSel φ i : ℤ) = a i) ∧
      ∀ F ∈ A.F, (A.U φ ∩ F).Nonempty),
    ∑ b : (y : Fin A.na) → Fin (A.adom y), A.weight φ b

/-- Binary length of a wide constraint given by its table. -/
def wconsLen (c : WCons A.nX A.na A.adom) : ℕ :=
  c.bscope.card * (Nat.size A.nX + 1) + c.ascope.card * (Nat.size A.na + 1) +
    ∑ e : (c.bscope → Bool) × ((y : c.ascope) → Fin (A.adom y)), ratBits (c.f e.1 e.2)

/-- A binary encoding length (wide constraints as tables, DESIGN.md §2.5). -/
def encLen : ℕ :=
  t + A.nX + A.na + (∑ y, Nat.size (A.adom y)) + (A.wide.map A.wconsLen).sum +
    A.clauses.length * (2 * Nat.size A.nX + 4) +
    (∑ i, (A.nv i + A.nv i ^ 2 + A.nv i * (Nat.size A.nX + 1))) +
    A.nV * (Nat.size A.nX + 1) + 1 + (A.F.map fun F => F.card * (Nat.size A.nV + 1) + 1).sum +
    ∑ v, Nat.size (A.κ v)

/-- The hypotheses of (iii) on the data, for fixed `C` (costs `≤ S^C`) and encoding exponent `c`:
`t ≥ 1`, the Boolean variables are exactly `X_∨`, the `x_v` are pairwise distinct, the auxiliary
variables are determined and each lies in a wide constraint, and the table encoding has length at
most `(S+L+1)^c`. -/
def Ok (C c : ℕ) : Prop :=
  1 ≤ t ∧ A.XVeeExact ∧ Function.Injective A.xV ∧ A.Determined ∧ A.AuxUsed ∧
    (∀ v, A.κ v ≤ A.S ^ C) ∧ (A.encLen : ℝ) ≤ ((A.S : ℝ) + A.L + 1) ^ c

end WVEData

/-- **The data of a vertex encoding (i)/(ii) read as data of (iii)**: the variables of `𝓘` become
`X_∨`, there is no auxiliary variable, and every constraint outside the clauses (those of `cons`
and of `𝒞_k`) becomes a wide constraint. This is how the proofs of section 4 apply (iii) to the
instances they build for (i) when all variables are vertex or clause variables. -/
def ofVE {t : ℕ} (A : VEData t) : WVEData t where
  nX := A.Dk.D.I.nX
  na := 0
  adom := Fin.elim0
  wide := (A.Dk.D.I.cons ++ A.Dk.Ck).map fun c => ⟨c.scope, ∅, fun b _ => c.f b⟩
  clauses := A.Dk.D.clauses
  nv := A.Dk.D.nv
  G := A.Dk.D.G
  dec := A.Dk.D.dec
  var := A.Dk.D.var
  nV := A.nV
  xV := A.xV
  θ := A.θ
  F := A.F
  κ := A.κ

/-- The problem of (iii): given the data and `(s, h, a)` (in binary), output `Φ_𝓘(s, h, a)`. -/
noncomputable def wveProblem : Problem where
  Inp := Σ t : ℕ, WVEData t × ℤ × ℤ × (Fin t → ℤ)
  Out := ℚ
  spec x := x.2.1.Phi x.2.2.1 x.2.2.2.1 x.2.2.2.2
  size x := x.2.1.encLen + intBits x.2.2.1 + intBits x.2.2.2.1 + ∑ i, intBits (x.2.2.2.2 i)

/-- The inputs of (iii) for fixed `C, c`: the data satisfy `WVEData.Ok C c`, and the index lies in
the range where `Φ` can be nonzero (as in `Batch2.veFamily`). -/
def wveFamily (C c : ℕ) : Set wveProblem.Inp :=
  {x | x.2.1.Ok C c ∧ 0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.1.nV ∧ 0 ≤ x.2.2.2.1 ∧
    x.2.2.2.1 ≤ (x.2.1.nV : ℤ) * (x.2.1.S : ℤ) ^ C ∧
    ∀ i, 0 ≤ x.2.2.2.2 i ∧ x.2.2.2.2 i ≤ x.2.1.nv i}

/-- **lem:vertex-encoding (iii)** (table-given wide constraints), both time bounds, as the named
proposition used by batch 3. Tier **T**. Does not depend on `TandonHyp` (paper: its proof goes
through `cor:components-width` and `thm:tandon-width`, which use neither `thm:tandon` nor Tandon's
theorem). Draft; to be reviewed with batch 3 and confirmed by batch 5 (see the file header).

Paper: "(iii) Suppose instead that `𝓘`, `X_∨` and `L` are as in cor:components-width, with largest
width `B_w` of the constraints outside `𝒞_∨`, that `x_v ∈ X_∨` for every `v ∈ V`, and let
`S = n + |X_∨| + |𝓕|`. With the exponents `E_w` and `E'_w` of sec:wide for these `S`, `L` and `B_w`,
every `Φ_𝓘(s,h,a)` can be computed in space `(S+L)^{O(1)}`, in time `2^{O(E_w+tℓ(S))}` and in time
`2^{O(E'_w(S')+tℓ(S))}`" (with `κ_v ∈ {0, …, S^C}`, `C` fixed, and
`S' = S + |𝒞_∨| + Σ_{F∈𝓕} |F| + m`, from the lemma's preamble).

Formal: for fixed `C ≥ 1` and `c`, both bounds for `wveProblem` on `wveFamily C c`.

Deviations. (a) Space out of scope. (b) Wide constraints are given by tables of length
`≤ (S+L+1)^c` (a special case of "given as in thm:tandon-width", see the file header); so this is
implied by the paper's (iii). (c) The index is restricted to the range where `Φ` can be nonzero (as
in `Batch2.LemVertexEncodingI`). (d) Auxiliary variables in no wide constraint are excluded, as in
`ThmTandonWidthT`. -/
def LemVertexEncodingIIIT (M : TimeModel) : Prop :=
  ∀ C c : ℕ, 1 ≤ C →
    M.WithinExp wveProblem (wveFamily C c)
        (fun x => EWr x.2.1.S x.2.1.L x.2.1.Bw + x.1 * ell x.2.1.S) ∧
      M.WithinExp wveProblem (wveFamily C c)
        (fun x => EW'r x.2.1.S' x.2.1.S x.2.1.L x.2.1.Bw + x.1 * ell x.2.1.S)

/-- **Reading (i)/(ii) data as (iii) data**, identity. Tier **R** (a bookkeeping identity used by
the batch-3 reductions that go through (iii)). Does not depend on `TandonHyp`.

Formal: `Φ` of `ofVE A` is `Φ` of `A` (the constraints of `𝒞_k` are included in both weights);
`ofVE A` has no auxiliary variable (so its variables are determined and `AuxUsed` holds), its total
width is that of the constraints of `A` and of `𝒞_k`, and its largest width is at most the arity
bound `B`. -/
def OfVER : Prop :=
  ∀ (t B : ℕ) (A : VEData t), A.Dk.D.Arity B → (∀ c ∈ A.Dk.Ck, c.scope.card ≤ B) →
    (∀ s h a, (ofVE A).Phi s h a = A.Phi s h a) ∧ (ofVE A).Determined ∧ (ofVE A).AuxUsed ∧
    (ofVE A).L = A.Dk.D.I.totalWidth + (A.Dk.Ck.map fun c => c.scope.card).sum ∧
    (ofVE A).Bw ≤ B

end PaperII.VEWide
