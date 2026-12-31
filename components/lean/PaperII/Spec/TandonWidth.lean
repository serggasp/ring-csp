/-
Paper II (`../paper/main.tex`, statements as at): the named
proposition for `thm:tandon-width` that batch 2 uses as a hypothesis.

Status: **draft, written with batch 2**. `thm:tandon-width` belongs to batch 5, which will review
and freeze its statement. Batch 2 needs a name for it now, because the first bounds of
`thm:components-clauses` and `cor:directed-clauses` (and the bounds of `lem:vertex-encoding` (ii)
for `k ≥ 3`) go through `cor:components-width`/`cor:directed-width`, hence through
`thm:tandon-width` (paper, start of `sec:wide`). The batch-2 statements that depend on it take
`ThmTandonWidthT M` as an explicit hypothesis, exactly like `TandonHyp M`. Batch 5 may restate
`thm:tandon-width`; if its approved statement differs from `ThmTandonWidthT`, it must also prove
`its statement → ThmTandonWidthT M`, so that the batch-2 statements stay meaningful.

Modelling, as in `Batch1.LemNetworkTime` (DESIGN.md §2.3 finite inputs, §2.4 tier T):
* the input is a *description*, a binary word `x` (finite inputs, DESIGN.md §2.3), of length
  `(n0 + L)^{O(1)}`; the described instance (order part and wide constraints) and the integers
  `q_c ≥ 1` of the paper are functions of the word;
* what the paper's description lists, together with the order part in its binary encoding, is the
  *skeleton* `WideDescs.skel x` (the canonical order part, the domain sizes of the auxiliary
  variables, and for every wide constraint its scope and `q_c`); it must be computable from `x` in
  time `K' (n0 + L + 1)^c` (an algorithm for `skelProblem`);
* the values `q_c f_c(a)` come from an evaluator, also a hypothesis on the time model (an algorithm
  for `evalProblem` within `K' (n0 + L + 1)^c`);
* `L` and `B_w` are real numbers (widths `log₂ |Dom|` of auxiliary variables are real); the
  exponents `ℓ_w, E_w, E'_w` are therefore restated here with real `L, B_w` (`Defs.lean` §A has
  them for natural `L, B_w`; the two agree on natural arguments).
* Space (`(n0 + L)^{O(1)}`) is out of scope (DESIGN.md §2.6).
-/
import PaperII.Defs

namespace PaperII

/-- `ℓ_w(S, L, B_w)` with real `L, B_w` (`sec:wide`). -/
noncomputable def ellWr (S : ℕ) (L Bw : ℝ) : ℝ :=
  Real.logb 2 (2 + ((S : ℝ) + L) / max Bw (((S : ℝ) + L) ^ ((4 : ℝ) / 5)))

/-- `E_w(S, L, B_w)` with real `L, B_w`. -/
noncomputable def EWr (S : ℕ) (L Bw : ℝ) : ℝ :=
  ((S : ℝ) * (lam S : ℝ) ^ 2 + L) / Real.sqrt (ellWr S L Bw)

/-- `E'_w(S', S, L, B_w)` with real `L, B_w`. -/
noncomputable def EW'r (S' S : ℕ) (L Bw : ℝ) : ℝ :=
  ((S' : ℝ) * (lam S : ℝ) ^ 2 / Real.logb 2 (2 * (lam S : ℝ)) + L) / Real.sqrt (ellWr S L Bw)

/-- Descriptions of instances of `thm:tandon-width`: binary words `x ∈ dom`, the described
instance and the integers `q_c` (one per wide constraint, in the order of the list `wide`) as
functions of the word. The functions are arbitrary; `ThmTandonWidthT` requires the skeleton and the
values to be computable from the word. -/
structure WideDescs where
  /-- The descriptions in the family (a promise: algorithms need only be correct on `dom`). -/
  dom : Set Word
  /-- The described instance. -/
  inst : Word → WideInst
  /-- The integers `q_c`. -/
  q : (x : Word) → Fin (inst x).wide.length → ℕ

/-- The finitary data that a description lists (finite inputs, DESIGN.md §2.3): the order part
(canonical, so determined by its encoding: domains, comparisons, scopes and tables of the further
constraints), the domain sizes of the auxiliary variables, and for every wide constraint its integer
variables, its auxiliary variables (both as increasing lists of indices) and `q_c`. -/
structure WideSkel where
  /-- The order part, canonical. -/
  ord : OrderInst ℚ
  /-- Domain sizes of the auxiliary variables. -/
  adom : List ℕ
  /-- For every wide constraint: integer variables, auxiliary variables, `q_c`. -/
  wide : List (List ℕ × List ℕ × ℕ)

namespace WideDescs

variable (D : WideDescs)

/-- Total width `L` of the wide constraints. -/
noncomputable def L (x : Word) : ℝ := (D.inst x).totalWidth

/-- Largest width `B_w` of a wide constraint (`0` if there is none). -/
noncomputable def Bw (x : Word) : ℝ := ((D.inst x).wide.map (D.inst x).cwidth).foldr max 0

/-- The skeleton of the description `x`. -/
noncomputable def skel (x : Word) : WideSkel :=
  ⟨(D.inst x).ord.canon, List.ofFn (D.inst x).adom,
    List.ofFn fun i : Fin (D.inst x).wide.length =>
      ((((D.inst x).wide.get i).iscope.sort (· ≤ ·)).map Fin.val,
        (((D.inst x).wide.get i).ascope.sort (· ≤ ·)).map Fin.val, D.q x i)⟩

/-- Computing the skeleton from the description. -/
noncomputable def skelProblem : Problem := descProblem D.skel

/-- `n0 + L + 1`, the base of the polynomial bounds `(n0 + L)^{O(1)}`. -/
noncomputable def par (x : Word) : ℝ := (D.inst x).ord.n0 + D.L x + 1

/-- `S = n0 + r`. -/
def S (x : Word) : ℕ := (D.inst x).ord.n0 + (D.inst x).ord.r

/-- A `{0,1}` assignment of the integer variables of a wide scope, read as integers (the paper
evaluates wide constraints only there: these variables have domain `{0,1}`). -/
def bitsToInt {ι : Type} (a : ι → Fin 2) : ι → ℤ := fun z => ((a z : ℕ) : ℤ)

/-- The hypotheses of `thm:tandon-width` on every description, for fixed `B, C` and exponent `c`:
integer variables of wide scopes have domain `{0,1}` (`WellFormed`), auxiliary variables are
determined, the order part is in the class of `thm:tandon` with encoding length `≤ n0^c`, the
description (word) has length `≤ (n0+L+1)^c` and lists at most `(n0+L+1)^c` wide constraints (it lists
every wide constraint with its scope), every auxiliary variable lies in some wide constraint (the
paper's convention for bounds in total width, Preliminaries, "Model of computation"; the
description lists the auxiliary variables through the scopes), and every `q_c ≥ 1` has at most
`(n0+L+1)^c` bits and makes `q_c f_c` integer-valued on the assignments of the scope (integer
variables in `{0,1}`). -/
def Valid (B C c : ℕ) : Prop :=
  ∀ x ∈ D.dom, (D.inst x).WellFormed ∧ (D.inst x).Determined ∧ (D.inst x).ord.InClass B C ∧
    (D.inst x).ord.encLen ≤ (D.inst x).ord.n0 ^ c ∧ (x.length : ℝ) ≤ D.par x ^ c ∧
    ((D.inst x).wide.length : ℝ) ≤ D.par x ^ c ∧
    (∀ y : Fin (D.inst x).na, ∃ w ∈ (D.inst x).wide, y ∈ w.ascope) ∧
    ∀ i : Fin (D.inst x).wide.length, 1 ≤ D.q x i ∧ (Nat.size (D.q x i) : ℝ) ≤ D.par x ^ c ∧
      ∀ (a : ↥((D.inst x).wide.get i).iscope → Fin 2) b,
        ∃ z : ℤ, (D.q x i : ℚ) * ((D.inst x).wide.get i).f (bitsToInt a) b = z

/-- Evaluating `q_c f_c` at an assignment of the scope of `c` (integer variables in `{0,1}`), from
the description. -/
def evalProblem : Problem where
  Inp := Σ x : Word, Σ i : Fin (D.inst x).wide.length,
    (↥((D.inst x).wide.get i).iscope → Fin 2) ×
      ((y : ↥((D.inst x).wide.get i).ascope) → Fin ((D.inst x).adom y))
  Out := ℚ
  spec e := (D.q e.1 e.2.1 : ℚ) * ((D.inst e.1).wide.get e.2.1).f (bitsToInt e.2.2.1) e.2.2.2
  size e := e.1.length + Nat.size e.2.1

/-- Computing `Z(𝓘)` from the description. -/
noncomputable def zProblem : Problem := descProblem fun x => (D.inst x).Z

end WideDescs

/-- **thm:tandon-width** (order constraints and wide constraints), both time bounds, as the named
proposition used by batch 2. Tier **T**. Does not depend on `TandonHyp` (paper: its proof uses
neither `thm:tandon` nor Tandon's theorem). Draft; to be reviewed and frozen with batch 5 (see the
file header).

Paper: "Let `B ≥ 1` and `C ≥ 1` be fixed. Let `𝓘` be an instance as in def:wide with determined
auxiliary variables and `n0` integer variables, each with an interval of integers between `0` and
`n0^C` as its domain. Let its order constraints be `m0` comparisons and `r` further constraints on
at most `B` variables each, with a binary encoding of length `n0^{O(1)}`, and let `S = n0 + r`. Let
its wide constraints have total width `L` and largest width `B_w`, and let them be given by a
description of length `(n0+L)^{O(1)}` that lists, for every wide constraint `c`, its scope, the
domain size of each auxiliary variable in it, …, and an integer `q_c ≥ 1` of `(n0+L)^{O(1)}` bits
such that `q_c f_c` takes integer values, and from which every value `q_c f_c(a)` is computed in time
`(n0+L)^{O(1)}`. Then `Z(𝓘)` can be computed in space `(n0+L)^{O(1)}`, in time `2^{O(E_w)}` and in
time `2^{O(E'_w(S+m0))}`." (The last sentence of the theorem is `lem:wide-exponents`.)

Formal: for fixed `B, C ≥ 1`, exponent `c` (of all the polynomial bounds) and constant `K'`, a
constant `K`, chosen before the family of descriptions, such that every family of valid
descriptions (binary words) whose skeleton and values `q_c f_c(a)` are computable in time
`K' (n0+L+1)^c` has algorithms with time `2^{K (E_w + 1)}` and `2^{K (E'_w(S + m0) + 1)}`.

Deviations. (a) Space out of scope. (b) Descriptions are binary words (as in `LemNetworkTime`);
the instance is a function of the word, the evaluator is a hypothesis on the time model.
(c) Constants: `K` depends on `B, C, c, K'` only (the paper's convention: constants may depend on
fixed quantities and on the exponents of the hypotheses). (d) `L` and `B_w` are real; `EWr`, `EW'r` are `E_w`, `E'_w` for real arguments.
(e) "A description that lists every wide constraint" is modelled by the bound
`|wide| ≤ (n0+L+1)^c`, and auxiliary variables in no wide constraint are excluded (the paper's
standing convention for bounds in total width; such a variable only multiplies `Z` by its domain
size). (f) Integrality of `q_c f_c` and the evaluator are required only on assignments whose integer
variables take values in `{0,1}` (the domain of these variables), as in the paper.
(g) Finite inputs (DESIGN.md §2.3): "a description that lists, for every wide constraint, its
scope, the domain sizes … and `q_c`", and the order part "with a binary encoding", are modelled by
the skeleton `WideDescs.skel`, computable from the word in time `K' (n0+L+1)^c`. Without it the
structure could be an arbitrary (uncomputable) function of the description, and the statement would
fail in every honest model (counterexample of review B, excluded in `Batch2Sanity`).

Batch 5 must use these `skelProblem`/`evalProblem`/`zProblem` types, or prove that its statement
implies this one (through `TimeModel.mono`). -/
def ThmTandonWidthT (M : TimeModel) : Prop :=
  ∀ B C c : ℕ, 1 ≤ B → 1 ≤ C → ∀ K' : ℝ, ∃ K : ℝ, 0 < K ∧ ∀ D : WideDescs, D.Valid B C c →
    M.Within D.skelProblem D.dom (fun x => K' * D.par x ^ c) →
    M.Within D.evalProblem {e | e.1 ∈ D.dom} (fun e => K' * D.par e.1 ^ c) →
    M.Within D.zProblem D.dom
        (fun x => (2 : ℝ) ^ (K * (EWr (D.S x) (D.L x) (D.Bw x) + 1))) ∧
      M.Within D.zProblem D.dom
        (fun x => (2 : ℝ) ^ (K * (EW'r (D.S x + (D.inst x).ord.m0) (D.S x) (D.L x) (D.Bw x) + 1)))

end PaperII
