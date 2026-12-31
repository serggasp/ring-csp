/-
Paper II (`../paper/main.tex`): shared definitions.

Definitions only (no statements of the paper's results). The representation decisions are
explained in `../DESIGN.md`; the section numbers below refer to it. Statement files (one per batch)
import this file and add the definitions that only their own statements use.

Contents.
* §A Running-time exponents `ℓ, λ, τ̂, τ, ψ_k` and the exponents `ℓ_w, E_w, E'_w` of `sec:wide`.
* §B The cost interfaces: `RingProblem`/`RingCostModel` (operations over every commutative ring,
  instantiated by the straight-line programs of RingCSP Part A, `slp`) and `Problem`/`TimeModel`
  (running time on discrete inputs: an abstract interface, see DESIGN.md §2 on why the
  straight-line reading of it is vacuous), with the reading of `2^{O(E)}`.
* §C Ring CSPs: RingCSP's `Shape`/`Fns`/`partitionFn`, the Ring CSP problem, Boolean instances.
* §D Order-invariant constraints, comparisons, instances of `thm:tandon` and `TandonHyp`.
* §E Wide constraints (`def:wide`) and circuit constraints (`rem:comparison-circuits`).
* §F Graphs: simple graphs on `Fin n`, multigraphs and directed multigraphs as edge lists,
  Mathlib digraphs, component counts of induced and spanning subgraphs, reachability.
* §G Costs, component RCSP instances (`def:component-data`) and the component polynomial,
  the (multivariate) Tutte polynomial.
* §H Sanity examples.
-/
import Mathlib
import RingCSP.SpecGroup2

namespace PaperII

open RingCSPSpec RingCSPSpecGroup2

/-! ## §A Running-time exponents (paper, Preliminaries, "Running-time exponents") -/

/-- `ℓ(S) = ⌈log₂(S + 2)⌉`. -/
def ell (S : ℕ) : ℕ := Nat.clog 2 (S + 2)

/-- `λ(S) = ⌈log₂(2 ℓ(S))⌉`. -/
def lam (S : ℕ) : ℕ := Nat.clog 2 (2 * ell S)

/-- `τ̂(S) = S λ(S)² / √ℓ(S)`. -/
noncomputable def tauHat (S : ℕ) : ℝ := (S : ℝ) * (lam S : ℝ) ^ 2 / Real.sqrt (ell S)

/-- `τ(S) = τ̂(S) / log₂(2 λ(S))`. -/
noncomputable def tau (S : ℕ) : ℝ := tauHat S / Real.logb 2 (2 * (lam S : ℝ))

/-- `ψ_k(S) = S λ(S)^{1 - 1/k} / ℓ(S)^{1/(2k)}` (paper, start of `sec:clauses`). -/
noncomputable def psi (k S : ℕ) : ℝ :=
  (S : ℝ) * (lam S : ℝ) ^ (1 - 1 / (k : ℝ)) / (ell S : ℝ) ^ (1 / (2 * (k : ℝ)))

/-- `ℓ_w(S, L, B_w) = log₂(2 + (S + L) / max{B_w, (S + L)^{4/5}})` (`sec:wide`). For `S ≥ 1` the
maximum is positive. -/
noncomputable def ellW (S L Bw : ℕ) : ℝ :=
  Real.logb 2 (2 + ((S : ℝ) + L) / max (Bw : ℝ) (((S : ℝ) + L) ^ ((4 : ℝ) / 5)))

/-- `E_w(S, L, B_w) = (S λ(S)² + L) / √ℓ_w(S, L, B_w)`. -/
noncomputable def EW (S L Bw : ℕ) : ℝ :=
  ((S : ℝ) * (lam S : ℝ) ^ 2 + L) / Real.sqrt (ellW S L Bw)

/-- `E'_w(S', S, L, B_w) = (S' λ(S)² / log₂(2 λ(S)) + L) / √ℓ_w(S, L, B_w)`, for `S' ≥ S`. -/
noncomputable def EW' (S' S L Bw : ℕ) : ℝ :=
  ((S' : ℝ) * (lam S : ℝ) ^ 2 / Real.logb 2 (2 * (lam S : ℝ)) + L) / Real.sqrt (ellW S L Bw)

/-- The paper's operation bound `2^{O(L / √log₂(2 + L/B))}` of `thm:engine`, with constant `c`. -/
noncomputable def engineBound (c L B : ℝ) : ℝ := (2 : ℝ) ^ (c * L / Real.sqrt (Real.logb 2 (2 + L / B)))

/-! ## §B Cost interfaces (DESIGN.md §2)

### Operations over every commutative ring -/

/-- A problem whose input is split into a *structure* `σ` (anything the algorithm may inspect
freely: scopes, domain sizes, graphs) and *ring data*, given as an oracle `Q σ → R` with values in
an arbitrary commutative ring `R`. The required output is `spec σ R h`. -/
structure RingProblem where
  /-- The structural part of the input. -/
  Struct : Type
  /-- Oracle indices (for Ring CSPs: a constraint and an assignment of its scope). -/
  Q : Struct → Type
  /-- The output, for every commutative ring (universe 0, as in RingCSP Part A) and oracle. -/
  spec : (σ : Struct) → (R : Type) → [CommRing R] → (Q σ → R) → R

/-- A cost model for ring problems: `Within P F T` says that some algorithm of the model computes
`P.spec` on every structure `σ ∈ F` (for every ring and oracle) at cost at most `T σ`. -/
structure RingCostModel where
  /-- Computability within a cost bound on a family of structures. -/
  Within : (P : RingProblem) → Set P.Struct → (P.Struct → ℝ) → Prop

/-- RingCSP Part A's model (`RingCSPSpec.ComputesWithin`, with RingCSP's oracle instructions `OInstr`): for every
structure a straight-line program of `0`, `1`, negation, addition, multiplication and oracle
queries, of length at most `T σ`, whose last result is the output over every commutative ring and
every oracle. The program may depend on `σ` in any way (non-uniform, algebraic complexity). -/
def slp : RingCostModel where
  Within P F T := ∃ A : (σ : P.Struct) → List (OInstr (P.Q σ)), ∀ σ ∈ F,
    ((A σ).length : ℝ) ≤ T σ ∧
    ∀ (R : Type) [CommRing R] (h : P.Q σ → R), (runO R h (A σ)).getLast? = some (P.spec σ R h)

/-! ### Running time on discrete inputs -/

/-- A problem on discrete inputs: inputs, outputs, the required output and the binary input
length `size` (any length polynomially equivalent to a binary encoding, DESIGN.md §2.5). -/
structure Problem where
  /-- Inputs. -/
  Inp : Type
  /-- Outputs. -/
  Out : Type
  /-- The output that must be produced on each input. -/
  spec : Inp → Out
  /-- Binary input length, up to polynomial equivalence. -/
  size : Inp → ℕ

/-- Binary words. A *description* in the paper's sense ("given by a description of length `p`
from which …") is a binary word; its length is its size (DESIGN.md §2.3, finite inputs). -/
abbrev Word := List Bool

/-- The problem of computing `g w` from a binary word `w`, with `size w = |w|`. Used for the
data that a description must list (its *skeleton*) and for quantities computed from
descriptions. -/
def descProblem {α : Type} (g : Word → α) : Problem where
  Inp := Word
  Out := α
  spec := g
  size := List.length

/-- An abstract model of deterministic running time. `Within P F T`: one algorithm (fixed before
the input) outputs `P.spec x` within `T x` steps on every input `x ∈ F`. The only law required
here is monotonicity; a machine model (e.g. Cslib single-tape machines, as in RingCSP Part B) is meant
to instantiate this interface. No instance is provided in this development (DESIGN.md §2.3).

**Finite inputs** (DESIGN.md §2.3, convention of every T statement). A model reads an input only
through a standard binary encoding of length polynomially related to `size`. Every input that a T
statement quantifies over is therefore a finite object, in one of two forms:
(a) a value of a concrete finitary type (numbers, `Fin n`, lists, finsets, functions on finite
types, graphs with decidable adjacency, and structures of these), or an `OrderInst` restricted to
canonical instances (`OrderInst.Canonical`), which are determined by their tables on the boxes;
(b) a description `w : Word`, when the paper says that an object is "given by a description";
then the data that the description lists (the *skeleton*: structure, parameters) must be computed
from `w` by an algorithm of the model within the stated polynomial bound (`descProblem`), and the
constraint values by an evaluator within the stated bound. An input whose structure is an arbitrary
function of an abstract description is not allowed: it can encode an uncomputable quantity. -/
structure TimeModel where
  /-- Computability within a time bound on a family of inputs. -/
  Within : (P : Problem) → Set P.Inp → (P.Inp → ℝ) → Prop
  /-- Smaller families and larger bounds are allowed. -/
  mono : ∀ (P : Problem) (F F' : Set P.Inp) (T T' : P.Inp → ℝ), F' ⊆ F →
    (∀ x ∈ F', T x ≤ T' x) → Within P F T → Within P F' T'

/-- The paper's `time 2^{O(E)}` on the family `F`: a constant `K > 0` and an algorithm with time at
most `2^{K (E x + 1)}` on every `x ∈ F` (DESIGN.md §2.2: the `+ 1` makes the bound meaningful when
`E x` is `0` on finitely many small inputs and changes nothing when `E` is bounded below by a
positive constant on `F`). -/
def TimeModel.WithinExp (M : TimeModel) (P : Problem) (F : Set P.Inp) (E : P.Inp → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ M.Within P F (fun x => (2 : ℝ) ^ (K * (E x + 1)))

/-- The paper's `time O(T)` on `F`: a constant `K > 0` and an algorithm with time at most
`K (T x + 1)` on every `x ∈ F`. -/
def TimeModel.WithinO (M : TimeModel) (P : Problem) (F : Set P.Inp) (T : P.Inp → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ M.Within P F (fun x => K * (T x + 1))

/-- The same reading for ring problems: `2^{O(E)}` operations. -/
def RingCostModel.WithinExp (M : RingCostModel) (P : RingProblem) (F : Set P.Struct)
    (E : P.Struct → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ M.Within P F (fun σ => (2 : ℝ) ^ (K * (E σ + 1)))

/-- The straight-line reading of running time for integer outputs (DESIGN.md §2.3): for every
input, a program of ring operations without oracle whose last result over `ℤ` is `f x`. It is
recorded only to state, as a sanity obligation, that it is vacuous: every `f` with
`|f x| < 2^b(x)` is computed with `O(b(x) + 1)` operations by binary expansion. -/
def SlpIntWithin {α : Type} (f : α → ℤ) (F : Set α) (T : α → ℝ) : Prop :=
  ∃ A : α → List (OInstr Empty), ∀ x ∈ F, ((A x).length : ℝ) ≤ T x ∧
    (runO ℤ (fun e => e.elim) (A x)).getLast? = some (f x)

/-! ## §C Ring CSPs (reuse of RingCSPSpec)

`RingCSPSpec.Shape` (variables `Fin n` with domains `Fin (dom x)`, `dom x ≥ 1`, constraints `Fin m`
with scopes), `RingCSPSpec.Fns` and `RingCSPSpec.partitionFn` are the paper's Ring CSP instances and
partition function. -/

/-- A Ring CSP instance over `R`: a shape and its constraint functions. -/
structure Inst (R : Type) where
  /-- Everything except the constraint functions. -/
  S : Shape
  /-- The constraint functions. -/
  f : Fns S R

/-- The partition function `Z(I)`. -/
def Inst.Z {R : Type} [CommRing R] (I : Inst R) : R := partitionFn I.S R I.f

/-- The Ring CSP problem of `thm:engine` as a ring problem: structure = shape, oracle = constraint
values. -/
def rcspProblem : RingProblem where
  Struct := Shape
  Q := fun S => Σ c : Fin S.m, S.Assign (S.scope c)
  spec := fun S R _ h => partitionFn S R (fun c y => h ⟨c, y⟩)

/-- A constraint on Boolean variables `Fin nX`: a scope and a function of its Boolean values. -/
structure BoolConstraint (nX : ℕ) (R : Type) where
  /-- The scope. -/
  scope : Finset (Fin nX)
  /-- The constraint function. -/
  f : (scope → Bool) → R

/-- A Ring CSP instance all of whose variables are Boolean (domain `{0,1}`, read as `Bool`). -/
structure BoolInst (R : Type) where
  /-- Number of variables. -/
  nX : ℕ
  /-- The constraints. -/
  cons : List (BoolConstraint nX R)

/-- The product of the constraint values at a Boolean assignment. -/
def BoolInst.weight {R : Type} [CommRing R] (I : BoolInst R) (φ : Fin I.nX → Bool) : R :=
  (I.cons.map fun c => c.f fun x => φ x).prod

/-- The partition function of a Boolean instance. -/
def BoolInst.Z {R : Type} [CommRing R] (I : BoolInst R) : R :=
  ∑ φ : Fin I.nX → Bool, I.weight φ

/-- Total width of a Boolean instance: every variable has width `log₂ 2 = 1`. -/
def BoolInst.totalWidth {R : Type} (I : BoolInst R) : ℕ := (I.cons.map fun c => c.scope.card).sum

/-- A clause: the indicator of a disjunction of two literals `x = p ∨ x' = p'` (a literal may be
repeated; `x ∨ x` forces `x`). -/
structure Clause (nX : ℕ) where
  /-- First variable. -/
  x : Fin nX
  /-- Polarity of the first literal (`true`: the literal is `x`). -/
  p : Bool
  /-- Second variable. -/
  x' : Fin nX
  /-- Polarity of the second literal. -/
  p' : Bool

/-- A clause holds at `φ`. -/
def Clause.holds {nX : ℕ} (c : Clause nX) (φ : Fin nX → Bool) : Prop :=
  φ c.x = c.p ∨ φ c.x' = c.p'

instance {nX : ℕ} (c : Clause nX) (φ : Fin nX → Bool) : Decidable (c.holds φ) := by
  unfold Clause.holds; infer_instance

/-! ## §D Order-invariant constraints, comparisons and `thm:tandon` -/

/-- Two integer assignments of a scope have the same order type (`def:order-invariant`). -/
def SameOrderType {ι : Type} (a a' : ι → ℤ) : Prop := ∀ x x', a x < a x' ↔ a' x < a' x'

/-- A function of integer assignments is order-invariant (`def:order-invariant`). Constraint
functions are defined on all integer assignments of the scope (DESIGN.md §3.2: every
order-invariant function on a finite domain extends to one). -/
def OrderInvariant {ι R : Type} (f : (ι → ℤ) → R) : Prop :=
  ∀ a a', SameOrderType a a' → f a = f a'

/-- A comparison `1[a(x) ≤ a(x')]` (`strict = false`) or `1[a(x) < a(x')]` (`strict = true`). -/
structure Comparison (n : ℕ) where
  /-- Left variable. -/
  x : Fin n
  /-- Right variable. -/
  x' : Fin n
  /-- Strict or not. -/
  strict : Bool

/-- A comparison holds at an integer assignment. -/
def Comparison.holds {n : ℕ} (c : Comparison n) (a : Fin n → ℤ) : Prop :=
  if c.strict then a c.x < a c.x' else a c.x ≤ a c.x'

instance {n : ℕ} (c : Comparison n) (a : Fin n → ℤ) : Decidable (c.holds a) := by
  unfold Comparison.holds; split <;> infer_instance

/-- An order-invariant constraint on variables `Fin n` with values in `R`. -/
structure OrderConstraint (n : ℕ) (R : Type) where
  /-- The scope. -/
  scope : Finset (Fin n)
  /-- The constraint function, on all integer assignments of the scope. -/
  f : (scope → ℤ) → R
  /-- It depends only on the order type. -/
  inv : OrderInvariant f

/-- An instance with integer variables `Fin n0`, variable `x` with the interval
`{lo x, …, hi x}` as domain (empty if `hi x < lo x`), comparisons `cmp` (a list: `m0` is its length)
and further order-invariant constraints `further` (`r` of them). This is the instance class of
`thm:tandon` (over `R = ℚ`), of `lem:polynomial-values` and `thm:order-csp` (over `ℚ[z]`). -/
structure OrderInst (R : Type) where
  /-- Number of integer variables. -/
  n0 : ℕ
  /-- Lower ends of the domains. -/
  lo : Fin n0 → ℕ
  /-- Upper ends of the domains. -/
  hi : Fin n0 → ℕ
  /-- The comparisons. -/
  cmp : List (Comparison n0)
  /-- The further order-invariant constraints. -/
  further : List (OrderConstraint n0 R)

namespace OrderInst

variable {R : Type}

/-- Number of comparisons. -/
def m0 (I : OrderInst R) : ℕ := I.cmp.length

/-- Number of further constraints. -/
def r (I : OrderInst R) : ℕ := I.further.length

/-- The assignments: integer vectors in the box of domains. -/
def assignments (I : OrderInst R) : Finset (Fin I.n0 → ℤ) :=
  Fintype.piFinset fun x => Finset.Icc (I.lo x : ℤ) (I.hi x)

/-- The product of all constraint values at `a` (comparisons give `0` or `1`). -/
def weight [CommRing R] (I : OrderInst R) (a : Fin I.n0 → ℤ) : R :=
  (I.cmp.map fun c => if c.holds a then (1 : R) else 0).prod *
    (I.further.map fun c => c.f fun x => a x).prod

/-- The partition function. -/
def Z [CommRing R] (I : OrderInst R) : R := ∑ a ∈ I.assignments, I.weight a

/-- The class of `thm:tandon` for fixed `B, C`: domains inside `{0, …, n0^C}`, further constraints
on at most `B` variables. -/
def InClass (B C : ℕ) (I : OrderInst R) : Prop :=
  (∀ x, I.hi x ≤ I.n0 ^ C) ∧ ∀ c ∈ I.further, c.scope.card ≤ B

end OrderInst

/-- Binary length of an integer (at least 1). -/
def intBits (z : ℤ) : ℕ := Nat.size z.natAbs + 1

/-- Binary length of a rational: numerator and denominator. -/
def ratBits (q : ℚ) : ℕ := intBits q.num + Nat.size q.den

/-- A binary encoding length of an instance of `thm:tandon` (DESIGN.md §2.5): the domains, the
comparisons, and every further constraint as its scope and its table of values on the box of its
domains. Polynomially equivalent to any reasonable encoding for fixed `B` and `C`. -/
def OrderInst.encLen (I : OrderInst ℚ) : ℕ :=
  I.n0 + (∑ x, (Nat.size (I.lo x) + Nat.size (I.hi x))) + I.m0 * (Nat.size I.n0 + 2) +
    (I.further.map fun (c : OrderConstraint I.n0 ℚ) => c.scope.card * (Nat.size I.n0 + 1) +
      ∑ a ∈ Fintype.piFinset (fun x : ↥c.scope => Finset.Icc (I.lo x : ℤ) (I.hi x)),
        ratBits (c.f a)).sum

/-! ### Canonical instances (finite inputs, DESIGN.md §2.3)

Constraint functions are defined on all integer assignments (DESIGN.md §3.2). On an assignment
whose order type is realised by no point of the box of the scope, the value is irrelevant to `Z`
and not written by the encoding. A *canonical* instance has value `0` there, so that it is
determined by its encoding (domains, comparisons, scopes and tables on the boxes). Every instance
has a canonical version with the same encoding, partition function and class (`OrderInst.canon`
and the lemmas below), so restricting a statement to canonical instances loses nothing. -/

/-- The box `∏_{x ∈ s} {lo x, …, hi x}` of a scope. -/
def scopeBox {n : ℕ} (s : Finset (Fin n)) (lo hi : Fin n → ℕ) : Finset (s → ℤ) :=
  Fintype.piFinset fun x : s => Finset.Icc (lo x : ℤ) (hi x)

/-- The order type of `a` is realised by a point of the box of the scope. -/
def Realised {n : ℕ} (s : Finset (Fin n)) (lo hi : Fin n → ℕ) (a : s → ℤ) : Prop :=
  ∃ a' ∈ scopeBox s lo hi, SameOrderType a a'

lemma realised_of_same {n : ℕ} {s : Finset (Fin n)} {lo hi : Fin n → ℕ} {a b : s → ℤ}
    (h : SameOrderType a b) (ha : Realised s lo hi a) : Realised s lo hi b := by
  obtain ⟨a', ha', h'⟩ := ha
  exact ⟨a', ha', fun x x' => (h x x').symm.trans (h' x x')⟩

lemma realised_of_mem {n : ℕ} {s : Finset (Fin n)} {lo hi : Fin n → ℕ} {a : s → ℤ}
    (h : a ∈ scopeBox s lo hi) : Realised s lo hi a := ⟨a, h, fun _ _ => Iff.rfl⟩

open Classical in
/-- The canonical version of a constraint for the domains `lo, hi`: the same values where the order
type is realised in the box, `0` elsewhere. -/
noncomputable def OrderConstraint.canon {n : ℕ} {R : Type} [Zero R] (lo hi : Fin n → ℕ)
    (c : OrderConstraint n R) : OrderConstraint n R :=
  ⟨c.scope, fun a => if Realised c.scope lo hi a then c.f a else 0, fun a a' h => by
    by_cases ha : Realised c.scope lo hi a
    · have ha' := realised_of_same h ha
      simp only [ha, ha', ite_true, c.inv a a' h]
    · have ha' : ¬ Realised c.scope lo hi a' := fun h' =>
        ha (realised_of_same (fun x x' => (h x x').symm) h')
      simp only [ha, ha', ite_false]⟩

namespace OrderInst

variable {R : Type}

/-- Every further constraint vanishes at the assignments whose order type is not realised in the
box of its scope: the instance is determined by its encoding. -/
def Canonical [Zero R] (I : OrderInst R) : Prop :=
  ∀ c ∈ I.further, ∀ a, ¬ Realised c.scope I.lo I.hi a → c.f a = 0

/-- The canonical version of an instance. -/
noncomputable def canon [Zero R] (I : OrderInst R) : OrderInst R :=
  ⟨I.n0, I.lo, I.hi, I.cmp, I.further.map (OrderConstraint.canon I.lo I.hi)⟩

open Classical in
lemma canon_canonical [Zero R] (I : OrderInst R) : I.canon.Canonical := by
  intro c hc a ha
  obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc
  show (if Realised c'.scope I.lo I.hi a then c'.f a else 0) = 0
  exact if_neg ha

open Classical in
lemma canon_f_of_mem [Zero R] (I : OrderInst R) (c : OrderConstraint I.n0 R) {a : c.scope → ℤ}
    (ha : a ∈ scopeBox c.scope I.lo I.hi) : (c.canon I.lo I.hi).f a = c.f a := by
  show (if Realised c.scope I.lo I.hi a then c.f a else 0) = c.f a
  simp [realised_of_mem ha]

lemma Z_canon [CommRing R] (I : OrderInst R) : I.canon.Z = I.Z := by
  unfold Z
  refine Finset.sum_congr rfl fun (a : Fin I.n0 → ℤ) ha => ?_
  unfold weight
  congr 1
  show ((I.further.map (OrderConstraint.canon I.lo I.hi)).map
      fun c : OrderConstraint I.n0 R => c.f fun x => a x).prod = _
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => canon_f_of_mem I c ?_
  exact Fintype.mem_piFinset.mpr fun x => Fintype.mem_piFinset.mp ha x

lemma InClass_canon [Zero R] (I : OrderInst R) {B C : ℕ} (h : I.InClass B C) :
    I.canon.InClass B C := by
  refine ⟨h.1, fun c hc => ?_⟩
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  exact h.2 c' hc'

end OrderInst

lemma OrderInst.encLen_canon (I : OrderInst ℚ) : I.canon.encLen = I.encLen := by
  let g : OrderConstraint I.n0 ℚ → ℕ := fun c =>
    c.scope.card * (Nat.size I.n0 + 1) + ∑ a ∈ scopeBox c.scope I.lo I.hi, ratBits (c.f a)
  have h : ∀ c ∈ I.further, g (c.canon I.lo I.hi) = g c := fun c _ =>
    congrArg (c.scope.card * (Nat.size I.n0 + 1) + ·)
      (Finset.sum_congr rfl fun a ha => by rw [OrderInst.canon_f_of_mem I c ha])
  show I.n0 + (∑ x, (Nat.size (I.lo x) + Nat.size (I.hi x))) + I.cmp.length * (Nat.size I.n0 + 2) +
      ((I.further.map (OrderConstraint.canon I.lo I.hi)).map g).sum =
    I.n0 + (∑ x, (Nat.size (I.lo x) + Nat.size (I.hi x))) + I.cmp.length * (Nat.size I.n0 + 2) +
      (I.further.map g).sum
  rw [List.map_map]
  congr 2
  exact List.map_congr_left h

/-- The problem of `thm:tandon`: given the instance, output `Z(I) ∈ ℚ`. -/
def tandonProblem : Problem where
  Inp := OrderInst ℚ
  Out := ℚ
  spec := OrderInst.Z
  size := OrderInst.encLen

/-- **Tandon's theorem** (`thm:tandon`, both time bounds), as a hypothesis on a time model `M`:
for fixed `B, C ≥ 1` and every exponent `c` of the encoding length, a constant `K` and algorithms
with time `2^{K(τ̂(n0+r)+1)}` and `2^{K(τ(n0+m0+r)+1)}` on the canonical instances of the class
with encoding length at most `n0^c`. Instances are canonical (`OrderInst.Canonical`, finite inputs,
DESIGN.md §2.3): an instance is the finite object that its encoding describes; every instance has a
canonical version with the same encoding and the same `Z` (`OrderInst.canon`). The
polynomial-space clause is out of scope (DESIGN.md §2.6). Never an axiom: results that use it take
`TandonHyp M` as an argument and say so in their docstrings. -/
def TandonHyp (M : TimeModel) : Prop :=
  ∀ B C c : ℕ, 1 ≤ B → 1 ≤ C →
    let F : Set (OrderInst ℚ) := {I | I.Canonical ∧ I.InClass B C ∧ I.encLen ≤ I.n0 ^ c}
    M.WithinExp tandonProblem F (fun I => tauHat (I.n0 + I.r)) ∧
    M.WithinExp tandonProblem F (fun I => tau (I.n0 + I.m0 + I.r))

/-! ## §E Wide constraints and circuit constraints -/

/-- A wide constraint (`def:wide`) on integer variables `iscope` (which must have domain `{0,1}`)
and auxiliary variables `ascope`; auxiliary variable `y` has domain `Fin (adom y)`. -/
structure WideConstraint (n0 na : ℕ) (adom : Fin na → ℕ) where
  /-- Integer variables of the scope (each with domain `{0,1}`). -/
  iscope : Finset (Fin n0)
  /-- Auxiliary variables of the scope. -/
  ascope : Finset (Fin na)
  /-- The constraint function. -/
  f : (iscope → ℤ) → ((y : ascope) → Fin (adom y)) → ℚ

/-- An instance as in `def:wide`: integer variables with interval domains, order constraints
(comparisons and further order-invariant constraints) and wide constraints. -/
structure WideInst where
  /-- The order part: integer variables, comparisons, further constraints. -/
  ord : OrderInst ℚ
  /-- Number of auxiliary variables. -/
  na : ℕ
  /-- Domain sizes of the auxiliary variables. -/
  adom : Fin na → ℕ
  /-- The wide constraints. -/
  wide : List (WideConstraint ord.n0 na adom)

namespace WideInst

/-- Every integer variable of a wide constraint has domain `{0,1}`. -/
def WellFormed (I : WideInst) : Prop :=
  ∀ c ∈ I.wide, ∀ x ∈ c.iscope, I.ord.lo x = 0 ∧ I.ord.hi x = 1

/-- The product of the wide constraint values. -/
def wideWeight (I : WideInst) (a : Fin I.ord.n0 → ℤ) (b : (y : Fin I.na) → Fin (I.adom y)) : ℚ :=
  (I.wide.map fun c => c.f (fun x => a x) (fun y => b y)).prod

/-- The partition function. -/
def Z (I : WideInst) : ℚ :=
  ∑ a ∈ I.ord.assignments, ∑ b : (y : Fin I.na) → Fin (I.adom y), I.ord.weight a * I.wideWeight a b

/-- Width of a wide constraint: `|iscope| + Σ_{y ∈ ascope} log₂ |Dom_y|`. -/
noncomputable def cwidth (I : WideInst) (c : WideConstraint I.ord.n0 I.na I.adom) : ℝ :=
  c.iscope.card + ∑ y ∈ c.ascope, Real.logb 2 (I.adom y)

/-- Total width `L` of the wide constraints. -/
noncomputable def totalWidth (I : WideInst) : ℝ := (I.wide.map I.cwidth).sum

/-- Determined auxiliary variables (`def:wide`): for every integer assignment, all extensions at
which every wide constraint is nonzero agree on every auxiliary variable in at least two wide
constraints. -/
def Determined (I : WideInst) : Prop :=
  ∀ a ∈ I.ord.assignments, ∀ b b' : (y : Fin I.na) → Fin (I.adom y),
    (∀ c ∈ I.wide, c.f (fun x => a x) (fun y => b y) ≠ 0) →
    (∀ c ∈ I.wide, c.f (fun x => a x) (fun y => b' y) ≠ 0) →
    ∀ y, 2 ≤ (I.wide.filter fun c => decide (y ∈ c.ascope)).length → b y = b' y

end WideInst

/-- A gate of a comparison circuit (`rem:comparison-circuits`) on variables `Fin n`: an input
`1[a(x) < a(x')]`, or a function of at most two earlier gates (by index; a missing index reads
`false`). -/
inductive CGate (n : ℕ) where
  | input (x x' : Fin n)
  | gate (op : Bool → Bool → Bool) (i j : ℕ)

/-- The values of all gates of a circuit at an integer assignment, in order. -/
def evalCircuit {n : ℕ} (P : List (CGate n)) (a : Fin n → ℤ) : List Bool :=
  P.foldl (fun vals g => vals ++ [match g with
    | .input x x' => decide (a x < a x')
    | .gate op i j => op (vals.getD i false) (vals.getD j false)]) []

/-- A circuit constraint: value `q1` if the last gate outputs `true`, else `q0`. -/
structure CircuitConstraint (n : ℕ) where
  /-- The gates (inputs count as gates here; `g_c` of the paper counts the `.gate` entries). -/
  gates : List (CGate n)
  /-- Value at output `false`. -/
  q0 : ℚ
  /-- Value at output `true`. -/
  q1 : ℚ

/-- The value of a circuit constraint at an assignment. -/
def CircuitConstraint.value {n : ℕ} (c : CircuitConstraint n) (a : Fin n → ℤ) : ℚ :=
  if (evalCircuit c.gates a).getLast? = some true then c.q1 else c.q0

/-! ## §F Graphs -/

/-- The number of components `k(G[U])` of the subgraph of a simple graph induced by `U`
(`0` if `U = ∅`). -/
noncomputable def kInd {V : Type} (G : SimpleGraph V) (U : Set V) : ℕ :=
  Nat.card (G.induce U).ConnectedComponent

/-- The number of components of a simple graph. -/
noncomputable def kGraph {V : Type} (G : SimpleGraph V) : ℕ := Nat.card G.ConnectedComponent

/-- A finite multigraph on `Fin n`: a list of edges (loops and parallel edges allowed); edge `e`
is the `e`-th entry. -/
structure Multigraph (n : ℕ) where
  /-- The edges, each with its two ends. -/
  edges : List (Fin n × Fin n)

namespace Multigraph

variable {n : ℕ}

/-- Number of edges. -/
def m (G : Multigraph n) : ℕ := G.edges.length

/-- The simple graph on `Fin n` whose adjacency is "joined by an edge of `A`", loops dropped:
it has the components of the spanning subgraph `(V, A)`. -/
def spanning (G : Multigraph n) (A : Finset (Fin G.m)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => ∃ e ∈ A, G.edges.get e = (u, v)

/-- `k(A)`: number of components of the spanning subgraph `(V(G), A)`. -/
noncomputable def k (G : Multigraph n) (A : Finset (Fin G.m)) : ℕ := kGraph (G.spanning A)

/-- The underlying simple graph (loops dropped, parallel edges merged). -/
def toSimple (G : Multigraph n) : SimpleGraph (Fin n) := G.spanning Finset.univ

end Multigraph

/-- A directed multigraph on `Fin n`: a list of arcs `(tail, head)`; loops and parallel arcs
allowed (statements that forbid parallel arcs say `arcs.Nodup`). -/
structure DiMultigraph (n : ℕ) where
  /-- The arcs. -/
  arcs : List (Fin n × Fin n)

/-- The adjacency of a directed graph restricted to `U` (arcs of `H[U]`). -/
def adjIn {V : Type} (H : Digraph V) (U : Set V) (u v : V) : Prop := u ∈ U ∧ v ∈ U ∧ H.Adj u v

/-- `v` is reachable from `u` in `H[U]` (paths of length `0` included; then `u = v`, and `u ∈ U`
is required separately where needed). -/
def ReachIn {V : Type} (H : Digraph V) (U : Set V) (u v : V) : Prop :=
  Relation.ReflTransGen (adjIn H U) u v

/-- `H[U]` has no directed cycle (a loop is a cycle). -/
def AcyclicOn {V : Type} (H : Digraph V) (U : Set V) : Prop :=
  ∀ u, ¬ Relation.TransGen (adjIn H U) u u

/-- Every arc of `H[U]` lies on a directed cycle of `H[U]`. -/
def CyclicOn {V : Type} (H : Digraph V) (U : Set V) : Prop :=
  ∀ u v, adjIn H U u v → ReachIn H U v u

/-- `H[U]` is strongly connected and has a vertex. -/
def StrongOn {V : Type} (H : Digraph V) (U : Set V) : Prop :=
  U.Nonempty ∧ ∀ u ∈ U, ∀ v ∈ U, ReachIn H U u v

/-- `r ∈ U` and every vertex of `H[U]` is reachable from `r` in `H[U]`. -/
def RootedOn {V : Type} (H : Digraph V) (U : Set V) (r : V) : Prop :=
  r ∈ U ∧ ∀ v ∈ U, ReachIn H U r v

/-- No vertex of `T` is reachable from a vertex of `W` in `H[U]`. -/
def SeparatedOn {V : Type} (H : Digraph V) (U W T : Set V) : Prop :=
  ∀ w ∈ W ∩ U, ∀ t ∈ T ∩ U, ¬ ReachIn H U w t

/-! ## §G Costs, component RCSP instances, Tutte polynomial -/

/-- Costs `κ_v ∈ {0, …, n^C}` (paper, Preliminaries, "Costs"). -/
def CostsBounded {α : Type} (κ : α → ℕ) (n C : ℕ) : Prop := ∀ v, κ v ≤ n ^ C

/-- `κ(U) = Σ_{v ∈ U} κ_v`. -/
def costOf {α : Type} (κ : α → ℕ) (U : Finset α) : ℕ := ∑ v ∈ U, κ v

/-- A component RCSP instance (`def:component-data`): a Boolean instance (constraints of `cons` on at most
`B` variables, total width `L`), clauses `clauses` (the set `𝒞_∨`), and `t` simple graphs
`G i` on `Fin (nv i)` with a variable `var i v` for every vertex. -/
structure ComponentRCSPInstance (t : ℕ) where
  /-- The Boolean instance without its clauses. -/
  I : BoolInst ℚ
  /-- The clauses `𝒞_∨`. -/
  clauses : List (Clause I.nX)
  /-- Numbers of vertices. -/
  nv : Fin t → ℕ
  /-- The graphs. -/
  G : (i : Fin t) → SimpleGraph (Fin (nv i))
  /-- Decidable adjacency (graphs are given as input). -/
  dec : ∀ i, DecidableRel (G i).Adj
  /-- The variable of each vertex. -/
  var : (i : Fin t) → Fin (nv i) → Fin I.nX

namespace ComponentRCSPInstance

variable {t : ℕ} (D : ComponentRCSPInstance t)

/-- `n = n_1 + ⋯ + n_t`. -/
def n : ℕ := ∑ i, D.nv i

/-- `m = m_1 + ⋯ + m_t`. -/
noncomputable def m : ℕ := ∑ i, (D.G i).edgeSet.ncard

/-- `S = |X| + L + n`. -/
def S : ℕ := D.I.nX + D.I.totalWidth + D.n

/-- The data meet the arity bound `B`. -/
def Arity (B : ℕ) : Prop := ∀ c ∈ D.I.cons, c.scope.card ≤ B

/-- `k_i(φ)`: components of `G_i` induced by the vertices whose variable is `1`. -/
noncomputable def kSel (φ : Fin D.I.nX → Bool) (i : Fin t) : ℕ :=
  kInd (D.G i) {v | φ (D.var i v) = true}

/-- The weight of `φ`: clauses (as `0/1`) times the other constraint values. -/
def weight (φ : Fin D.I.nX → Bool) : ℚ :=
  (if ∀ c ∈ D.clauses, c.holds φ then 1 else 0) * D.I.weight φ

/-- The component polynomial `P_𝓘(y_1, …, y_t) ∈ ℚ[y_1, …, y_t]`. -/
noncomputable def P : MvPolynomial (Fin t) ℚ :=
  ∑ φ : Fin D.I.nX → Bool,
    MvPolynomial.C (D.weight φ) * ∏ i, MvPolynomial.X i ^ D.kSel φ i

end ComponentRCSPInstance

/-- The multivariate Tutte polynomial `Z_G(q, ω) = Σ_{A ⊆ E} q^{k(A)} Π_{e ∈ A} ω_e`. -/
noncomputable def multiTutte {R : Type} [CommRing R] {n : ℕ} (G : Multigraph n) (q : R)
    (ω : Fin G.m → R) : R :=
  ∑ A : Finset (Fin G.m), q ^ G.k A * ∏ e ∈ A, ω e

/-- The Tutte polynomial `T(G; x, y) = Σ_A (x-1)^{k(A)-k(E)} (y-1)^{|A|-n+k(A)}` in
`ℤ[x, y]` (`x = X 0`, `y = X 1`); both exponents are natural numbers. -/
noncomputable def tutte {n : ℕ} (G : Multigraph n) : MvPolynomial (Fin 2) ℤ :=
  ∑ A : Finset (Fin G.m),
    (MvPolynomial.X 0 - 1) ^ (G.k A - G.k Finset.univ) *
      (MvPolynomial.X 1 - 1) ^ (A.card + G.k A - n)

/-! ## §H Sanity examples -/

example : ell 0 = 1 := by decide
example : ell 1 = 2 := by decide
example : lam 1 = 2 := by decide

/-- The empty set induces no component. -/
example {V : Type} (G : SimpleGraph V) : kInd G ∅ = 0 := by
  unfold kInd
  have : IsEmpty (↥(∅ : Set V)) := Set.isEmpty_coe_sort.mpr rfl
  have : IsEmpty (G.induce (∅ : Set V)).ConnectedComponent := by
    refine ⟨fun c => ?_⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => exact (IsEmpty.false v).elim
  exact Nat.card_of_isEmpty

/-- A path `0 - 1 - 2` induced on all its vertices has one component. -/
example : kInd (SimpleGraph.pathGraph 3) Set.univ = 1 := by
  unfold kInd
  have hc : ((SimpleGraph.pathGraph 3).induce (Set.univ : Set (Fin 3))).Connected :=
    (SimpleGraph.induceUnivIso _).connected_iff.mpr (SimpleGraph.connected_pathGraph_add_one 2)
  have := hc.nonempty
  have : Subsingleton _ := hc.preconnected.subsingleton_connectedComponent
  exact Nat.card_unique

/-- The path `0 - 1 - 2` without its middle vertex has two components (`{0}` and `{2}`). -/
example : kInd (SimpleGraph.pathGraph 3) {0, 2} = 2 := by
  unfold kInd
  have h : (SimpleGraph.pathGraph 3).induce ({0, 2} : Set (Fin 3)) = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp [SimpleGraph.pathGraph_adj]
  rw [h]
  have e : (⊥ : SimpleGraph ↥({0, 2} : Set (Fin 3))).ConnectedComponent ≃
      ↥({0, 2} : Set (Fin 3)) :=
    (Equiv.ofBijective (⊥ : SimpleGraph ↥({0, 2} : Set (Fin 3))).connectedComponentMk
      ⟨fun u v huv => SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.eq.mp huv),
       fun c => c.exists_rep⟩).symm
  rw [Nat.card_congr e, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]

/-- A comparison `x₀ < x₁` holds at `(0, 1)`. -/
example : (Comparison.mk (0 : Fin 2) 1 true).holds ![0, 1] := by decide

/-- One Boolean variable with the unary constraint `z` at `1` and `1` at `0` (`ex:independent`
on one vertex, `z = 3`): `Z = 1 + 3`. -/
example : (BoolInst.mk 1 [⟨{0}, fun a => if a ⟨0, by simp⟩ then (3 : ℚ) else 1⟩]).Z = 4 := by
  simp only [BoolInst.Z, BoolInst.weight, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp
  norm_num

end PaperII
