/-
Paper II (`../paper/main.tex`, Appendix A, lines 5310-6253 of the working tree of
2026-12-29: `enc:uses`, `enc:notation`, `enc:tools`): draft statements of batch 6, and the shared
objects of Appendix A that batches 7 (Part F) and 8 (Part G) import.

Statements only (`def … : Prop`) and the constructions they mention; no proofs. Tiers as in
`../../DESIGN.md` §2.4: **M** mathematics, **R** correctness of an explicit construction, **T**
running time against an abstract `TimeModel` (stated and frozen, not provable in this model).

Environments of batch 6 and their statements.

| Label | Kind | Lean | Tier |
|---|---|---|---|
| enc:uses | `\encstatements` (batch 5) | `Batch5.Enc.FixedSpec`, `Batch5.Enc.GenSpec` | – |
| (text of enc:notation) | `𝒬_∅` | `NF.qEmpty`, `NFEmptyInstanceM` | M |
| enc:def-normal | definition | `NF.I1`, `NF.Defined`, `NF.IsTieRank`, `NF.key`, `NF.digit`, `NF.testPairs` | – |
| (text after enc:def-normal) | first differences | `NFFirstDiffM` | M |
| enc:keys | lemma | `EncKeysM` | M |
| enc:def-codes | definition | `Codes.Code`, `Codes.codesOf`, `Codes.Code.coef`, `Codes.Code.check`, `Codes.Code.bits`, `Codes.irr` | – |
| enc:codes | lemma | `EncCodesM`, `EncCodesT` | M, T |
| enc:trunc-codes | lemma | `EncTruncCodesM` | M |
| (paragraph Exposure) | definitions | `Expo.Frame`, `Expo.Cutoff`, `Expo.Status`, `Expo.IsCentroid`, `Expo.IsLC` | – |
| enc:centroids | lemma | `EncCentroidsM` | M |
| enc:def-exposure | definition, candidates, (E1)-(E3) | `Expo.RecSet`, `Expo.IsPiece`, `Expo.Cand`, `Expo.extData`, `Expo.E1`, `Expo.E2`, `Expo.E3`, `Expo.Fext`, `Expo.Floc`, `Expo.nu` | – |
| enc:exposure | lemma (i)-(vi) | `EncExposureI` … `EncExposureVI` | M |
| (paragraph Assembly) | definitions | `Asm.DecNode`, `Asm.Fr`, `Asm.AsmData`, `Asm.Conds`, `Asm.canon` | – |
| enc:assembly-fixed | lemma, (a)-(d) | `EncAssemblyFixedM` | M |
| enc:def-local | definition | `Loc.LocalSystem`, `Loc.LocalSystem.Valid`, `Loc.LocalSystem.msg`, `Loc.LocalSystem.outer` | – |
| enc:def-instances | definition | `Loc.LocalSystem.inst` (an `Enc.YInst`) | – |
| enc:counting | lemma | `EncCountingM` | M |
| enc:determined | lemma, (a), (b) | `EncDeterminedM`, `EncDeterminedComputedM`, `EncDeterminedUnusedM` | M |
| enc:messages | lemma | `EncMessagesM` | M |

The rows `enc:kruskal` and `enc:count` that DESIGN.md §4 lists under batch 6 are in Part F (after
line 6253) and are not in this file.

Deviations common to all statements of this file (each docstring lists its own).
1. Choices that the paper leaves free ("a fixed order", "a fixed injective code", "fix a tie
   rank") are made explicitly: elements of a strongly connected component in increasing index
   order, codes of message domains by the index in `Finset.equivFin`, the field of a code given by
   the least irreducible polynomial in the order of the binary numbers of their coefficients.
   Statements that hold for every tie rank quantify over all of them (`NF.IsTieRank`); a fixed one
   for the later parts is `NF.tieRank` (`Classical.epsilon`).
2. Sets that the paper lists are `Finset`s; graphs are Mathlib `SimpleGraph`s on `Fin n` (the
   totally ordered vertices of the paper); "subtree", "component" are expressed by reachability in
   the graph restricted to a vertex set (`Expo.restr`).
3. `O(·)` as an absolute constant chosen before everything else (or after `B`, `C`), as in
   DESIGN.md §2.2. Where the paper's proof gives an explicit bound, the statement uses it.
4. The time claims of `enc:codes` are the T statement `EncCodesT`; no other environment of this
   range claims time.
-/
import PaperII.Spec.Batch1
import PaperII.Spec.Batch5

namespace PaperII.Batch6

open RingCSPSpec PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc Polynomial

open Classical

noncomputable section

/-! ## §1 The normal form and keys (`enc:notation`, `enc:def-normal`, `enc:keys`) -/

namespace NF

variable (x : RedInput)

/-- `n = 2 n0 + 1`: the number of tasks of `𝓘_1`. -/
def nT : ℕ := 2 * x.I0.n0 + 1

/-- The task of a variable `v ∈ X_0` (indices `0, …, n0 - 1`). -/
def old (v : Fin x.I0.n0) : Fin (nT x) := ⟨v, by unfold nT; omega⟩

/-- The task `⊥` (index `n0`). -/
def bot : Fin (nT x) := ⟨x.I0.n0, by unfold nT; omega⟩

/-- The twin `v^s` of `v ∈ X_0` (index `n0 + 1 + v`). -/
def twin (v : Fin x.I0.n0) : Fin (nT x) := ⟨x.I0.n0 + 1 + v, by unfold nT; omega⟩

/-- The arcs of `G_cmp`: `u → v` for every comparison `u < v` or `u ≤ v` of `𝓘_0`. -/
def cmpArc (u v : Fin x.I0.n0) : Prop := ∃ c ∈ x.I0.cmp, c.x = u ∧ c.x' = v

/-- `u` and `v` lie in one strongly connected component of `G_cmp`. -/
def SameSCC (u v : Fin x.I0.n0) : Prop :=
  Relation.ReflTransGen (cmpArc x) u v ∧ Relation.ReflTransGen (cmpArc x) v u

/-- The normal form is defined: no strongly connected component of `G_cmp` contains both ends of
a strict comparison. -/
def Defined : Prop := ∀ c ∈ x.I0.cmp, c.strict = true → ¬ SameSCC x c.x c.x'

/-- The domain of a task: `lo`. (`⊥` has domain `{0}`; a twin that of its variable.) -/
def lo1 (i : Fin (nT x)) : ℕ :=
  if h : (i : ℕ) < x.I0.n0 then x.I0.lo ⟨i, h⟩
  else if h' : (i : ℕ) = x.I0.n0 then 0
  else x.I0.lo ⟨i - x.I0.n0 - 1, by have := i.2; unfold nT at this; omega⟩

/-- The domain of a task: `hi`. -/
def hi1 (i : Fin (nT x)) : ℕ :=
  if h : (i : ℕ) < x.I0.n0 then x.I0.hi ⟨i, h⟩
  else if h' : (i : ℕ) = x.I0.n0 then 0
  else x.I0.hi ⟨i - x.I0.n0 - 1, by have := i.2; unfold nT at this; omega⟩

lemma eqInv {n : ℕ} (u v : Fin n) (s : Finset (Fin n)) (hu : u ∈ s) (hv : v ∈ s) :
    OrderInvariant (fun a : s → ℤ => if a ⟨u, hu⟩ = a ⟨v, hv⟩ then (1 : ℚ) else 0) := by
  intro a a' h
  have e : a ⟨u, hu⟩ = a ⟨v, hv⟩ ↔ a' ⟨u, hu⟩ = a' ⟨v, hv⟩ := by
    have h1 := h ⟨u, hu⟩ ⟨v, hv⟩
    have h2 := h ⟨v, hv⟩ ⟨u, hu⟩
    constructor <;> intro e <;> omega
  simp only [e]

/-- The equality constraint `1[u = v]` on two tasks. -/
def eqCon (u v : Fin (nT x)) : OrderConstraint (nT x) ℚ :=
  ⟨{u, v}, fun a => if a ⟨u, by simp⟩ = a ⟨v, by simp⟩ then 1 else 0,
    eqInv u v {u, v} (by simp) (by simp)⟩

/-- A further constraint of `𝓘_0`, on the same variables of `𝓘_1`. -/
def liftC (c : OrderConstraint x.I0.n0 ℚ) : OrderConstraint (nT x) ℚ :=
  ⟨c.scope.map ⟨old x, fun a b h => Fin.ext (by simpa [old] using congrArg Fin.val h)⟩,
    fun a => c.f fun y => a ⟨old x y, Finset.mem_map_of_mem _ y.2⟩,
    fun a a' h => c.inv _ _ fun y y' => h _ _⟩

/-- The next element of the strongly connected component of `v` (in index order), if any. -/
def nextSCC (v : Fin x.I0.n0) : Option (Fin x.I0.n0) :=
  let s := Finset.univ.filter fun w => v < w ∧ SameSCC x v w
  if h : s.Nonempty then some (s.min' h) else none

/-- Step (ii): the equalities `1[x_i = x_{i+1}]` of every strongly connected component, its elements
in increasing index order. -/
def eqList : List (OrderConstraint (nT x) ℚ) :=
  (List.finRange x.I0.n0).filterMap fun v => (nextSCC x v).map fun w => eqCon x (old x v) (old x w)

/-- Step (iii): the twin constraints `1[v = v^s]`. -/
def twinList : List (OrderConstraint (nT x) ℚ) :=
  (List.finRange x.I0.n0).map fun v => eqCon x (old x v) (twin x v)

/-- Steps (ii), (iii) on comparisons: those with both ends in one component are deleted; weak
comparisons stay on `X_0`; a strict `u < v` becomes `u^s < v^s`. -/
def cmp1 : List (Comparison (nT x)) :=
  (x.I0.cmp.filter fun c => ¬ SameSCC x c.x c.x').map fun c =>
    if c.strict then ⟨twin x c.x, twin x c.x', true⟩ else ⟨old x c.x, old x c.x', false⟩

/-- **The normal form `𝓘_1`** (`enc:def-normal`, steps (i)-(iii)): tasks `Fin (2 n0 + 1)` (old
variables, `⊥`, twins), domains `lo1`, `hi1`, comparisons `cmp1`, further constraints: those of
`𝓘_0`, then the equalities of the components, then the twin constraints. (When `Defined x`
fails, the paper leaves `𝓘_1` undefined; the formula is used only under `Defined x`.) -/
def I1 : OrderInst ℚ where
  n0 := nT x
  lo := lo1 x
  hi := hi1 x
  cmp := cmp1 x
  further := x.I0.further.map (liftC x) ++ eqList x ++ twinList x

/-- `Z_A(𝓘_1) = Σ_a A(a|_U) Π_c f_c(a)` with `U ⊆ X_0` read on the old tasks. -/
def ZA1 (A : (Fin x.U.card → Bool) → ℕ) : ℚ :=
  ∑ a ∈ (I1 x).assignments,
    (A (fun i => decide (a (old x (x.uIso i).1) = 1)) : ℚ) * (I1 x).weight a

/-- `D_ι = ⌈log₂(2 n0 + 2)⌉`. -/
def Diota : ℕ := Nat.clog 2 (2 * x.I0.n0 + 2)

/-- `D_val = ⌈log₂(n0^C + 1)⌉`. -/
def Dval (C : ℕ) : ℕ := Nat.clog 2 (x.I0.n0 ^ C + 1)

/-- `D = D_val + D_ι`. -/
def D (C : ℕ) : ℕ := Dval x C + Diota x

/-- A tie rank (`enc:def-normal` (iv)): injective, below `2^{D_ι}`, increasing along every weak
comparison and decreasing along every strict comparison of `𝓘_1`. -/
def IsTieRank (ι : Fin (nT x) → ℕ) : Prop :=
  Function.Injective ι ∧ (∀ v, ι v < 2 ^ Diota x) ∧
    (∀ c ∈ cmp1 x, c.strict = false → ι c.x < ι c.x') ∧
    ∀ c ∈ cmp1 x, c.strict = true → ι c.x' < ι c.x

/-- The fixed tie rank used by the later parts (any tie rank; `enc:keys` says that one exists when
the normal form is defined). -/
def tieRank : Fin (nT x) → ℕ := Classical.epsilon (IsTieRank x)

/-- The key `κ_v(a) = a(v) 2^{D_ι} + ι(v)` (values of assignments are `≥ 0`). -/
def key (ι : Fin (nT x) → ℕ) (a : Fin (nT x) → ℤ) (v : Fin (nT x)) : ℕ :=
  (a v).toNat * 2 ^ Diota x + ι v

/-- Digit `j ∈ [D]` of a key written with `D` binary digits, numbered `1, …, D` from the most
significant (`true` = 1). -/
def digit (D k j : ℕ) : Bool := Nat.testBit k (D - j)

/-- The test pairs: for every further constraint of `𝓘_1` (in order) the pairs `(u, v)` of
distinct tasks of its scope with `ι u < ι v`, then the pairs `(⊥, u)` for `u ∈ U` in increasing
order. A pair in several constraints occurs once for each. -/
def testPairs (ι : Fin (nT x) → ℕ) : List (Fin (nT x) × Fin (nT x)) :=
  ((x.I0.further.map (liftC x) ++ eqList x ++ twinList x).flatMap fun c =>
      ((c.scope ×ˢ c.scope).filter fun p => p.1 ≠ p.2 ∧ ι p.1 < ι p.2).toList) ++
    List.ofFn fun i : Fin x.U.card => (bot x, old x (x.uIso i).1)

/-- `𝒬_∅` (text of `enc:notation`): the variables `y_u` and, for every `u ∈ U`, a constraint on
`{y_u}` with value `0`; one constraint with empty scope and value `0` if `U = ∅`. -/
def qEmpty (k : ℕ) : YInst where
  nX := k
  nY := k
  y := id
  cons := if k = 0 then [⟨∅, fun _ => 0⟩] else List.ofFn fun i : Fin k => ⟨{i}, fun _ => 0⟩

end NF

/-! ## §2 Codes (`enc:def-codes`, `enc:codes`, `enc:trunc-codes`) -/

namespace Codes

/-- `λ_w = ⌈log₂(2w)⌉`. -/
def lamW (w : ℕ) : ℕ := Nat.clog 2 (2 * w)

/-- The polynomial over `𝔽_2` whose coefficient of `X^i` is bit `i` of `k`. -/
def polyOfNat (k : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (Nat.size k), if k.testBit i then X ^ i else 0

/-- The polynomial over `𝔽_2` whose coefficient of `X^i` is the `i`-th entry of a bit list. -/
def polyOfBits (l : List Bool) : (ZMod 2)[X] :=
  ∑ i : Fin l.length, if l.get i then X ^ (i : ℕ) else 0

/-- The index of the first irreducible polynomial of degree `d` in the fixed order (the binary
number of its coefficients). -/
def irrIdx (d : ℕ) : ℕ :=
  sInf {k | 2 ^ d ≤ k ∧ k < 2 ^ (d + 1) ∧ Irreducible (polyOfNat k)}

/-- The polynomial defining `𝔽_{ρ'}` for `d = ρ' + λ_w`. -/
def irr (d : ℕ) : (ZMod 2)[X] := polyOfNat (irrIdx d)

/-- `f_x(ξ) = Σ_j x_j ξ^{j-1}` over `𝔽_2[X]` (reduced modulo `irr d` by the check). -/
def wordPolyP {w : ℕ} (x : Fin w → Bool) (ξ : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∑ j : Fin w, (if x j then 1 else 0) * ξ ^ (j : ℕ)

/-- A code (`enc:def-codes`): a grade `ρ`, a branch (`plus = true`: `+η_ρ`; `false`: `-η_{ρ-1}`)
and a summand, written in bits: `(ξ, ζ)` as `2(ρ' + λ_w)` bits (coefficients of `ξ` then `ζ`,
lowest first), or a word `y` as `w` bits. -/
structure Code where
  /-- The grade. -/
  ρ : ℕ
  /-- The branch. -/
  plus : Bool
  /-- The summand. -/
  summand : List Bool
  deriving DecidableEq

namespace Code

variable (w : ℕ) (κ : Code)

/-- `ρ'`: `ρ` for the branch `+η_ρ`, `ρ - 1` for `-η_{ρ-1}`. -/
def rho' : ℕ := if κ.plus then κ.ρ else κ.ρ - 1

/-- The length of the summand: `2(ρ' + λ_w)` if `ρ' < w`, else `w`. -/
def sumLen : ℕ := if κ.rho' < w then 2 * (κ.rho' + lamW w) else w

/-- A code of grade `ρ ∈ [w]` for words of width `w` (no code has the branch `-η_0`). -/
def Valid : Prop :=
  1 ≤ κ.ρ ∧ κ.ρ ≤ w ∧ (κ.plus = false → 2 ≤ κ.ρ) ∧ κ.summand.length = κ.sumLen w

/-- The coefficient `±|𝔽_{ρ'}|^{-1} = ±2^{-ρ'-λ_w}` (`ρ' < w`) or `±1` (`ρ' = w`). -/
def coef : ℚ :=
  (if κ.plus then 1 else -1) * (if κ.rho' < w then 1 / 2 ^ (κ.rho' + lamW w) else 1)

/-- The evaluation check on one operand `x`: `f_x(ξ) = ζ` in `𝔽_{ρ'}` (`ρ' < w`), or `x = y`. -/
def check (x : Fin w → Bool) : Prop :=
  if κ.rho' < w then
    let d := κ.rho' + lamW w
    wordPolyP x (polyOfBits (κ.summand.take d)) %ₘ irr d = polyOfBits (κ.summand.drop d)
  else κ.summand = List.ofFn x

/-- The number of bits of a code: `⌈log₂(w+1)⌉` for `ρ`, one for the branch, and the summand. -/
def bits : ℕ := Nat.clog 2 (w + 1) + 1 + κ.summand.length

end Code

/-- The words of length `k`. -/
def words (k : ℕ) : Finset (List Bool) := (Finset.univ : Finset (Fin k → Bool)).image List.ofFn

/-- The codes of grade `ρ` for words of width `w`. -/
def codesOf (w ρ : ℕ) : Finset Code :=
  ((({true, false} : Finset Bool).filter fun b => b = true ∨ 2 ≤ ρ).biUnion fun b =>
    (words (Code.sumLen w ⟨ρ, b, []⟩)).image fun s => (⟨ρ, b, s⟩ : Code))

/-- The value `coef · 1[check x] · 1[check x']` of a code at a test. -/
def Code.term (w : ℕ) (κ : Code) (x x' : Fin w → Bool) : ℚ :=
  κ.coef w * (if κ.check w x then 1 else 0) * (if κ.check w x' then 1 else 0)

end Codes

/-! ## §3 Exposure (paragraph *Exposure*, `enc:centroids`, `enc:def-exposure`)

A tree `T` on the totally ordered vertices `Fin n` (a `SimpleGraph`), with a `Frame`: masses,
priorities of edges (`Prio`: weight first, then a rank; distinct on the edges) and pins. -/

namespace Expo

/-- A priority: a weight and a rank, ordered lexicographically (weight first). -/
abbrev Prio := ℕ ×ₗ ℕ

/-- The weight of a priority. -/
def Prio.weight (p : Prio) : ℕ := (ofLex p).1

/-- A cutoff: a priority, or the symbol `(j, ∞)`. -/
inductive Cutoff where
  | prio (p : Prio)
  | inf (j : ℕ)

/-- The priority `p` lies above the cutoff `θ`; `(j, ∞)` lies above the priorities of weight at
most `j` and below the others. -/
def Above : Cutoff → Prio → Prop
  | .prio q, p => q < p
  | .inf j, p => j < p.weight

/-- Masses, priorities of edges and pins (`[D] × {0,1}`) on the vertices `Fin n`. -/
structure Frame (n : ℕ) where
  /-- Masses. -/
  mass : Fin n → ℕ
  /-- Priorities of edges (read on the edges of the graph at hand). -/
  prio : Sym2 (Fin n) → Prio
  /-- Pins: pairs of a digit and a bit. -/
  pins : Fin n → Finset (ℕ × Bool)

variable {n : ℕ} (F : Frame n) (T : SimpleGraph (Fin n))

/-- `m(X)`. -/
def Frame.massOf (X : Finset (Fin n)) : ℕ := ∑ x ∈ X, F.mass x

/-- The standing hypotheses of the paragraph *Exposure*: `T` a tree of maximum degree `3`,
positive masses, distinct priorities with weights in `{0, …, D+1}` on the edges, pins at digits in
`[D]`. -/
def Frame.Hyp (D : ℕ) : Prop :=
  T.IsTree ∧ (∀ v, (Finset.univ.filter (T.Adj v)).card ≤ 3) ∧ (∀ v, 0 < F.mass v) ∧
    Set.InjOn F.prio T.edgeSet ∧ (∀ e ∈ T.edgeSet, (F.prio e).weight ≤ D + 1) ∧
    ∀ v, ∀ p ∈ F.pins v, 1 ≤ p.1 ∧ p.1 ≤ D

/-- The graph `G` restricted to the vertex set `S` (other vertices isolated; `fromRel` only
symmetrises, as the relation is symmetric). -/
def restr (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => G.Adj u v ∧ u ∈ S ∧ v ∈ S

/-- `G'^{>θ}`: the edges of `G'` of priority above `θ`. -/
def above (G : SimpleGraph (Fin n)) (θ : Cutoff) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => G.Adj u v ∧ Above θ (F.prio s(u, v))

/-- The vertex set of the component of `y` in `G[S]` (empty if `y ∉ S`). -/
def comp (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (y : Fin n) : Finset (Fin n) :=
  if y ∈ S then S.filter fun z => (restr G S).Reachable y z else ∅

/-- `S` is a subtree: nonempty, with `T[S]` connected. -/
def IsSubtree (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, (restr T S).Reachable u v

/-- `c` is a centroid of `S`: every component of `T[S] - c` has mass at most `m(S)/2`. -/
def IsCentroid (S : Finset (Fin n)) (c : Fin n) : Prop :=
  c ∈ S ∧ ∀ y ∈ S.erase c, 2 * F.massOf (comp T (S.erase c) y) ≤ F.massOf S

/-- `c = c(S)`, the least centroid of `S`. -/
def IsLC (S : Finset (Fin n)) (c : Fin n) : Prop :=
  IsCentroid F T S c ∧ ∀ c', IsCentroid F T S c' → c ≤ c'

/-- Statuses of a vertex set at a digit. -/
inductive Status where
  | none
  | bit (b : Bool)
  | conflict
  deriving DecidableEq

/-- The status with pins of bit `0` present (`f`) and of bit `1` present (`t`). -/
def Status.ofFlags (f t : Bool) : Status :=
  match f, t with
  | false, false => .none
  | true, false => .bit false
  | false, true => .bit true
  | true, true => .conflict

/-- Some pin of bit `0` (in a set of this status). -/
def Status.hasF : Status → Bool
  | .bit false => true
  | .conflict => true
  | _ => false

/-- Some pin of bit `1`. -/
def Status.hasT : Status → Bool
  | .bit true => true
  | .conflict => true
  | _ => false

/-- The combination of the statuses `st i`, `i ∈ s` (`none` for no statuses). -/
def combine {α : Type} (s : Finset α) (st : α → Status) : Status :=
  Status.ofFlags (decide (∃ i ∈ s, (st i).hasF)) (decide (∃ i ∈ s, (st i).hasT))

/-- The status of a vertex set at digit `j`. -/
def status (X : Finset (Fin n)) (j : ℕ) : Status :=
  Status.ofFlags (decide (∃ v ∈ X, (j, false) ∈ F.pins v)) (decide (∃ v ∈ X, (j, true) ∈ F.pins v))

/-! ### The exposure -/

variable (Be : ℕ)

/-- The recursion sets of the exposure: `V(T)`, and, below a recursion set `S` of mass above `B_e`,
the vertex sets of the components of `T[S] - c(S)`. -/
inductive RecSet : Finset (Fin n) → Prop
  | root : RecSet Finset.univ
  | sub {S : Finset (Fin n)} {c y : Fin n} : RecSet S → Be < F.massOf S → IsLC F T S c →
      y ∈ S.erase c → RecSet (comp T (S.erase c) y)

/-- A small piece: a recursion set of mass at most `B_e`. -/
def SmallPiece (P : Finset (Fin n)) : Prop := RecSet F T Be P ∧ F.massOf P ≤ Be

/-- An exposed piece: `{c(S)}` for a recursion set `S` of mass above `B_e`. -/
def ExposedPiece (P : Finset (Fin n)) : Prop :=
  ∃ S c, RecSet F T Be S ∧ Be < F.massOf S ∧ IsLC F T S c ∧ P = {c}

/-- A piece of the exposure. -/
def IsPiece (P : Finset (Fin n)) : Prop := SmallPiece F T Be P ∨ ExposedPiece F T Be P

/-- The pieces. -/
def pieces : Finset (Finset (Fin n)) := Finset.univ.filter (IsPiece F T Be)

/-- The piece containing `v` (`∅` if none). -/
def pieceOf (v : Fin n) : Finset (Fin n) :=
  if h : ∃ P, IsPiece F T Be P ∧ v ∈ P then h.choose else ∅

/-- The host of a piece: its least centroid (`c` for an exposed piece `{c}`). -/
def IsHost (P : Finset (Fin n)) (h : Fin n) : Prop := IsPiece F T Be P ∧ IsLC F T P h

/-- The host of the piece of `v`. -/
def hostOf (v : Fin n) : Fin n :=
  if h : ∃ c, IsLC F T (pieceOf F T Be v) c then h.choose else v

/-- A cut edge `{u, v}`: an edge of `T` between distinct pieces. -/
def IsCut (u v : Fin n) : Prop := T.Adj u v ∧ pieceOf F T Be u ≠ pieceOf F T Be v

/-- A terminal: a vertex incident with a cut edge. -/
def IsTerminal (t : Fin n) : Prop := ∃ u, IsCut F T Be t u

/-- The terminals of a piece. -/
def terminalsOf (P : Finset (Fin n)) : Finset (Fin n) := P.filter (IsTerminal F T Be)

/-- All terminals. -/
def terminals : Finset (Fin n) := Finset.univ.filter (IsTerminal F T Be)

/-- The vertices of the least subtree of `T[P]` containing the terminals of `P`: those on a path of
`T[P]` between two terminals of `P`. -/
def steiner (P : Finset (Fin n)) : Finset (Fin n) :=
  P.filter fun v => ∃ t ∈ terminalsOf F T Be P, ∃ t' ∈ terminalsOf F T Be P,
    ∃ p : (restr T P).Walk t t', p.IsPath ∧ v ∈ p.support

/-- The vertices of the compressed tree of `P`: its terminals and the other vertices of degree `3`
of the least subtree containing them. -/
def compVerts (P : Finset (Fin n)) : Finset (Fin n) :=
  terminalsOf F T Be P ∪ (steiner F T Be P).filter fun v =>
    ((steiner F T Be P).filter (T.Adj v)).card = 3

/-- An edge `{u, v}` of the compressed tree of `P`, with label `ℓ`: a path of `T[P]` from `u` to `v`
whose inner vertices are suppressed (not vertices of the compressed tree), `ℓ` the least priority
on it. -/
def CompEdge (P : Finset (Fin n)) (u v : Fin n) (ℓ : Prio) : Prop :=
  u ∈ compVerts F T Be P ∧ v ∈ compVerts F T Be P ∧ ∃ p : (restr T P).Walk u v, p.IsPath ∧
    0 < p.length ∧ (∀ z ∈ p.support, z ≠ u → z ≠ v → z ∉ compVerts F T Be P) ∧
    (p.edges.map F.prio).min? = some ℓ

/-- The edges of `Ext(T)` with their labels: compressed edges and cut edges. -/
def ExtEdge (u v : Fin n) (ℓ : Prio) : Prop :=
  (∃ P, IsPiece F T Be P ∧ CompEdge F T Be P u v ℓ) ∨ (IsCut F T Be u v ∧ ℓ = F.prio s(u, v))

/-- A labelled graph on `Fin n` above a cutoff. -/
def labAbove (E : Fin n → Fin n → Prio → Prop) (θ : Cutoff) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => ∃ ℓ, E u v ℓ ∧ Above θ ℓ

/-- `Ext(T)^{>θ}`. -/
def extAbove (θ : Cutoff) : SimpleGraph (Fin n) := labAbove (ExtEdge F T Be) θ

/-- The forest `T_{>j} = T^{>(j,∞)}`. -/
def Tgt (G : SimpleGraph (Fin n)) (j : ℕ) : SimpleGraph (Fin n) := above F G (.inf j)

/-- The vertex set of the component of `x` in a graph on `Fin n`. -/
def gcomp (G : SimpleGraph (Fin n)) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun z => G.Reachable x z

/-! ### Candidates and exterior data -/

/-- A cut edge as listed in a candidate: priority, endpoints `u`, `v`, and their endpoint hosts. -/
structure CutRec (n : ℕ) where
  /-- The priority. -/
  prio : Prio
  /-- First endpoint. -/
  u : Fin n
  /-- Second endpoint. -/
  v : Fin n
  /-- Endpoint host of `u`. -/
  hu : Fin n
  /-- Endpoint host of `v`. -/
  hv : Fin n
  deriving DecidableEq

/-- An edge of a compressed tree as listed in a candidate: its host, its ends and its label. -/
structure CompRec (n : ℕ) where
  /-- The host of the piece. -/
  host : Fin n
  /-- First end. -/
  u : Fin n
  /-- Second end. -/
  v : Fin n
  /-- The label. -/
  label : Prio
  deriving DecidableEq

/-- A candidate (format of exterior data): hosts with masses and flags (`exposed`), cut edges,
labelled compressed trees per host, and a status per terminal and digit. -/
structure Cand (n : ℕ) where
  /-- The hosts. -/
  hosts : Finset (Fin n)
  /-- Their masses. -/
  hmass : Fin n → ℕ
  /-- Their flags (`true`: exposed). -/
  exposed : Fin n → Bool
  /-- The cut edges. -/
  cuts : Finset (CutRec n)
  /-- The edges of the compressed trees. -/
  comps : Finset (CompRec n)
  /-- Statuses of terminals at digits. -/
  status : Fin n → ℕ → Status

namespace Cand

variable {n : ℕ} (X : Cand n)

/-- The terminals of `X`: the endpoints of its cut edges. -/
def terms : Finset (Fin n) := X.cuts.image CutRec.u ∪ X.cuts.image CutRec.v

/-- The mass of a set of hosts. -/
def massOf (H : Finset (Fin n)) : ℕ := ∑ h ∈ H, X.hmass h

/-- The quotient (as a simple graph on the hosts): an edge between the endpoint hosts of every cut
edge. -/
def quot : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun h h' => ∃ e ∈ X.cuts, e.hu = h ∧ e.hv = h'

/-- `(E1)`: the quotient multigraph is a tree: the endpoint hosts are hosts, the quotient is
connected on the hosts, and there is one cut edge fewer than hosts (so no loop and no parallel
edge). -/
def E1 : Prop :=
  X.hosts.Nonempty ∧ (∀ e ∈ X.cuts, e.hu ∈ X.hosts ∧ e.hv ∈ X.hosts) ∧
    (∀ h ∈ X.hosts, ∀ h' ∈ X.hosts, (restr X.quot X.hosts).Reachable h h') ∧
    X.cuts.card + 1 = X.hosts.card

/-- The centroid property of an exposed host `c` in a set `H` of hosts. -/
def CentroidProp (H : Finset (Fin n)) (c : Fin n) : Prop :=
  c ∈ H ∧ X.exposed c = true ∧ ∀ y ∈ H.erase c,
    2 * X.massOf (comp X.quot (H.erase c) y) ≤ X.massOf H ∧
    (2 * X.massOf (comp X.quot (H.erase c) y) = X.massOf H →
      ∀ e ∈ X.cuts, (e.hu = c → e.hv ∈ comp X.quot (H.erase c) y → c < e.v) ∧
        (e.hv = c → e.hu ∈ comp X.quot (H.erase c) y → c < e.u))

/-- A set of hosts passes (`(E2)`): one small piece of mass at most `B_e`, or mass above `B_e`
and, for the least exposed host with the centroid property, every component of the quotient on
the other hosts passes. -/
inductive Passes (Be : ℕ) : Finset (Fin n) → Prop
  | small {h : Fin n} : X.hmass h ≤ Be → X.exposed h = false → Passes Be {h}
  | big {H : Finset (Fin n)} {c : Fin n} : Be < X.massOf H → X.CentroidProp H c →
      (∀ c', X.CentroidProp H c' → c ≤ c') →
      (∀ y ∈ H.erase c, Passes Be (comp X.quot (H.erase c) y)) → Passes Be H

/-- `(E2)`: the set of all hosts passes. -/
def E2 (Be : ℕ) : Prop := X.Passes Be X.hosts

/-- The labelled edges of `Ext(X)`: compressed edges and cut edges. -/
def ExtEdge (u v : Fin n) (ℓ : Prio) : Prop :=
  (∃ e ∈ X.comps, e.u = u ∧ e.v = v ∧ e.label = ℓ) ∨ ∃ e ∈ X.cuts, e.u = u ∧ e.v = v ∧ e.prio = ℓ

/-- `Ext(X)^{>(j,∞)}`. -/
def extGt (j : ℕ) : SimpleGraph (Fin n) := labAbove X.ExtEdge (.inf j)

/-- `(E3)`: for every `j ∈ [D]` and every component of `Ext(X)^{>(j,∞)}`, the combination of the
statuses at digit `j` of its terminals is not `conflict`. -/
def E3 (D : ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 1 D, ∀ v : Fin n,
    combine (gcomp (X.extGt j) v ∩ X.terms) (fun t => X.status t j) ≠ .conflict

/-- The exterior check `(E)`. -/
def E (Be D : ℕ) : Prop := X.E1 ∧ X.E2 Be ∧ X.E3 D

/-- `F_ext(X)`: pairs `(j, 𝒴)` of `j ∈ [D]` and a component of `Ext(X)^{>(j,∞)}` containing a
terminal, all of whose terminals have status `none` at `j`. -/
def Fext (D : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 D, ((X.terms.image (gcomp (X.extGt j))).filter fun Y =>
    ∀ t ∈ Y ∩ X.terms, X.status t j = .none).card

/-- Agreement in hosts, masses, flags and cut edges. -/
def AgreeCore (Y : Cand n) : Prop :=
  X.hosts = Y.hosts ∧ (∀ h ∈ X.hosts, X.hmass h = Y.hmass h ∧ X.exposed h = Y.exposed h) ∧
    X.cuts = Y.cuts

/-- An encoding length of a candidate, a vertex, a mass and a priority taking `ℓ'` bits: per host
`2ℓ' + 1` bits, per cut edge `5ℓ'`, per compressed edge `4ℓ'`, and `2D` bits of statuses per
terminal. -/
def encLen (ℓ' D : ℕ) : ℕ :=
  X.hosts.card * (2 * ℓ' + 1) + X.cuts.card * (5 * ℓ') + X.comps.card * (4 * ℓ') +
    X.terms.card * (2 * D)

end Cand

/-- The status of a terminal `t` at digit `j` in the exterior data: that of the component of `t`
in `T[Π]_{>j}`, `Π` the piece of `t`. -/
def termStatus (t : Fin n) (j : ℕ) : Status :=
  status F (comp (Tgt F T j) (pieceOf F T Be t) t) j

/-- The label of the compressed edge `{u, v}` of `P` (unique, as paths of a tree are). -/
def compLabel (P : Finset (Fin n)) (u v : Fin n) : Prio :=
  if h : ∃ ℓ, CompEdge F T Be P u v ℓ then h.choose else toLex (0, 0)

/-- **The exterior data `𝔛(T)`** (`enc:def-exposure`): hosts of the pieces with masses and flags;
cut edges `{u, v}` with `u < v`, their priorities and endpoint hosts; the compressed trees with
their labels (each edge once, as `u < v`, with the host of its piece); and the statuses of the
terminals (at digits `j ∈ [D]`; `none` elsewhere). -/
def extData (D : ℕ) : Cand n where
  hosts := Finset.univ.filter fun h => ∃ P, IsHost F T Be P h
  hmass h := F.massOf (pieceOf F T Be h)
  exposed h := decide (ExposedPiece F T Be (pieceOf F T Be h))
  cuts := (Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ IsCut F T Be e.1 e.2).image
    fun e => ⟨F.prio s(e.1, e.2), e.1, e.2, hostOf F T Be e.1, hostOf F T Be e.2⟩
  comps := (Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧
      ∃ ℓ, CompEdge F T Be (pieceOf F T Be e.1) e.1 e.2 ℓ).image
    fun e => ⟨hostOf F T Be e.1, e.1, e.2, compLabel F T Be (pieceOf F T Be e.1) e.1 e.2⟩
  status t j := if IsTerminal F T Be t ∧ j ∈ Finset.Icc 1 D then termStatus F T Be t j else .none

/-- `F_loc(Π)`: pairs `(j, Y)` of `j ∈ [D]` and a component `Y` of `T[Π]_{>j}` without terminal,
of status `none` at `j`. -/
def Floc (D : ℕ) (P : Finset (Fin n)) : ℕ :=
  ∑ j ∈ Finset.Icc 1 D, ((P.image (comp (Tgt F T j) P)).filter fun Y =>
    Y ∩ terminalsOf F T Be P = ∅ ∧ status F Y j = .none).card

/-- `comp_θ(x)`: the component of `x` in `T^{>θ}`. -/
def compTheta (θ : Cutoff) (x : Fin n) : Finset (Fin n) := gcomp (above F T θ) x

lemma mem_compTheta (θ : Cutoff) (x : Fin n) : x ∈ compTheta F T θ x := by
  simp [compTheta, gcomp]

/-- The name `ν_θ(x)`: the least terminal of `comp_θ(x)` if there is one, else its least vertex. -/
def nu (θ : Cutoff) (x : Fin n) : Fin n :=
  if h : (compTheta F T θ x ∩ terminals F T Be).Nonempty then (compTheta F T θ x ∩ terminals F T Be).min' h
  else (compTheta F T θ x).min' ⟨x, mem_compTheta F T θ x⟩

end Expo

/-! ## §4 Assembly (paragraph *Assembly*, `enc:assembly-fixed`)

`Γ` is a graph on `Fin n` with the masses and priorities of a `Frame`; `T ≤ Γ` is an edge set of
`Γ`; centroids and the exposure are those of `Expo` for `T`. -/

namespace Asm

open Expo

variable {n : ℕ} (F : Frame n) (T : SimpleGraph (Fin n)) (ℓ0 : ℕ)

/-- The standing hypotheses on `Γ`: connected, maximum degree `3`, positive masses, distinct
priorities on its edges. -/
def GammaHyp (Γ : SimpleGraph (Fin n)) : Prop :=
  Γ.Connected ∧ (∀ v, (Finset.univ.filter (Γ.Adj v)).card ≤ 3) ∧ (∀ v, 0 < F.mass v) ∧
    Set.InjOn F.prio Γ.edgeSet

/-- The nodes of the decomposition tree of `S`, with their depths: the root `S`; below an internal
node `S'` (`|S'| ≥ 2`) the sets of its split, `{c(S')}` and the components of `T[S'] - c(S')`. -/
inductive DecNode (S : Finset (Fin n)) : Finset (Fin n) → ℕ → Prop
  | root : DecNode S S 0
  | leaf {S' : Finset (Fin n)} {c : Fin n} {d : ℕ} : DecNode S S' d → 2 ≤ S'.card →
      IsLC F T S' c → DecNode S {c} (d + 1)
  | sub {S' : Finset (Fin n)} {c y : Fin n} {d : ℕ} : DecNode S S' d → 2 ≤ S'.card →
      IsLC F T S' c → y ∈ S'.erase c → DecNode S (comp T (S'.erase c) y) (d + 1)

/-- The frontier `Fr(S)`: the nodes at depth `ℓ_0` and the leaves at depth less than `ℓ_0`. -/
def Fr (S : Finset (Fin n)) : Set (Finset (Fin n)) :=
  {Y | DecNode F T S Y ℓ0 ∨ ∃ d < ℓ0, DecNode F T S Y d ∧ Y.card = 1}

/-- A kept internal node of the decomposition tree of `P`: internal, at a depth divisible by
`ℓ_0`. -/
def KeptInt (P Y : Finset (Fin n)) : Prop := ∃ d, DecNode F T P Y d ∧ 2 ≤ Y.card ∧ ℓ0 ∣ d

/-- A kept node: a kept internal node or a leaf. -/
def Kept (P Y : Finset (Fin n)) : Prop :=
  KeptInt F T ℓ0 P Y ∨ ∃ d, DecNode F T P Y d ∧ Y.card = 1

/-- `Y'` is the kept parent of the kept node `Y ≠ P`: its nearest proper ancestor at a depth
divisible by `ℓ_0` (ancestors are the supersets at smaller depths). -/
def KeptParent (P Y Y' : Finset (Fin n)) : Prop :=
  ∃ d, DecNode F T P Y d ∧ 1 ≤ d ∧ DecNode F T P Y' (ℓ0 * ((d - 1) / ℓ0)) ∧ Y ⊆ Y'

/-- `𝔡 = ⌊log₂ B_e / ℓ_0⌋ + 1`. -/
def dd (Be : ℕ) : ℕ := Nat.log 2 Be / ℓ0 + 1

/-- Assembly data: for every vertex a bit `a_v` (active), a set `S_v` and a pointer
(`none` or `(p, k)`). -/
structure AsmData (n : ℕ) where
  /-- Active. -/
  act : Fin n → Bool
  /-- The sets `S_v`. -/
  S : Fin n → Finset (Fin n)
  /-- The pointers. -/
  ptr : Fin n → Option (Fin n × ℕ)

namespace AsmData

variable {n : ℕ} (A : AsmData n)

/-- `out_v`. -/
def out (v : Fin n) : Finset (Fin n) := if A.act v then A.S v else {v}

/-- `R_v`: the `w` with `ptr_w = (v, k)` for some `k`. -/
def R (v : Fin n) : Finset (Fin n) := Finset.univ.filter fun w => ∃ k, A.ptr w = some (v, k)

/-- The format of assembly data: `v ∈ S_v`, `|S_v| ≥ 2` if active, and every pointer `(p, k)` has
`p ≠ v` and `1 ≤ k ≤ log₂ B_e`. -/
def WF (Be : ℕ) : Prop :=
  ∀ v, v ∈ A.S v ∧ (A.act v = true → 2 ≤ (A.S v).card) ∧
    ∀ p k, A.ptr v = some (p, k) → p ≠ v ∧ 1 ≤ k ∧ 2 ^ k ≤ Be

end AsmData

/-- `T[S]` is a tree: `S` nonempty, `T[S]` connected, with `|S| - 1` edges. -/
def IsTreeOn (S : Finset (Fin n)) : Prop :=
  IsSubtree T S ∧ ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ T.Adj p.1 p.2).card + 1 = S.card

/-- The assembly conditions `(A1)`-`(A4)` (with the format `WF`) for an edge set `T` and a
candidate `X`. -/
def Conds (Be : ℕ) (X : Cand n) (A : AsmData n) : Prop :=
  A.WF Be ∧
  -- (A1)
  (∀ v, (v ∈ X.hosts → A.ptr v = none ∧ (X.exposed v = true ∨ X.hmass v = 1 → A.act v = false)) ∧
    (v ∉ X.hosts → A.ptr v ≠ none)) ∧
  -- (A2)
  (∀ v, A.act v = false → A.S v = {v} ∧ A.R v = ∅) ∧
  -- (A3)
  (∀ v, A.act v = true →
    (∀ w ∈ A.R v, ∀ w' ∈ A.R v, w ≠ w' → Disjoint (A.out w) (A.out w')) ∧
    (∀ w ∈ A.R v, v ∉ A.out w) ∧
    A.S v = insert v ((A.R v).biUnion A.out) ∧
    IsTreeOn T (A.S v) ∧ IsLC F T (A.S v) v ∧
    Fr F T ℓ0 (A.S v) = ↑(insert {v} ((A.R v).image A.out)) ∧
    ∀ w k, A.ptr w = some (v, k) → 2 ^ k ≤ F.massOf (A.S v) ∧ F.massOf (A.S v) < 2 ^ (k + 1)) ∧
  -- (A4)
  (∀ v ∈ X.hosts, F.massOf (A.out v) = X.hmass v ∧ (X.exposed v = true → A.out v = {v}) ∧
    (∀ a ∈ A.out v, ∀ b ∈ A.out v, (restr T (A.out v)).Reachable a b) ∧
    ∀ a b, (T.Adj a b ∧ a ∈ A.out v ∧ b ∉ A.out v) ↔
      ∃ e ∈ X.cuts, e.prio = F.prio s(a, b) ∧
        ((e.u = a ∧ e.v = b ∧ e.hu = v) ∨ (e.u = b ∧ e.v = a ∧ e.hv = v))) ∧
  -- (A4), every cut record with an endpoint host `v` is such a boundary edge (with its priority)
  (∀ v ∈ X.hosts, ∀ e ∈ X.cuts,
    (e.hu = v → T.Adj e.u e.v ∧ e.u ∈ A.out v ∧ e.v ∉ A.out v ∧ e.prio = F.prio s(e.u, e.v)) ∧
    (e.hv = v → T.Adj e.u e.v ∧ e.v ∈ A.out v ∧ e.u ∉ A.out v ∧ e.prio = F.prio s(e.u, e.v)))

/-- The kept internal node of the decomposition tree of the piece of `v` hosted by `v`, if any. -/
def hosted (Be : ℕ) (v : Fin n) : Option (Finset (Fin n)) :=
  if h : ∃ Y, KeptInt F T ℓ0 (pieceOf F T Be v) Y ∧ IsLC F T Y v then some h.choose else none

/-- The kept parent of the kept node `out_v` (`{v}` or the node hosted by `v`). -/
def parentOf (Be : ℕ) (v : Fin n) : Finset (Fin n) :=
  let Y := (hosted F T ℓ0 Be v).getD {v}
  if h : ∃ Y', KeptParent F T ℓ0 (pieceOf F T Be v) Y Y' then h.choose else ∅

/-- The least centroid of a set (`v` if none). -/
def lcOr (S : Finset (Fin n)) (v : Fin n) : Fin n :=
  if h : ∃ c, IsLC F T S c then h.choose else v

/-- **The assembly data of `enc:assembly-fixed`**: `a_v = 1` exactly if `v` hosts a kept internal
node, which is then `S_v`; `S_v = {v}` otherwise; no pointer at a host; otherwise
`ptr_v = (p, ⌊log₂ m(S_p)⌋)` with `S_p` the kept parent of `out_v`. -/
def canon (Be : ℕ) : AsmData n where
  act v := (hosted F T ℓ0 Be v).isSome
  S v := (hosted F T ℓ0 Be v).getD {v}
  ptr v := if ∃ P, IsHost F T Be P v then none
    else some (lcOr F T (parentOf F T ℓ0 Be v) v, Nat.log 2 (F.massOf (parentOf F T ℓ0 Be v)))

end Asm

/-! ## §5 Local systems (`enc:def-local`, `enc:def-instances`) -/

namespace Loc

/-- **A local system** (`enc:def-local`) with outputs indexed by `Fin nU` (the elements of `U` in
increasing order): cells with blocks `Fin J`, local values, potential links (sender, receiver,
type, payload map; `none`: the link is not used), checks, additive quantities in `ℤ^k`, and for
every `u` a cell `δ_u` with a map `υ_u`. -/
structure LocalSystem (nU : ℕ) where
  /-- Cells. -/
  Cell : Type
  [cellFin : Fintype Cell]
  /-- Number of blocks. -/
  J : ℕ
  /-- The block of a cell. -/
  blk : Cell → Fin J
  /-- Local values. -/
  X : Cell → Type
  [xFin : ∀ δ, Fintype (X δ)]
  /-- Potential links. -/
  Link : Type
  [linkFin : Fintype Link]
  /-- Sender. -/
  snd : Link → Cell
  /-- Receiver. -/
  rcv : Link → Cell
  /-- `rcv(ψ) ≠ snd(ψ)`. -/
  rcv_ne : ∀ ψ, rcv ψ ≠ snd ψ
  /-- Types. -/
  Ty : Type
  [tyFin : Fintype Ty]
  /-- The type of a link. -/
  ty : Link → Ty
  /-- Payload maps. -/
  pay : (ψ : Link) → X (snd ψ) → Option (List Bool)
  /-- Checks: the local value and the payloads of the received links. -/
  chk : (δ : Cell) → X δ → ({ψ // rcv ψ = δ} → Option (List Bool)) → Bool
  /-- Dimension of the additive quantities. -/
  k : ℕ
  /-- Additive quantities. -/
  add : (δ : Cell) → X δ → Fin k → ℤ
  /-- The cells `δ_u`. -/
  cellU : Fin nU → Cell
  /-- The maps `υ_u`. -/
  ups : (u : Fin nU) → X (cellU u) → Bool

attribute [instance] LocalSystem.cellFin LocalSystem.xFin LocalSystem.linkFin LocalSystem.tyFin

namespace LocalSystem

variable {nU : ℕ} (L : LocalSystem nU)

/-- Terms. -/
abbrev Term := (δ : L.Cell) → L.X δ

/-- A term is locally valid. -/
def Valid (x : L.Term) : Prop :=
  ∀ δ, L.chk δ (x δ) (fun ψ => L.pay ψ.1 (x (L.snd ψ.1))) = true

/-- The output `y(x)`. -/
def out (x : L.Term) : Fin nU → Bool := fun u => L.ups u (x (L.cellU u))

/-- Channels `(g, g', ϑ)`, `g ≠ g'`. -/
abbrev Chan := {c : Fin L.J × Fin L.J × L.Ty // c.1 ≠ c.2.1}

/-- The potential links of a channel. -/
def potLinks (γ : L.Chan) : Finset L.Link :=
  Finset.univ.filter fun ψ => L.ty ψ = γ.1.2.2 ∧ L.blk (L.snd ψ) = γ.1.1 ∧ L.blk (L.rcv ψ) = γ.1.2.1

/-- The message `M_γ(x)`. -/
def msg (x : L.Term) (γ : L.Chan) : Finset (L.Link × List Bool) :=
  ((L.potLinks γ).filter fun ψ => (L.pay ψ (x (L.snd ψ))).isSome).image
    fun ψ => (ψ, (L.pay ψ (x (L.snd ψ))).getD [])

/-- Outer data: subtotals per block, and a count and a total length per channel. -/
structure OuterData (L : LocalSystem nU) where
  /-- Subtotals. -/
  sub : Fin L.J → Fin L.k → ℤ
  /-- Counts. -/
  cnt : L.Chan → ℕ
  /-- Total payload lengths. -/
  len : L.Chan → ℕ

/-- The outer data `o(x)`. -/
def outer (x : L.Term) : L.OuterData where
  sub g := fun i => ∑ δ ∈ Finset.univ.filter (fun δ => L.blk δ = g), L.add δ (x δ) i
  cnt γ := (L.msg x γ).card
  len γ := ∑ e ∈ L.msg x γ, e.2.length

end LocalSystem

/-- The words of length at most `l`. -/
def wordsUpTo (l : ℕ) : Finset (List Bool) := (Finset.range (l + 1)).biUnion Codes.words

/-- A message domain: the sets of `cnt` pairs `(ψ, p)` of a link of `P` and a word, with distinct
links and words of total length `len`. -/
def msgDomain {α : Type} [DecidableEq α] (P : Finset α) (cnt len : ℕ) :
    Finset (Finset (α × List Bool)) :=
  ((P ×ˢ wordsUpTo len).powerset).filter fun s =>
    s.card = cnt ∧ (s.image Prod.fst).card = cnt ∧ ∑ e ∈ s, e.2.length = len

namespace LocalSystem

variable {nU : ℕ} (L : LocalSystem nU) (o : L.OuterData)

/-- The domain `𝔇_γ(o)`. -/
def domain (γ : L.Chan) : Finset (Finset (L.Link × List Bool)) :=
  msgDomain (L.potLinks γ) (o.cnt γ) (o.len γ)

/-- The number `⌈log₂ max{1, |𝔇_γ(o)|}⌉` of message variables of `γ`. -/
def nVar (γ : L.Chan) : ℕ := Nat.clog 2 (max 1 (L.domain o γ).card)

/-- The fixed injective code `cd_γ` of the domain: the binary digits of the index of an element
in `Finset.equivFin` (all `false` outside the domain). -/
def cd (γ : L.Chan) (M : Finset (L.Link × List Bool)) : Fin (L.nVar o γ) → Bool :=
  if h : M ∈ L.domain o γ then fun i => Nat.testBit ((L.domain o γ).equivFin ⟨M, h⟩) i
  else fun _ => false

/-- The variables of `𝒬_o`: message variables, then the `y_u`. -/
abbrev VarT := (Σ γ : L.Chan, Fin (L.nVar o γ)) ⊕ Fin nU

/-- Their numbering. -/
def ve : L.VarT o ≃ Fin (Fintype.card (L.VarT o)) := Fintype.equivFin _

/-- The scope of the constraint of block `g`. -/
def scope (g : Fin L.J) : Finset (Fin (Fintype.card (L.VarT o))) :=
  Finset.univ.filter fun v => match (L.ve o).symm v with
    | .inl m => m.1.1.1 = g ∨ m.1.1.2.1 = g
    | .inr u => L.blk (L.cellU u) = g

/-- The tuples of local values of the cells of block `g`. -/
abbrev BTuple (g : Fin L.J) := (δ : {δ // L.blk δ = g}) → L.X δ

/-- The payload of `ψ` computed inside block `g` (`none` if its sender is not in `g`). -/
def payIn (g : Fin L.J) (xg : L.BTuple g) (ψ : L.Link) : Option (List Bool) :=
  if h : L.blk (L.snd ψ) = g then L.pay ψ (xg ⟨L.snd ψ, h⟩) else none

/-- `M_γ(x)` for a channel from `g`, from the local values of `g`. -/
def msgIn (g : Fin L.J) (xg : L.BTuple g) (γ : L.Chan) : Finset (L.Link × List Bool) :=
  ((L.potLinks γ).filter fun ψ => (L.payIn g xg ψ).isSome).image
    fun ψ => (ψ, (L.payIn g xg ψ).getD [])

/-- The message `M̂_γ` coded by an assignment (`none` if no element of the domain has that code). -/
def decode (γ : L.Chan) (m : Fin (L.nVar o γ) → Bool) : Option (Finset (L.Link × List Bool)) :=
  if h : ∃ M ∈ L.domain o γ, L.cd o γ M = m then some h.choose else none

/-- The word `p` with `(ψ, p) ∈ M`, if any. -/
def lookup (M : Finset (L.Link × List Bool)) (ψ : L.Link) : Option (List Bool) :=
  if h : ∃ p, (ψ, p) ∈ M then some h.choose else none

/-- Conditions (i)-(v) of `enc:def-instances` for block `g`, an assignment `φ` of the variables of
`𝒬_o` and local values `x_g` of the cells of `g`. -/
def Cnd (g : Fin L.J) (φ : Fin (Fintype.card (L.VarT o)) → Bool) (xg : L.BTuple g) : Prop :=
  let m : (γ : L.Chan) → Fin (L.nVar o γ) → Bool := fun γ i => φ (L.ve o (.inl ⟨γ, i⟩))
  -- (i)
  (∀ γ : L.Chan, (γ.1.1 = g ∨ γ.1.2.1 = g) → (L.decode o γ (m γ)).isSome) ∧
  -- (ii)
  (∀ γ : L.Chan, γ.1.1 = g → L.decode o γ (m γ) = some (L.msgIn g xg γ)) ∧
  -- (iii)
  (∀ δ : {δ // L.blk δ = g}, L.chk δ.1 (xg δ) (fun ψ =>
      if L.blk (L.snd ψ.1) = g then L.payIn g xg ψ.1
      else if hne : L.blk (L.snd ψ.1) ≠ g then
        match L.decode o ⟨(L.blk (L.snd ψ.1), g, L.ty ψ.1), hne⟩
          (m ⟨(L.blk (L.snd ψ.1), g, L.ty ψ.1), hne⟩) with
        | some M => L.lookup M ψ.1
        | none => none
      else none) = true) ∧
  -- (iv)
  (∀ i, ∑ δ : {δ // L.blk δ = g}, L.add δ.1 (xg δ) i = o.sub g i) ∧
  -- (v)
  ∀ u (hu : L.blk (L.cellU u) = g), φ (L.ve o (.inr u)) = L.ups u (xg ⟨L.cellU u, hu⟩)

/-- The value of the constraint of block `g` at an assignment: the number of tuples `x_g` meeting
(i)-(v). -/
def value (g : Fin L.J) (φ : Fin (Fintype.card (L.VarT o)) → Bool) : ℤ :=
  ((Finset.univ : Finset (L.BTuple g)).filter (L.Cnd o g φ)).card

/-- **The instance `𝒬_o(ℒ)`** (`enc:def-instances`), as an integral instance with Boolean
variables (`Batch5.Enc.YInst`): message variables and the `y_u`, one constraint per block, whose
function is `value` read on its scope. -/
def inst : YInst where
  nX := Fintype.card (L.VarT o)
  nY := nU
  y u := L.ve o (.inr u)
  cons := List.ofFn fun g : Fin L.J =>
    ⟨L.scope o g, fun b => L.value o g fun v => if h : v ∈ L.scope o g then b ⟨v, h⟩ else false⟩

/-- The assignment `((cd_γ(M_γ(x)))_γ, y(x))` of the variables of `𝒬_o` given by a term. -/
def asg (x : L.Term) : Fin (Fintype.card (L.VarT o)) → Bool := fun v =>
  match (L.ve o).symm v with
  | .inl m => L.cd o m.1 (L.msg x m.1) m.2
  | .inr u => L.out x u

/-- The local values of the cells of block `g` in a term. -/
def restrictB (x : L.Term) (g : Fin L.J) : L.BTuple g := fun δ => x δ.1

end LocalSystem

/-- `Z(𝒬^A)` for `A : {0,1}^U → ℤ`. -/
def YInst.ZAz (Q : YInst) {k : ℕ} (A : (Fin k → Bool) → ℤ) : ℤ :=
  ∑ φ : Fin Q.nX → Bool, A (Q.readY φ) * (Q.cons.map fun c => c.f fun z => φ z).prod

/-- A local system obtained by adding fields (`enc:determined`): the cells, blocks and cells `δ_u`
of `L`, local values `X_δ × Z_δ`, outputs `υ_u` read on the first component, and arbitrary links,
checks and additive quantities. -/
structure FieldExt {nU : ℕ} (L : LocalSystem nU) where
  /-- The values of the added fields. -/
  Z : L.Cell → Type
  [zFin : ∀ δ, Fintype (Z δ)]
  /-- Links. -/
  Link : Type
  [linkFin : Fintype Link]
  /-- Senders. -/
  snd : Link → L.Cell
  /-- Receivers. -/
  rcv : Link → L.Cell
  /-- `rcv ≠ snd`. -/
  rcv_ne : ∀ ψ, rcv ψ ≠ snd ψ
  /-- Types. -/
  Ty : Type
  [tyFin : Fintype Ty]
  /-- Type of a link. -/
  ty : Link → Ty
  /-- Payload maps. -/
  pay : (ψ : Link) → L.X (snd ψ) × Z (snd ψ) → Option (List Bool)
  /-- Checks. -/
  chk : (δ : L.Cell) → L.X δ × Z δ → ({ψ // rcv ψ = δ} → Option (List Bool)) → Bool
  /-- Dimension of the additive quantities. -/
  k : ℕ
  /-- Additive quantities. -/
  add : (δ : L.Cell) → L.X δ × Z δ → Fin k → ℤ

attribute [instance] FieldExt.zFin FieldExt.linkFin FieldExt.tyFin

namespace FieldExt

variable {nU : ℕ} {L : LocalSystem nU} (E : FieldExt L)

/-- The local system `ℒ^+`. -/
def sys : LocalSystem nU where
  Cell := L.Cell
  J := L.J
  blk := L.blk
  X δ := L.X δ × E.Z δ
  Link := E.Link
  snd := E.snd
  rcv := E.rcv
  rcv_ne := E.rcv_ne
  Ty := E.Ty
  ty := E.ty
  pay := E.pay
  chk := E.chk
  k := E.k
  add := E.add
  cellU := L.cellU
  ups u xz := L.ups u xz.1

/-- The term `(x, z)` of `ℒ^+`. -/
def pair (x : L.Term) (z : (δ : L.Cell) → E.Z δ) : E.sys.Term := fun δ => (x δ, z δ)

/-- The first component of a term of `ℒ^+`. -/
def fst (t : E.sys.Term) : L.Term := fun δ => (t δ).1

/-- `n(x)`: the number of `z` with `(x, z)` locally valid in `ℒ^+`. -/
def nExt (x : L.Term) : ℕ :=
  ((Finset.univ : Finset ((δ : L.Cell) → E.Z δ)).filter fun z => E.sys.Valid (E.pair x z)).card

end FieldExt

end Loc

/-! ## §6 Helpers for the statements -/

namespace Expo

variable {n : ℕ} (F : Frame n) (T : SimpleGraph (Fin n))

/-- The set `Π_h` containing `v`, for a family of sets indexed by hosts (`v` if none). -/
def partHost (H : Finset (Fin n)) (Ps : Fin n → Finset (Fin n)) (v : Fin n) : Fin n :=
  if h : ∃ h ∈ H, v ∈ Ps h then h.choose else v

/-- The edges of `T` between distinct sets `Π_h`, as cut records (`u < v`, priority, endpoint
hosts). -/
def cutsOfParts (H : Finset (Fin n)) (Ps : Fin n → Finset (Fin n)) : Finset (CutRec n) :=
  (Finset.univ.filter fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ T.Adj e.1 e.2 ∧ partHost H Ps e.1 ≠ partHost H Ps e.2).image
    fun e => ⟨F.prio s(e.1, e.2), e.1, e.2, partHost H Ps e.1, partHost H Ps e.2⟩

/-- The cut edges of the exposure, as pairs `u < v`. -/
def cutPairs (Be : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ IsCut F T Be e.1 e.2

end Expo

/-! ## §7 Statements -/

section Statements

open Expo Asm Loc Loc.LocalSystem

/-- **`𝒬_∅`** (text of `enc:notation`). Tier **M**.

Paper: "Let `𝒬_∅` be the instance with the variables `y_u` and, for every `u ∈ U`, a constraint on
`{y_u}` with value `0` (one constraint with empty scope and value `0` if `U = ∅`); so
`Z(𝒬_∅^A) = 0`, and `𝒬_∅` is as in (F2) and (R2), with `s = max{|U|, 1}`, `d = 1` and constant
`β`."

Formal: for `k = |U|`: `Z(𝒬_∅^A) = 0` for every `A`, the `y_u` are the variables
(`nY = k`), the two-scope property of (F2)/(R2), at most `max{k, 1}` variables, scopes of at most
one variable, and at most `max{k, 1}` constraints. (Constant `β` is a time claim; the evaluation of
the constant `0` is not stated.) -/
def NFEmptyInstanceM : Prop :=
  ∀ k : ℕ, (∀ A : (Fin k → Bool) → ℕ, (NF.qEmpty k).ZA A = 0) ∧ (NF.qEmpty k).nY = k ∧
    (NF.qEmpty k).TwoScopes ∧ (NF.qEmpty k).nX ≤ max k 1 ∧
    (∀ c ∈ (NF.qEmpty k).cons, c.scope.card ≤ 1) ∧ (NF.qEmpty k).cons.length ≤ max k 1

/-- **First differences of keys** (text after `enc:def-normal`). Tier **M**.

Paper: "Keys of distinct tasks differ in a tie digit, as `ι` is injective, so they are distinct.
Let `j` be the first digit in which `κ_x(a)` and `κ_{x'}(a)` differ, and `b` the bit of `κ_x(a)`
there; then `κ_x(a) < κ_{x'}(a)` exactly if `b = 0`. If `j ≤ D_val`, then `a(x) ≠ a(x')`, and
`a(x) < a(x')` exactly if `b = 0`; if `j > D_val`, then `a(x) = a(x')`."

Formal: under the hypotheses of the reductions (domains in `{0, …, n0^C}`), for every tie rank and
assignment `a` of `𝓘_1`, keys of distinct tasks are distinct and below `2^D`, and for every digit
`j ∈ [D]` at which they differ and before which they agree, the three claims hold. -/
def NFFirstDiffM : Prop :=
  ∀ (x : RedInput) (B C : ℕ), x.Hyp B C → ∀ ι, NF.IsTieRank x ι →
    ∀ a ∈ (NF.I1 x).assignments, ∀ u v : Fin (NF.nT x), u ≠ v →
      let ku := NF.key x ι a u
      let kv := NF.key x ι a v
      let D := NF.D x C
      ku ≠ kv ∧ ku < 2 ^ D ∧
      ∀ j ∈ Finset.Icc 1 D, NF.digit D ku j ≠ NF.digit D kv j →
        (∀ j' ∈ Finset.Icc 1 D, j' < j → NF.digit D ku j' = NF.digit D kv j') →
        (ku < kv ↔ NF.digit D ku j = false) ∧
        (j ≤ NF.Dval x C → a u ≠ a v ∧ (a u < a v ↔ NF.digit D ku j = false)) ∧
        (NF.Dval x C < j → a u = a v)

/-- **enc:keys** (keys). Tier **M**.

Paper: "If some strongly connected component of `G_cmp` contains both ends of a strict comparison,
then `Z_A(𝓘_0) = 0`. Otherwise, a tie rank exists; an assignment `a` of `𝓘_1` satisfies the
comparisons of `𝓘_1` exactly if `κ_x(a) < κ_{x'}(a)` for every arc `x → x'`;
`Z_A(𝓘_1) = Z_A(𝓘_0)`; and `𝓘_1` has `n = 2n0 + 1` tasks, at most `m0` comparisons, at most
`r + 2n0` further constraints, all with values `0` and `1` and on at most `max{B, 2}` tasks, and
`O(n0 + r)` test pairs."

Formal: under the hypotheses of the reductions. Values `0`, `1` on the boxes of the scopes (the
only assignments that `Z` reads, as in `RedInput.Hyp`). The `O(n0 + r)` is the proof's explicit
bound `C(max{B,2}, 2)(r + 2n0) + n0`, for every tie rank.

Deviations: `A` has values in `ℕ` (as in `RedInput.ZA`); the first claim does not need the
hypotheses and holds for every `A`. -/
def EncKeysM : Prop :=
  ∀ (x : RedInput) (B C : ℕ), x.Hyp B C →
    (¬ NF.Defined x → ∀ A, x.ZA A = 0) ∧
    (NF.Defined x →
      (∃ ι, NF.IsTieRank x ι) ∧
      (∀ ι, NF.IsTieRank x ι → ∀ a ∈ (NF.I1 x).assignments,
        ((∀ c ∈ (NF.I1 x).cmp, c.holds a) ↔
          ∀ c ∈ (NF.I1 x).cmp, NF.key x ι a c.x < NF.key x ι a c.x')) ∧
      (∀ A, NF.ZA1 x A = x.ZA A) ∧
      (NF.I1 x).n0 = 2 * x.I0.n0 + 1 ∧ (NF.I1 x).m0 ≤ x.I0.m0 ∧
      (NF.I1 x).r ≤ x.I0.r + 2 * x.I0.n0 ∧
      (∀ c ∈ (NF.I1 x).further, ∀ a ∈ scopeBox c.scope (NF.I1 x).lo (NF.I1 x).hi,
        c.f a = 0 ∨ c.f a = 1) ∧
      (∀ c ∈ (NF.I1 x).further, c.scope.card ≤ max B 2) ∧
      ∀ ι, NF.IsTieRank x ι →
        (NF.testPairs x ι).length ≤ (max B 2).choose 2 * (x.I0.r + 2 * x.I0.n0) + x.I0.n0)

/-- **enc:codes** (codes). Tier **M** (the time claims are `EncCodesT`).

Paper: "For a test of two words `x, x' ∈ {0,1}^w` and `ρ ∈ [w]`, the sum over the codes of grade
`ρ` of their coefficients times the product of their two evaluation checks is `Δ_ρ(x, x')` of
lem:truncation. A code of grade `ρ` has at most `2ρ + 3λ_w + 1 ≤ 6w` bits, the binary exponent of
its denominator is at most `ρ + λ_w`, and there are at most `2^{2ρ+2λ_w+1}` codes of grade `ρ`.
[…] In particular, tests of widths `w_1, …, w_k` have codes of total length at most
`6(w_1 + ⋯ + w_k)`."

Formal: `Δ_ρ` is `Truncation.delta` of batch 1 (defined with `GaloisField 2 (ρ' + λ_w)`); the codes
use the field `𝔽_2[X]/(irr (ρ' + λ_w))`. Included (proof of the lemma): `irr d` is irreducible of
degree `d` for `d ≥ 1`, so that `𝔽_{ρ'}` is a field. "Binary exponent of the denominator" is
`den ∣ 2^{ρ+λ_w}`. -/
def EncCodesM : Prop :=
  (∀ d : ℕ, 1 ≤ d → Irreducible (Codes.irr d) ∧ (Codes.irr d).natDegree = d) ∧
  (∀ (w ρ : ℕ) (hw : 1 ≤ w), 1 ≤ ρ → ρ ≤ w →
    (∀ x x' : Fin w → Bool,
      ∑ κ ∈ Codes.codesOf w ρ, κ.term w x x' = Truncation.delta ⟨w, hw, x, x'⟩ ρ) ∧
    (∀ κ ∈ Codes.codesOf w ρ, κ.Valid w ∧ κ.ρ = ρ ∧
      κ.bits w ≤ 2 * ρ + 3 * Codes.lamW w + 1 ∧
      (κ.coef w).den ∣ 2 ^ (ρ + Codes.lamW w)) ∧
    2 * ρ + 3 * Codes.lamW w + 1 ≤ 6 * w ∧
    (Codes.codesOf w ρ).card ≤ 2 ^ (2 * ρ + 2 * Codes.lamW w + 1)) ∧
  ∀ (k : ℕ) (ws ρs : Fin k → ℕ) (κs : Fin k → Codes.Code),
    (∀ i, 1 ≤ ρs i ∧ ρs i ≤ ws i ∧ κs i ∈ Codes.codesOf (ws i) (ρs i)) →
    ∑ i, (κs i).bits (ws i) ≤ 6 * ∑ i, ws i

/-- The problem of finding the polynomial that defines `𝔽_{ρ'}`: input the degree `d` (size `d`,
the claim being `2^{O(w)}` for `d ≤ 2w`), output the index `irrIdx d` (its coefficients). -/
abbrev irrProblem : Problem where
  Inp := ℕ
  Out := ℕ
  spec := Codes.irrIdx
  size := id

/-- The problem of deciding an evaluation check: input `w`, an operand `x ∈ {0,1}^w` and a code. -/
abbrev checkProblem : Problem where
  Inp := Σ w : ℕ, (Fin w → Bool) × Codes.Code
  Out := Bool
  spec e := decide (e.2.2.check e.1 e.2.1)
  size e := e.1 + e.2.2.summand.length + 1

/-- **enc:codes**, time claims. Tier **T** (stated, not to be proved in this model).

Paper: "The polynomials that define the `𝔽_{ρ'}` are found, and an evaluation check is decided,
in time `2^{O(w)}`."

Formal: the index of the first irreducible polynomial of degree `d ≥ 1` in time `2^{O(d)}` (here
`d = ρ' + λ_w ≤ 2w`), and the check of a valid code in time `2^{O(w)}`. -/
def EncCodesT (M : TimeModel) : Prop :=
  M.WithinExp irrProblem {d | 1 ≤ d} (fun d => (d : ℝ)) ∧
  M.WithinExp checkProblem {e | 1 ≤ e.1 ∧ e.2.2.Valid e.1} (fun e => (e.1 : ℝ))

/-- **enc:trunc-codes** (truncation and codes). Tier **M**.

Paper: "Let `S = Σ_t c_t Π_{e ∈ E_t} 1[x_e = x'_e]` be a sum as before lem:truncation, with
`‖S‖₁ ≤ 2^{H_1}` and at most `M` tests in every term, the test `e` of two words of width
`w_e ≥ 1`, and let `λ_e = ⌈log(2w_e)⌉` and `R = 2(H_1 + 4M + 4)`. (a) `|S - S_R| ≤ 1/16`, and every
product `Π_{e ∈ E_t} Δ_{ρ_e}(x_e, x'_e)` kept in `S_R` has absolute value at most `1` and a
denominator dividing `2^{Σ_e(ρ_e + λ_e)}`, which divides `2^{R + Σ_{e ∈ E_t} λ_e}`. (b) For a finite
set `E` of tests and `R' ≥ 0`, replacing every factor `Δ_{ρ_e}` of `Π_{e ∈ E} Δ_{ρ_e}` by the sum
over the codes of grade `ρ_e` (enc:codes) and multiplying out is exact. There are at most
`2^{3R' + Σ_{e ∈ E}(2λ_e + 1)}` tuples of grades `ρ_e ∈ [w_e]` with `Σ_e ρ_e ≤ R'` and a code of
grade `ρ_e` for every `e`; for each, the product of the code coefficients is `±2^{-ε}` with
`0 ≤ ε ≤ R' + Σ_e λ_e`, and the codes have at most `2R' + Σ_e(3λ_e + 1)` bits in all."

Formal: sums and truncations of batch 1 (`Truncation`); the kept products of a term are those of
`Truncation.EqTerm.trunc`; the finite set `E` is a list of tests (indexed by `Fin k`). -/
def EncTruncCodesM : Prop :=
  (∀ (H1 M : ℕ) (S : Truncation.EqSum), Truncation.norm1 S ≤ 2 ^ H1 →
    (∀ T ∈ S, T.tests.length ≤ M) →
    let R := 2 * (H1 + 4 * M + 4)
    |Truncation.value S - Truncation.trunc S R| ≤ 1 / 16 ∧
    ∀ T ∈ S, ∀ ρ ∈ (Fintype.piFinset fun i : Fin T.tests.length =>
        Finset.Icc 1 (T.tests.get i).b).filter (fun ρ => ∑ i, ρ i ≤ R),
      |∏ i, Truncation.delta (T.tests.get i) (ρ i)| ≤ 1 ∧
      (∏ i, Truncation.delta (T.tests.get i) (ρ i)).den ∣
        2 ^ (∑ i, (ρ i + Codes.lamW (T.tests.get i).b)) ∧
      ∑ i, (ρ i + Codes.lamW (T.tests.get i).b) ≤ R + ∑ i, Codes.lamW (T.tests.get i).b) ∧
  ∀ (k : ℕ) (E : Fin k → Truncation.EqTest) (R' : ℕ),
    (∀ ρ : Fin k → ℕ, (∀ i, 1 ≤ ρ i ∧ ρ i ≤ (E i).b) →
      ∏ i, Truncation.delta (E i) (ρ i) =
        ∑ κ ∈ Fintype.piFinset (fun i => Codes.codesOf (E i).b (ρ i)),
          ∏ i, (κ i).term (E i).b (E i).x (E i).x') ∧
    (∑ ρ ∈ (Fintype.piFinset fun i => Finset.Icc 1 (E i).b).filter (fun ρ => ∑ i, ρ i ≤ R'),
        (Fintype.piFinset (fun i => Codes.codesOf (E i).b (ρ i))).card ≤
      2 ^ (3 * R' + ∑ i, (2 * Codes.lamW (E i).b + 1))) ∧
    ∀ ρ ∈ (Fintype.piFinset fun i => Finset.Icc 1 (E i).b).filter (fun ρ => ∑ i, ρ i ≤ R'),
      ∀ κ ∈ Fintype.piFinset (fun i => Codes.codesOf (E i).b (ρ i)),
        (∃ ε : ℕ, ε ≤ R' + ∑ i, Codes.lamW (E i).b ∧
          (∏ i, (κ i).coef (E i).b = 1 / 2 ^ ε ∨ ∏ i, (κ i).coef (E i).b = -1 / 2 ^ ε)) ∧
        ∑ i, (κ i).bits (E i).b ≤ 2 * R' + ∑ i, (3 * Codes.lamW (E i).b + 1)

/-- **enc:centroids** (centroids). Tier **M**.

Paper: "Every subtree `S` has a centroid. If `c` is one, then the centroids of `S` are `c` and, if
a component `Y` of `T[S] - c` has mass `m(S)/2`, the neighbour of `c` in `Y`; there is at most one
such `Y`."

Formal: `T` a tree with positive masses (the other hypotheses of the paragraph, degree `≤ 3`,
priorities and pins, are not needed and are dropped). The components of `T[S] - c` are the sets
`comp T (S \ {c}) y`. -/
def EncCentroidsM : Prop :=
  ∀ (n : ℕ) (F : Frame n) (T : SimpleGraph (Fin n)), T.IsTree → (∀ v, 0 < F.mass v) →
    ∀ S, IsSubtree T S →
      (∃ c, IsCentroid F T S c) ∧
      ∀ c, IsCentroid F T S c →
        (∀ c', IsCentroid F T S c' ↔ c' = c ∨ ∃ y ∈ S.erase c,
          2 * F.massOf (comp T (S.erase c) y) = F.massOf S ∧
          c' ∈ comp T (S.erase c) y ∧ T.Adj c c') ∧
        ∀ y ∈ S.erase c, ∀ y' ∈ S.erase c,
          2 * F.massOf (comp T (S.erase c) y) = F.massOf S →
          2 * F.massOf (comp T (S.erase c) y') = F.massOf S →
          comp T (S.erase c) y = comp T (S.erase c) y'

/-- **enc:exposure** (i) (sizes). Tier **M**.

Paper: "There are at most `2M/B_e` exposed and at most `6M/B_e + 1` small pieces, every small
piece has mass at most `B_e`, there is one cut edge fewer than there are pieces and at most two
terminals per cut edge, and a compressed tree has fewer than twice as many vertices as its piece has
terminals. So `𝔛(T)` has `O((M/B_e + 1)(ℓ' + D))` bits if a vertex, a mass and a priority take at
most `ℓ'` bits."

Formal: inequalities multiplied by `B_e`; the bit count is `Cand.encLen ℓ' D` (an explicit
encoding with `ℓ'` bits per vertex, mass and priority), with an absolute constant `K` and
`ℓ' ≥ 1`. -/
def EncExposureI : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (F : Frame n) (T : SimpleGraph (Fin n)) (D Be ℓ' : ℕ), F.Hyp T D → 1 ≤ Be →
    1 ≤ ℓ' →
    let M := F.massOf Finset.univ
    let P := pieces F T Be
    Be * (P.filter (ExposedPiece F T Be)).card ≤ 2 * M ∧
    Be * (P.filter (SmallPiece F T Be)).card ≤ 6 * M + Be ∧
    (∀ Q ∈ P, SmallPiece F T Be Q → F.massOf Q ≤ Be) ∧
    (cutPairs F T Be).card + 1 = P.card ∧
    (terminals F T Be).card ≤ 2 * (cutPairs F T Be).card ∧
    (∀ Q ∈ P, (terminalsOf F T Be Q).Nonempty →
      (compVerts F T Be Q).card < 2 * (terminalsOf F T Be Q).card) ∧
    Be * (extData F T Be D).encLen ℓ' D ≤ K * (M + Be) * (ℓ' + D)

/-- **enc:exposure** (ii). Tier **M**.

Paper: "`𝔛(T)` passes (E1) and (E2), and it passes (E3) if no component of any `T_{>j}`,
`j ∈ [D]`, has status conflict at digit `j`." -/
def EncExposureII : Prop :=
  ∀ (n : ℕ) (F : Frame n) (T : SimpleGraph (Fin n)) (D Be : ℕ), F.Hyp T D → 1 ≤ Be →
    (extData F T Be D).E1 ∧ (extData F T Be D).E2 Be ∧
    ((∀ j ∈ Finset.Icc 1 D, ∀ v, status F (gcomp (Tgt F T j) v) j ≠ .conflict) →
      (extData F T Be D).E3 D)

/-- **enc:exposure** (iii) (realisation). Tier **M**.

Paper: "Let a candidate `𝔛` pass (E1) and (E2), and let a set `Π_h` be given for every host `h`
of `𝔛`, such that these sets partition `V(T)`, each `Π_h` is a subtree of mass the mass of `h` and
with least centroid `h`, `|Π_h| = 1` if `h` is exposed, and the edges of `T` between distinct sets
`Π_h` are the cut edges of `𝔛`, with their priorities, endpoints and endpoint hosts. Then the sets
`Π_h` are the pieces of the exposure of `T`, with the flags of `𝔛`, and `𝔛` agrees with `𝔛(T)`
except possibly in compressed trees and statuses."

Formal: cut edges of candidates are listed as `u < v` (the format of `extData`); "agrees except in
compressed trees and statuses" is `Cand.AgreeCore`. -/
def EncExposureIII : Prop :=
  ∀ (n : ℕ) (F : Frame n) (T : SimpleGraph (Fin n)) (D Be : ℕ), F.Hyp T D → 1 ≤ Be →
    ∀ (X : Cand n) (Ps : Fin n → Finset (Fin n)), X.E1 → X.E2 Be →
      (∀ v, ∃! h, h ∈ X.hosts ∧ v ∈ Ps h) →
      (∀ h ∈ X.hosts, IsSubtree T (Ps h) ∧ F.massOf (Ps h) = X.hmass h ∧ IsLC F T (Ps h) h ∧
        (X.exposed h = true → (Ps h).card = 1)) →
      X.cuts = cutsOfParts F T X.hosts Ps →
      (∀ h ∈ X.hosts, IsPiece F T Be (Ps h) ∧ (ExposedPiece F T Be (Ps h) ↔ X.exposed h = true)) ∧
      X.AgreeCore (extData F T Be D)

/-- **enc:exposure** (iv) (terminals). Tier **M**.

Paper: "For every cutoff `θ`, two terminals are joined in `T^{>θ}` exactly if they are joined in
`Ext(T)^{>θ}`." -/
def EncExposureIV : Prop :=
  ∀ (n : ℕ) (F : Frame n) (T : SimpleGraph (Fin n)) (D Be : ℕ), F.Hyp T D → 1 ≤ Be →
    ∀ (θ : Cutoff), ∀ t ∈ terminals F T Be, ∀ t' ∈ terminals F T Be,
      (above F T θ).Reachable t t' ↔ (extAbove F T Be θ).Reachable t t'

/-- **enc:exposure** (v) (names). Tier **M**.

Paper: "`ν_θ(x)` depends only on `comp_θ(x)` and is injective on the components of `T^{>θ}`. If `x`
lies in a piece `Π` and `Y` is its component in `T[Π]^{>θ}`, then `comp_θ(x) = Y` if `Y` has no
terminal, and otherwise the terminals of `comp_θ(x)` are those of the component of `Ext(T)^{>θ}`
containing any terminal of `Y`. So `ν_θ(x)` is computed from `T[Π]`, the terminals of `Π` and
`Ext(T)`."

Formal: the last sentence ("so … computed from") is a reading of the preceding ones and is not
stated separately. -/
def EncExposureV : Prop :=
  ∀ (n : ℕ) (F : Frame n) (T : SimpleGraph (Fin n)) (D Be : ℕ), F.Hyp T D → 1 ≤ Be →
    ∀ θ : Cutoff,
      (∀ x x', compTheta F T θ x = compTheta F T θ x' → nu F T Be θ x = nu F T Be θ x') ∧
      (∀ x x', nu F T Be θ x = nu F T Be θ x' → compTheta F T θ x = compTheta F T θ x') ∧
      ∀ P x, IsPiece F T Be P → x ∈ P →
        (comp (above F T θ) P x ∩ terminalsOf F T Be P = ∅ →
          compTheta F T θ x = comp (above F T θ) P x) ∧
        ∀ t ∈ comp (above F T θ) P x ∩ terminalsOf F T Be P,
          compTheta F T θ x ∩ terminals F T Be = gcomp (extAbove F T Be θ) t ∩ terminals F T Be

/-- **enc:exposure** (vi) (pins). Tier **M**.

Paper: "For `j ∈ [D]`, the components of `T_{>j}` are the components without terminal of the forests
`T[Π]_{>j}` and, for every component `𝒴` of `Ext(T)^{>(j,∞)}` containing a terminal, the union of
the components of the `T[Π]_{>j}` that contain terminals of `𝒴`, whose status at digit `j` is the
combination of the statuses of these terminals. Hence no component of any `T_{>j}` has status
conflict at digit `j` exactly if no component without terminal of any `T[Π]_{>j}` has this status,
and `𝔛(T)` passes (E3); and then the number of pairs `(j, Ŷ)` of `j ∈ [D]` and a component `Ŷ` of
`T_{>j}` of status none at digit `j` is `Σ_Π F_loc(Π) + F_ext(𝔛(T))`."

Formal: components as vertex sets (`gcomp`, `comp`); the status of a terminal is that of
`extData` (`termStatus`). -/
def EncExposureVI : Prop :=
  ∀ (n : ℕ) (F : Frame n) (T : SimpleGraph (Fin n)) (D Be : ℕ), F.Hyp T D → 1 ≤ Be →
    let P := pieces F T Be
    let unionOf : ℕ → Fin n → Finset (Fin n) := fun j t0 =>
      (gcomp (extAbove F T Be (.inf j)) t0 ∩ terminals F T Be).biUnion fun t =>
        comp (Tgt F T j) (pieceOf F T Be t) t
    (∀ j ∈ Finset.Icc 1 D,
      Finset.univ.image (gcomp (Tgt F T j)) =
        (P.biUnion fun Q => (Q.image (comp (Tgt F T j) Q)).filter fun Y =>
          Y ∩ terminalsOf F T Be Q = ∅) ∪ (terminals F T Be).image (unionOf j) ∧
      ∀ t0 ∈ terminals F T Be, status F (unionOf j t0) j =
        combine (gcomp (extAbove F T Be (.inf j)) t0 ∩ terminals F T Be)
          (fun t => termStatus F T Be t j)) ∧
    ((∀ j ∈ Finset.Icc 1 D, ∀ v, status F (gcomp (Tgt F T j) v) j ≠ .conflict) ↔
      (∀ j ∈ Finset.Icc 1 D, ∀ Q ∈ P, ∀ Y ∈ Q.image (comp (Tgt F T j) Q),
        Y ∩ terminalsOf F T Be Q = ∅ → status F Y j ≠ .conflict) ∧ (extData F T Be D).E3 D) ∧
    ((∀ j ∈ Finset.Icc 1 D, ∀ v, status F (gcomp (Tgt F T j) v) j ≠ .conflict) →
      ∑ j ∈ Finset.Icc 1 D, ((Finset.univ.image (gcomp (Tgt F T j))).filter fun Y =>
          status F Y j = .none).card =
        ∑ Q ∈ P, Floc F T Be D Q + (extData F T Be D).Fext D)

/-- **enc:assembly-fixed** (assembly). Tier **M**.

Paper: "Let `T` be an edge set of `Γ` and `𝔛` a candidate passing (E1) and (E2). There are assembly
data satisfying (A1)-(A4) exactly if `T` is a spanning tree of `Γ` and `𝔛` agrees with the exterior
data `𝔛(T)` in pieces, hosts, masses, flags and cut edges; and then they are unique: `a_v = 1`
exactly if `v` hosts a kept internal node, which is then `S_v`, and `S_v = {v}` if `a_v = 0`; so
`S_v = out_v` for every `v`; `out_v` is the piece of `v` if `v` is a host and has the kept parent
`S_p` otherwise, and then `ptr_v = (p, ⌊log₂ m(S_p)⌋)`. Moreover: (a) every kept internal node `S`
has the kept nodes `Fr(S)` as kept children, at most `4^{ℓ_0}` of them; internal nodes have depth
less than `log₂ B_e`, so the kept internal nodes lie on at most `𝔡 = ⌊log₂ B_e/ℓ_0⌋ + 1` depths;
(b) with `cnt_k` the number of `v` with `ptr_v = (·, k)`: `Σ_k cnt_k ≤ |V(Γ)|` and
`Σ_k 2^k cnt_k ≤ 4^{ℓ_0} 𝔡 m(Γ)`; (c) every vertex lies in `out_w` for at most `𝔡 + 1` vertices `w`
with `ptr_w ≠ none`; (d) if `ptr_v = (p, k)`, then `m(out_v) ≤ m(S_p)/2 < 2^k` and `p` is joined to
`v` by a path of `T[S_p]` of total mass less than `2^{k+1}`. For unit masses, `p` is then at
distance less than `2^{k+1}` from `v` in `Γ`, and for every `k` there are at most
`3 · 2^{2^{k+1}} |V(Γ)| = |V(Γ)| 2^{O(2^k)}` pairs of vertices at such a distance."

Formal: `T ≤ Γ`; "spanning tree" is `T.IsTree`; agreement in pieces is implied by agreement in
hosts, masses, flags and cut edges (`Cand.AgreeCore`, and (iii) of enc:exposure), so it is stated
as `AgreeCore`; the unique data are `Asm.canon`, and the description is stated too. The pieces,
kept nodes and frontiers are those of the exposure of `T` (`extData F T Be 0`; statuses are
irrelevant here). The sums over `k` run over `k ≤ B_e` (all pointers have `2^k ≤ B_e`).
"Depth less than `log₂ B_e`" is `2^d < B_e`.

Deviation (format of cut records): the hypothesis `∀ e ∈ X.cuts, e.u < e.v` lists every cut edge
of `𝔛` once, as `u < v`, which is the format of `extData` (and of the candidates enumerated in
Part F, `Batch7.PF.BoundedFmt`); the paper reads cut edges as unordered, and without this
hypothesis a reversed record would pass (A1)-(A4) but not `AgreeCore`. (A4) is stated as the
paper's bijection: the boundary edges of `out_v` in `T` are exactly the cut records with endpoint
host `v` (with the edge's priority), and every cut record with endpoint host `v` is such an edge
(the last conjunct of `Conds`). -/
def EncAssemblyFixedM : Prop :=
  ∀ (n : ℕ) (F : Frame n) (Γ T : SimpleGraph (Fin n)) (Be ℓ0 : ℕ) (X : Cand n),
    GammaHyp F Γ → 1 ≤ Be → 1 ≤ ℓ0 → T ≤ Γ → X.E1 → X.E2 Be →
    (∀ e ∈ X.cuts, e.u < e.v) →
    ((∃ A, Conds F T ℓ0 Be X A) ↔ T.IsTree ∧ X.AgreeCore (extData F T Be 0)) ∧
    (T.IsTree → X.AgreeCore (extData F T Be 0) →
      let A := canon F T ℓ0 Be
      let P := pieces F T Be
      (∀ A', Conds F T ℓ0 Be X A' ↔ A' = A) ∧
      (∀ v, A.out v = A.S v ∧
        ((∃ Q, IsHost F T Be Q v) → A.out v = pieceOf F T Be v) ∧
        ((¬ ∃ Q, IsHost F T Be Q v) → ∃ p k, A.ptr v = some (p, k) ∧
          KeptParent F T ℓ0 (pieceOf F T Be v) (A.out v) (A.S p) ∧ A.act p = true ∧
          k = Nat.log 2 (F.massOf (A.S p)))) ∧
      -- (a)
      (∀ Q ∈ P, ∀ Y, KeptInt F T ℓ0 Q Y →
        {Y' | Kept F T ℓ0 Q Y' ∧ KeptParent F T ℓ0 Q Y' Y} = Fr F T ℓ0 Y ∧
        (Fr F T ℓ0 Y).ncard ≤ 4 ^ ℓ0) ∧
      (∀ Q ∈ P, ∀ Y d, DecNode F T Q Y d → 2 ≤ Y.card → 2 ^ d < Be ∧ d / ℓ0 < dd ℓ0 Be) ∧
      -- (b)
      (∑ k ∈ Finset.range (Be + 1),
          (Finset.univ.filter fun v => ∃ p, A.ptr v = some (p, k)).card ≤ n) ∧
      (∑ k ∈ Finset.range (Be + 1),
          2 ^ k * (Finset.univ.filter fun v => ∃ p, A.ptr v = some (p, k)).card ≤
        4 ^ ℓ0 * dd ℓ0 Be * F.massOf Finset.univ) ∧
      -- (c)
      (∀ v, (Finset.univ.filter fun w => A.ptr w ≠ none ∧ v ∈ A.out w).card ≤ dd ℓ0 Be + 1) ∧
      -- (d)
      (∀ v p k, A.ptr v = some (p, k) →
        2 * F.massOf (A.out v) ≤ F.massOf (A.S p) ∧ F.massOf (A.S p) < 2 ^ (k + 1) ∧
        (∃ w : (restr T (A.S p)).Walk p v, w.IsPath ∧ ∑ z ∈ w.support.toFinset, F.mass z < 2 ^ (k + 1)) ∧
        ((∀ u, F.mass u = 1) → Γ.dist p v < 2 ^ (k + 1))) ∧
      ((∀ u, F.mass u = 1) → ∀ k : ℕ,
        ((Finset.univ : Finset (Fin n × Fin n)).filter fun e =>
          Γ.dist e.1 e.2 < 2 ^ (k + 1)).card ≤ 3 * 2 ^ (2 ^ (k + 1)) * n))

/-- **enc:counting** (counting lemma). Tier **M**.

Paper: "For every local system `ℒ`, outer data `o` and `A : {0,1}^U → ℤ`,
`Z(𝒬_o^A) = Σ_x A(y(x))` over the locally valid terms `x` with `o(x) = o`. More precisely, the map
`x ↦ (((cd_γ(M_γ(x)))_γ, y(x)), x)` is a bijection from these terms onto the pairs of an assignment
of the variables of `𝒬_o` and a term `x = (x_g)_{g ∈ [J]}` such that, for every block `g`, the
constraint of `g` counts `x_g` at that assignment. Every message variable lies in exactly two
scopes of `𝒬_o` and every `y_u` in exactly one. Consequently, if `𝒪` is a finite set of outer data
containing `o(x)` for every locally valid term `x`, then `Σ_{o ∈ 𝒪} Z(𝒬_o^A)` is the sum of
`A(y(x))` over all locally valid terms `x`."

Formal: the bijection is stated as its characterisation: a pair `(φ, x)` has every block counting
`x_g` exactly if `x` is locally valid, `o(x) = o` and `φ` is the assignment of `x`. The two-scope
claim is `YInst.TwoScopes` (which also says that the `y_u` are distinct). -/
def EncCountingM : Prop :=
  ∀ (nU : ℕ) (L : LocalSystem nU) (o : L.OuterData) (A : (Fin nU → Bool) → ℤ),
    YInst.ZAz (L.inst o) A =
      ∑ x ∈ Finset.univ.filter (fun x => L.Valid x ∧ L.outer x = o), A (L.out x) ∧
    (∀ (φ : Fin (Fintype.card (L.VarT o)) → Bool) (x : L.Term),
      (∀ g, L.Cnd o g φ (L.restrictB x g)) ↔ L.Valid x ∧ L.outer x = o ∧ φ = L.asg o x) ∧
    (L.inst o).TwoScopes ∧
    ∀ O : Finset L.OuterData, (∀ x, L.Valid x → L.outer x ∈ O) →
      ∑ o' ∈ O, YInst.ZAz (L.inst o') A = ∑ x ∈ Finset.univ.filter L.Valid, A (L.out x)

/-- **enc:determined** (determined fields), main part. Tier **M**.

Paper: "Let `ℒ` be a local system and `𝒱` a set of terms of `ℒ`, the locally valid terms that
satisfy a further global condition `P`. Let `ℒ^+` be a local system obtained from `ℒ` by adding
fields […]. Write its terms as pairs `(x, z)` and let `n(x)` be the number of `z` with `(x, z)`
locally valid in `ℒ^+`. Suppose: (soundness) every locally valid term `(x, z)` of `ℒ^+` has
`x ∈ 𝒱`; and (uniqueness) `n(x) = 1` for every `x ∈ 𝒱`. Then `(x, z) ↦ x` is a bijection from the
locally valid terms of `ℒ^+` onto `𝒱` that keeps the output. Under soundness alone, the sum of
`A(y(x, z))` over the locally valid terms of `ℒ^+` is `Σ_{x ∈ 𝒱} n(x) A(y(x))` for every
`A : {0,1}^U → ℤ`."

Formal: `ℒ^+` is `E.sys` for a field extension `E` (`Loc.FieldExt`); the bijection is stated as
injectivity on valid terms, image `𝒱`, and equality of outputs. -/
def EncDeterminedM : Prop :=
  ∀ (nU : ℕ) (L : LocalSystem nU) (E : FieldExt L) (P : L.Term → Prop),
    let V : L.Term → Prop := fun x => L.Valid x ∧ P x
    let sound : Prop := ∀ t, E.sys.Valid t → V (E.fst t)
    let uniq : Prop := ∀ x, V x → E.nExt x = 1
    (sound → uniq →
      (∀ t t', E.sys.Valid t → E.sys.Valid t' → E.fst t = E.fst t' → t = t') ∧
      (∀ x, V x ↔ ∃ t, E.sys.Valid t ∧ E.fst t = x) ∧
      ∀ t, E.sys.out t = L.out (E.fst t)) ∧
    (sound → ∀ A : (Fin nU → Bool) → ℤ,
      ∑ t ∈ Finset.univ.filter E.sys.Valid, A (E.sys.out t) =
        ∑ x ∈ Finset.univ.filter V, (E.nExt x : ℤ) * A (L.out x))

end Statements

namespace Loc

/-- The extension of `enc:determined` (a) by a computed field at the cell `δ_0`: fields `Z`
(one value at every other cell), the links of `ℒ` with unchanged payloads, new links `NL` from
`δ_0` with receivers `nrcv`, types `nty` and arbitrary payload maps `npay`; the check at `δ_0` is
`chk_{δ_0} ∧ [z_{δ_0} = h(x_{δ_0}, received payloads)]`, every other check is that of `ℒ` (not
reading the new links); additive quantities those of `ℒ` on the first component. -/
def computedExt {nU : ℕ} (L : LocalSystem nU) (δ0 : L.Cell) (Z : L.Cell → Type)
    [∀ δ, Fintype (Z δ)]
    (h : L.X δ0 → ({ψ // L.rcv ψ = δ0} → Option (List Bool)) → Z δ0)
    (NL : Type) [Fintype NL] (nrcv : NL → L.Cell) (hne : ∀ ν, nrcv ν ≠ δ0)
    (NT : Type) [Fintype NT] (nty : NL → L.Ty ⊕ NT)
    (npay : NL → L.X δ0 × Z δ0 → Option (List Bool)) : FieldExt L where
  Z := Z
  Link := L.Link ⊕ NL
  snd := Sum.elim L.snd fun _ => δ0
  rcv := Sum.elim L.rcv nrcv
  rcv_ne := by
    rintro (ψ | ν)
    · exact L.rcv_ne ψ
    · exact hne ν
  Ty := L.Ty ⊕ NT
  ty := Sum.elim (fun ψ => .inl (L.ty ψ)) nty
  pay ψ := match ψ with
    | .inl ψ => fun xz => L.pay ψ xz.1
    | .inr ν => fun xz => npay ν xz
  chk δ xz p := L.chk δ xz.1 (fun ψ => p ⟨.inl ψ.1, ψ.2⟩) &&
    (if hδ : δ = δ0 then by
      subst hδ
      exact decide (xz.2 = h xz.1 (fun ψ => p ⟨.inl ψ.1, ψ.2⟩))
    else true)
  k := L.k
  add δ xz := L.add δ xz.1

end Loc

section Statements2

open Loc Loc.LocalSystem

/-- **enc:determined** (a) (computed fields). Tier **M**.

Paper: "a computed field may be added freely: if `ℒ^+` adds a field at one cell `δ_0` only, with
`chk^+_{δ_0} = chk_{δ_0} ∧ [z_{δ_0} = h(x_{δ_0}, (p_ψ)_{ψ ∈ Ψ, rcv(ψ) = δ_0})]` for a function `h`,
keeps the links of `ℒ` with payloads `pay^+_ψ(x, z) = pay_ψ(x)`, adds links from `δ_0` with
arbitrary payload maps, and keeps every other check `chk_δ` (not reading the added links), then
soundness and uniqueness hold with `𝒱` the locally valid terms of `ℒ`; applied repeatedly, it allows
any finite sequence of computed fields […]."

Formal: `ℒ^+ = (computedExt …).sys`, with exactly one value of the field at every other cell.
Deviation: the sentence on finite sequences (composition of the bijections, step by step) is not
stated separately; each step is an instance of this statement. -/
def EncDeterminedComputedM : Prop :=
  ∀ (nU : ℕ) (L : LocalSystem nU) (δ0 : L.Cell) (Z : L.Cell → Type) [∀ δ, Fintype (Z δ)]
    (h : L.X δ0 → ({ψ // L.rcv ψ = δ0} → Option (List Bool)) → Z δ0)
    (NL : Type) [Fintype NL] (nrcv : NL → L.Cell) (hne : ∀ ν, nrcv ν ≠ δ0)
    (NT : Type) [Fintype NT] (nty : NL → L.Ty ⊕ NT)
    (npay : NL → L.X δ0 × Z δ0 → Option (List Bool)),
    (∀ δ, δ ≠ δ0 → Fintype.card (Z δ) = 1) →
    let E := computedExt L δ0 Z h NL nrcv hne NT nty npay
    (∀ t, E.sys.Valid t → L.Valid (E.fst t)) ∧ ∀ x, L.Valid x → E.nExt x = 1

/-- **enc:determined** (b) (unused fields). Tier **M**.

Paper: "a field that is not used must be set to a fixed value by a check: if, for some `δ`,
neither `chk^+_δ` nor any payload map of a link from `δ` depends on `z_δ`, then `|Z_δ|` divides
every `n(x)`, so uniqueness fails if `|Z_δ| ≥ 2` and `𝒱 ≠ ∅`." -/
def EncDeterminedUnusedM : Prop :=
  ∀ (nU : ℕ) (L : LocalSystem nU) (E : FieldExt L) (δ : L.Cell),
    (∀ x z z' p, E.chk δ (x, z) p = E.chk δ (x, z') p) →
    (∀ ψ, E.snd ψ = δ → ∀ x z z', E.pay ψ (x, z) = E.pay ψ (x, z')) →
    (∀ x, Fintype.card (E.Z δ) ∣ E.nExt x) ∧
    (2 ≤ Fintype.card (E.Z δ) → ∀ P : L.Term → Prop, (∃ x, L.Valid x ∧ P x) →
      ¬ ∀ x, L.Valid x ∧ P x → E.nExt x = 1)

/-- **enc:messages** (message variables). Tier **M**.

Paper: "Logarithms are to base 2. Let `γ` be a channel of a local system with `pot_γ` potential
links, and let a message domain of `γ` prescribe `cnt_γ` elements and total payload length
`len_γ`. If `cnt_γ = 0`, the domain has one element if `len_γ = 0` and none otherwise; if
`cnt_γ > pot_γ`, it is empty; in these cases `γ` has no message variables. If
`1 ≤ cnt_γ ≤ pot_γ`, the domain has exactly
`C(pot_γ, cnt_γ) 2^{len_γ} C(len_γ + cnt_γ - 1, cnt_γ - 1) ≤ C(pot_γ, cnt_γ) 2^{len_γ} C(len_γ + cnt_γ, cnt_γ)`
elements, hence `γ` has at most
`cnt_γ log(e pot_γ/cnt_γ) + len_γ + cnt_γ log(e(len_γ + cnt_γ)/cnt_γ) + 1` message variables. Let
`ϑ` be a type, let `pot_ϑ` be at least the number of links of type `ϑ` whose sender and receiver lie
in different blocks, and let outer data `o` with nonempty domains for all channels of type `ϑ`
prescribe `cnt_ϑ` elements in all and payloads of total length `len_ϑ` on these channels. If
`cnt_ϑ = 0`, the channels of type `ϑ` have no message variables; otherwise they have at most
`cnt_ϑ log(e pot_ϑ/cnt_ϑ) + len_ϑ + cnt_ϑ log(e(len_ϑ + cnt_ϑ)/cnt_ϑ) + J(J-1)` message variables in
all, and `J(J-1) ≤ J^2`."

Formal: the domain of one channel is `msgDomain P cnt len` for its set `P` of potential links
(stated for every finite set); the number of message variables is `⌈log₂ max{1, |𝔇|}⌉`
(`LocalSystem.nVar`). -/
def EncMessagesM : Prop :=
  (∀ (α : Type) [DecidableEq α] (P : Finset α) (cnt len : ℕ),
    let Dm := msgDomain P cnt len
    (cnt = 0 → Dm.card = if len = 0 then 1 else 0) ∧
    (P.card < cnt → Dm.card = 0) ∧
    (cnt = 0 ∨ P.card < cnt → Nat.clog 2 (max 1 Dm.card) = 0) ∧
    (1 ≤ cnt → cnt ≤ P.card →
      Dm.card = P.card.choose cnt * 2 ^ len * (len + cnt - 1).choose (cnt - 1) ∧
      Dm.card ≤ P.card.choose cnt * 2 ^ len * (len + cnt).choose cnt ∧
      (Nat.clog 2 (max 1 Dm.card) : ℝ) ≤
        cnt * Real.logb 2 (Real.exp 1 * P.card / cnt) + len +
          cnt * Real.logb 2 (Real.exp 1 * (len + cnt) / cnt) + 1)) ∧
  ∀ (nU : ℕ) (L : LocalSystem nU) (o : L.OuterData) (θ : L.Ty) (potθ : ℕ),
    (Finset.univ.filter fun ψ => L.ty ψ = θ ∧ L.blk (L.snd ψ) ≠ L.blk (L.rcv ψ)).card ≤ potθ →
    (∀ γ : L.Chan, γ.1.2.2 = θ → (L.domain o γ).Nonempty) →
    let chans := Finset.univ.filter fun γ : L.Chan => γ.1.2.2 = θ
    let cntθ := ∑ γ ∈ chans, o.cnt γ
    let lenθ := ∑ γ ∈ chans, o.len γ
    (cntθ = 0 → ∑ γ ∈ chans, L.nVar o γ = 0) ∧
    (1 ≤ cntθ → ((∑ γ ∈ chans, L.nVar o γ : ℕ) : ℝ) ≤
      cntθ * Real.logb 2 (Real.exp 1 * potθ / cntθ) + lenθ +
        cntθ * Real.logb 2 (Real.exp 1 * (lenθ + cntθ) / cntθ) + L.J * (L.J - 1)) ∧
    L.J * (L.J - 1) ≤ L.J ^ 2

end Statements2

end

end PaperII.Batch6
