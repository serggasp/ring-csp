/-
Paper II (`../paper/main.tex`, Appendix A Part F "the fixed-graph route", lines
6254-7042 of the working tree of 2026-12-29: F.1 fields, trees and the record identity; F.2 signed
sums; F.3 the instances; the proof of `enc:reduction-fixed`): draft statements of batch 7.

Statements only (`def … : Prop`) and the constructions they mention; no proofs. Tiers as in
`../../DESIGN.md` §2.4: **M** mathematics, **R** correctness of an explicit construction (never
existential). The shared objects of Appendix A (normal form `NF`, codes `Codes`, exposure `Expo`,
assembly `Asm`, local systems `Loc`) come from `Batch6.lean`; everything specific to Part F is
defined here (namespace `PF`, and `RedF` for the reduction).

| Label | Statements | Tier |
|---|---|---|
| enc:def-copy-fixed | constructions `PF.Γ`, `PF.Fields`, `PF.frame`, `PF.varpi`; `PF.EncCopyGraphM`, `PF.VarpiWellDefinedM` | M |
| enc:rem-reuse | not stated (a remark on Part G) | – |
| enc:def-kruskal | `PF.Tstar`, `PF.comps`, `PF.NamingFn`, `PF.IsNaming` | – |
| enc:kruskal | `PF.EncKruskalM` | M |
| enc:count | `PF.EncCountM` (hypothesis `lo ≤ n0^C` added 2026-12-29, new reviews required) | M |
| enc:record-fixed | `PF.EncRecordFixedM` (with `PF.recSum`) | M |
| enc:def-terms-fixed | `PF.IsFixedTerm`, `PF.ValidTerm`, `PF.caseOf`, `PF.sgn`, `PF.caseSum` | – |
| enc:rounding-fixed | `PF.EncRoundingFixedM`, `PF.EncParamsF2M` (parameter facts of F.2) | M |
| enc:def-blocks-fixed | `PF.Lsys` (a `Loc.LocalSystem`), `PF.outerSet`, `PF.Qo`; `PF.EncBlocksFixedM` | M |
| enc:tree-part | `PF.EncTreePartM` (fixed-graph form only) | M |
| enc:bijection-fixed | `PF.EncBijectionFixedM` | M |
| enc:payload-fixed | `PF.EncPayloadFixedM` | M |
| enc:parameters-fixed | `PF.EncParametersFixedM` | M |
| proof of enc:reduction-fixed | `RedF.decF`, `RedF.redF`; `RedF.ProofClassesM`, `RedF.EncReductionFixedExplicit : … FixedSpec B C (decF B C) (redF B C Nstar)` | M, R |

Running time (`β`, `(F2)`) is the T statement `Enc.EncReductionFixedT` of batch 5 and is not
restated.

Deviations (each docstring lists its own as well).
1. `N_*` is not explicit in the paper: the final statement reads "∃ N0, ∀ Nstar ≥ N0", and `redF`
   takes `Nstar` as a parameter (the small case `N < N_*` is the brute-force output `RedF.Ksmall`).
   The M lemmas assume `PF.PFHyp` (the hypotheses of `RedInput.Hyp` and `NF.Defined`) and not
   `N ≥ N_*`; their `O(·)` bounds are "∃ c > 0" with `+1` terms absorbing small inputs (DESIGN.md
   §2.2).
2. Part F is built directly on batch 6's normal form; the test pairs carry their destinations
   (`PF.tests`, same order as `NF.testPairs`), and the copy graph has explicit edge indices
   (copy edges, item edges, then `n-1` dummy edges joining consecutive anchors).
3. `J = max 1 ⌈N^{1/4}⌉` (the paper's `⌈N^{1/4}⌉` is positive for `N ≥ 1`).
4. Each vertex cell holds a single copy field (it receives at most one edge link).
5. Records, payloads and node words use explicit bit formats (`natBits`, `BW`, `recWord`, `payWord`,
   `nodeWord`); `b_max` is the bound given by these formats, not a maximum over instances.
6. The bound `subB` on the subtotals is part of the format of the outer data; candidates are
   normalised (`normC`: data outside hosts/terminals reset) with bounded masses and priorities; only
   these outer indices are enumerated, not every bit string of the format.
7. Descriptions are words that `decF` decodes classically (`RedF.Desc`, `codeD`); the reduction works
   on the canonical version `canonX x` of the input. If `n0 = 0` and `μ' = 0`, `redF` returns `K = 1`
   and no class (then `A = 0` and the target value is `0`).
8. The naming may depend on the field `𝔣`; the local system does not depend on `𝔣`, the case or
   `B`; only admissibility of outer indices depends on `B`.
9. Definitions not in batch 6, defined here: `PF.normC`, the bit formats of item 5, `PF.Cell`,
   `PF.blk`, `PF.Link`, `PF.Comp`, `PF.VChecks12`, `PF.VChecks567`, `PF.OuterIdx`, `PF.subTot`,
   `PF.Kept`.
-/
import PaperII.Spec.Batch6

namespace PaperII.Batch7

open RingCSPSpec PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

/-! ## §1 F.1: fields, trees and the record identity -/

namespace PF

/-- The three relations `<`, `=`, `>`. -/
inductive Rel where
  | lt
  | eq
  | gt
  deriving DecidableEq

instance : Fintype Rel := ⟨{.lt, .eq, .gt}, fun r => by cases r <;> simp⟩

/-- The relation of two integers. -/
def relOf (p q : ℤ) : Rel := if p < q then .lt else if p = q then .eq else .gt

variable (x : RedInput) (C : ℕ)

/-! ### The normal form as seen by Part F -/

/-- The number `n = 2 n0 + 1` of tasks of `𝓘_1`. -/
abbrev n : ℕ := NF.nT x

/-- The tie rank `ι` fixed for the later parts (`NF.tieRank`). -/
def ι : Fin (n x) → ℕ := NF.tieRank x

/-- `D_ι`. -/
abbrev Di : ℕ := NF.Diota x

/-- `D = D_val + D_ι`. -/
abbrev D : ℕ := NF.D x C

/-- The constraints of `𝓘_1` that are not comparisons, in order. -/
def cons1 : List (OrderConstraint (n x) ℚ) := (NF.I1 x).further

/-- Their number. -/
abbrev nc : ℕ := (cons1 x).length

/-- The number of elements of `U`. -/
abbrev k : ℕ := x.U.card

/-- The task of the `i`-th element of `U` (increasing order). -/
def uT (i : Fin (k x)) : Fin (n x) := NF.old x (x.uIso i).1

/-- `α_v = lo_v 2^{D_ι} + ι(v)`. -/
def α (v : Fin (n x)) : ℕ := NF.lo1 x v * 2 ^ Di x + ι x v

/-- `ω_v = hi_v 2^{D_ι} + ι(v)`. -/
def ω (v : Fin (n x)) : ℕ := NF.hi1 x v * 2 ^ Di x + ι x v

/-- The key `κ_v(a)` (`NF.key` with the fixed tie rank). -/
def κ (a : Fin (n x) → ℤ) (v : Fin (n x)) : ℕ := NF.key x (ι x) a v

/-- Digit `j ∈ [D]` (numbered `1, …, D` from the most significant) of a number below `2^D`. -/
def dig (q j : ℕ) : Bool := NF.digit (D x C) q j

/-- The first digit `j ∈ [D]` in which `q` and `q'` differ (`none` if there is none). -/
def firstDiff (q q' : ℕ) : Option ℕ :=
  (List.range' 1 (D x C)).find? fun j => dig x C q j != dig x C q' j

/-! ### Items -/

/-- The destination of a test pair: a constraint of `𝓘_1` that is not a comparison (by index), or
an element of `U` (by index). -/
abbrev Dest := Fin (nc x) ⊕ Fin (k x)

/-- The test pairs with their destinations, in the order of `NF.testPairs`: for every constraint
`c` that is not a comparison, the pairs `(x, x')` of distinct tasks of `S_c` with `ι(x) < ι(x')`;
then `(⊥, u)` for `u ∈ U` in increasing order. -/
def tests : List (Fin (n x) × Fin (n x) × Dest x) :=
  (List.finRange (nc x)).flatMap (fun c =>
    (((cons1 x).get c).scope ×ˢ ((cons1 x).get c).scope |>.filter fun p =>
      p.1 ≠ p.2 ∧ ι x p.1 < ι x p.2).toList.map fun p => (p.1, p.2, Sum.inl c)) ++
  List.ofFn fun i : Fin (k x) => (NF.bot x, uT x i, Sum.inr i)

/-- The arcs: every comparison `x < x'` or `x ≤ x'` of `𝓘_1`, read as `κ_x < κ_{x'}`. -/
def arcs : List (Fin (n x) × Fin (n x)) := (NF.cmp1 x).map fun c => (c.x, c.x')

/-- `m_1`: the number of comparisons of `𝓘_1`. -/
abbrev m1 : ℕ := (arcs x).length

/-- `r'`: the number of test pairs. -/
abbrev r' : ℕ := (tests x).length

/-- The items: the arcs, then the test pairs. -/
def items : List (Fin (n x) × Fin (n x)) := arcs x ++ (tests x).map fun t => (t.1, t.2.1)

/-- The number of items `m_1 + r'`. -/
abbrev nI : ℕ := (items x).length

lemma nI_eq : nI x = m1 x + r' x := by simp [nI, items, m1, r']

/-- Item `i` is an arc. -/
def IsArc (i : Fin (nI x)) : Prop := (i : ℕ) < m1 x

/-- The test pair of an item that is not an arc. -/
def testOf (i : Fin (nI x)) (h : ¬ IsArc x i) : Fin (r' x) :=
  ⟨i - m1 x, by
    have := i.2
    have := nI_eq x
    unfold IsArc at h
    omega⟩

/-- The item of a test pair. -/
def itemOfTest (t : Fin (r' x)) : Fin (nI x) :=
  ⟨m1 x + t, by have := nI_eq x; omega⟩

/-! ### The copy graph `Γ` (`enc:def-copy-fixed`)

Vertices `Fin (n + 2 nI)`: the anchor `v°` of task `v` is `v`; the port of item `i` at its first
end is `n + 2i`, at its second end `n + 2i + 1`. Edges `Fin M_1` with `M_1 = 3 nI + n - 1`: the copy
edge of port `n + p` (index `p < 2 nI`) joins it to its predecessor on the path of its task (the
anchor, then the ports of the task in increasing order); the item edge of item `i` (index
`2 nI + i`) joins its two ports; the dummy edge `3 nI + v` joins the anchors `v` and `v + 1`. The
edge index is the fixed identifier of the paper. -/

/-- `|V(Γ)| = n + 2 nI`. -/
abbrev nV : ℕ := n x + 2 * nI x

/-- `M_1 = |E(Γ)| = 3 nI + n - 1`. -/
abbrev M1 : ℕ := 3 * nI x + (n x - 1)

lemma nV_eq : nV x = n x + 2 * nI x := rfl

lemma M1_eq : M1 x = 3 * nI x + (n x - 1) := rfl

/-- The task of a vertex. -/
def task (y : Fin (nV x)) : Fin (n x) :=
  if h : (y : ℕ) < n x then ⟨y, h⟩
  else
    let i : Fin (nI x) := ⟨(y - n x) / 2, by have := y.2; have := nV_eq x; omega⟩
    if (y - n x) % 2 = 0 then ((items x).get i).1 else ((items x).get i).2

/-- The anchor `v°`. -/
def anchor (v : Fin (n x)) : Fin (nV x) := ⟨v, by have := v.2; have := nV_eq x; omega⟩

/-- The port of item `i` at its first end (`s = false`) or second end (`s = true`). -/
def port (i : Fin (nI x)) (s : Bool) : Fin (nV x) :=
  ⟨n x + 2 * i + (if s then 1 else 0), by have := i.2; have := nV_eq x; split <;> omega⟩

/-- The predecessor of a port on the path of its task: the previous port of the same task, or the
anchor. -/
def pred (y : Fin (nV x)) : Fin (nV x) :=
  let s := Finset.univ.filter fun y' : Fin (nV x) => n x ≤ y' ∧ y' < y ∧ task x y' = task x y
  if h : s.Nonempty then s.max' h else anchor x (task x y)

/-- The kinds of edges. -/
inductive EKind where
  | copy
  | item (i : ℕ)
  | dummy

/-- The kind of an edge. -/
def kind (e : Fin (M1 x)) : EKind :=
  if (e : ℕ) < 2 * nI x then .copy
  else if (e : ℕ) < 3 * nI x then .item (e - 2 * nI x) else .dummy

/-- The item of an item edge. -/
def itemOf (e : Fin (M1 x)) (h : 2 * nI x ≤ e ∧ (e : ℕ) < 3 * nI x) : Fin (nI x) :=
  ⟨e - 2 * nI x, by omega⟩

/-- The two ends of an edge; the first is the *designated end* for item and dummy edges (the port
of the first end of the item; the anchor that comes first on the dummy path). -/
def ends (e : Fin (M1 x)) : Fin (nV x) × Fin (nV x) :=
  if h : (e : ℕ) < 2 * nI x then
    (pred x ⟨n x + e, by have := nV_eq x; omega⟩, ⟨n x + e, by have := nV_eq x; omega⟩)
  else if h' : (e : ℕ) < 3 * nI x then
    (port x (itemOf x e ⟨by omega, h'⟩) false, port x (itemOf x e ⟨by omega, h'⟩) true)
  else
    (⟨e - 3 * nI x, by have := e.2; have := nV_eq x; have := M1_eq x; omega⟩,
      ⟨e - 3 * nI x + 1, by have := e.2; have := nV_eq x; have := M1_eq x; omega⟩)

/-- Copy edges. -/
def IsCopy (e : Fin (M1 x)) : Prop := (e : ℕ) < 2 * nI x

/-- The edges of an edge set, as a simple graph on the vertices of `Γ`. -/
def gr (T : Finset (Fin (M1 x))) : SimpleGraph (Fin (nV x)) :=
  SimpleGraph.fromRel fun u v => ∃ e ∈ T, ends x e = (u, v)

/-- The copy graph `Γ`. -/
def Γ : SimpleGraph (Fin (nV x)) := gr x Finset.univ

/-- The copy edges. -/
def copyEdges : Finset (Fin (M1 x)) := Finset.univ.filter (IsCopy x)

/-- The edge with the given ends, if any (unordered). -/
def eid (z : Sym2 (Fin (nV x))) : Option (Fin (M1 x)) :=
  if h : ∃ e, s((ends x e).1, (ends x e).2) = z then some h.choose else none

/-- The edges at a vertex, in increasing order of their indices (the fixed order at a vertex). -/
def edgesAt (y : Fin (nV x)) : List (Fin (M1 x)) :=
  (List.finRange (M1 x)).filter fun e => (ends x e).1 = y ∨ (ends x e).2 = y

/-- The other end of an edge at `y`. -/
def other (e : Fin (M1 x)) (y : Fin (nV x)) : Fin (nV x) :=
  if (ends x e).1 = y then (ends x e).2 else (ends x e).1

/-! ### Fields, weights, priorities, pins -/

/-- First-difference fields `𝔣` (`enc:def-copy-fixed`): for every item a digit `j_ε ∈ [D]`
(stored as `Fin D`, digit `j + 1`) and a bit `b_ε`; for every task two bound records in
`[D] ∪ {eq}` (`none` is `eq`). -/
structure Fields where
  /-- Digits `j_ε` (digit number `j + 1`). -/
  j : Fin (nI x) → Fin (D x C)
  /-- Bits `b_ε`. -/
  b : Fin (nI x) → Bool
  /-- `bd_v^-`. -/
  bdm : Fin (n x) → Option (Fin (D x C))
  /-- `bd_v^+`. -/
  bdp : Fin (n x) → Option (Fin (D x C))

instance : Fintype (Fields x C) :=
  Fintype.ofEquiv ((Fin (nI x) → Fin (D x C)) × (Fin (nI x) → Bool) ×
      (Fin (n x) → Option (Fin (D x C))) × (Fin (n x) → Option (Fin (D x C))))
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun f => (f.j, f.b, f.bdm, f.bdp)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {x C}

/-- The digit number `j + 1 ∈ [D]` of `j : Fin D`. -/
def dn (j : Fin (D x C)) : ℕ := j + 1

variable (𝔣 : Fields x C)

/-- The bound records are allowed: `bd_v^- = j` only if `α_v` has bit `0` at `j`, and `bd_v^+ = j`
only if `ω_v` has bit `1` at `j`. (The fields of the paper are the allowed ones.) -/
def Fields.Allowed : Prop :=
  ∀ v, (∀ j, 𝔣.bdm v = some j → dig x C (α x v) (dn j) = false) ∧
    (∀ j, 𝔣.bdp v = some j → dig x C (ω x v) (dn j) = true)

/-- The direction checks: `b_ε = 0` for every arc `ε`. -/
def Fields.Dir : Prop := ∀ i, IsArc x i → 𝔣.b i = false

/-- The weight of an edge: `D + 1` on copy edges, `j_ε` on the item edge of `ε`, `0` on dummy
edges. -/
def weight (e : Fin (M1 x)) : ℕ :=
  if h : (e : ℕ) < 2 * nI x then D x C + 1
  else if h' : (e : ℕ) < 3 * nI x then dn (𝔣.j (itemOf x e ⟨by omega, h'⟩)) else 0

/-- The priority of an edge: weight, then the index (lexicographic), as an `Expo.Prio`. -/
def prio (e : Fin (M1 x)) : Expo.Prio := toLex (weight 𝔣 e, (e : ℕ))

/-- The priority of an edge as a number (`weight · M_1 + index`; the same order). -/
def prioN (e : Fin (M1 x)) : ℕ := weight 𝔣 e * M1 x + e

/-- The pins at a vertex (digit numbers in `[D]`): `(j_ε, b_ε)` at the port of the first end of
`ε`, `(j_ε, 1 - b_ε)` at the port of its second end; at the anchor `v°` the pairs
`(i, bit of α_v at i)` for `i < bd_v^-` (all `i ∈ [D]` if `bd_v^- = eq`) and `(bd_v^-, 1)`, likewise
`(i, bit of ω_v at i)` for `i < bd_v^+` and `(bd_v^+, 0)`, and `(i, bit of ι(v) at i)` for the tie
digits `i > D_val` (the tie digits of every key of `v`). -/
def pins (y : Fin (nV x)) : Finset (ℕ × Bool) :=
  if h : (y : ℕ) < n x then
    let v : Fin (n x) := ⟨y, h⟩
    let lim : Option (Fin (D x C)) → ℕ := fun o => o.elim (D x C + 1) dn
    ((Finset.Icc 1 (D x C)).filter (· < lim (𝔣.bdm v))).image (fun i => (i, dig x C (α x v) i)) ∪
    ((𝔣.bdm v).elim ∅ fun j => {(dn j, true)}) ∪
    ((Finset.Icc 1 (D x C)).filter (· < lim (𝔣.bdp v))).image (fun i => (i, dig x C (ω x v) i)) ∪
    ((𝔣.bdp v).elim ∅ fun j => {(dn j, false)}) ∪
    ((Finset.Icc (NF.Dval x C + 1) (D x C)).image fun i => (i, dig x C (ι x v) i))
  else
    let i : Fin (nI x) := ⟨(y - n x) / 2, by have := y.2; have := nV_eq x; omega⟩
    {(dn (𝔣.j i), if (y - n x) % 2 = 0 then 𝔣.b i else !𝔣.b i)}

/-- The exposure frame of `Γ` for the fields `𝔣`: unit masses, the priorities and the pins. -/
def frame : Expo.Frame (nV x) where
  mass _ := 1
  prio z := ((eid x z).map (prio 𝔣)).getD (toLex (0, 0))
  pins := pins 𝔣

/-- An assignment `a` of `𝓘_1` *extends* `𝔣`: for every item `ε = (x, x')`, `j_ε` is the first
digit in which `κ_x(a)` and `κ_{x'}(a)` differ and `κ_x(a)` has bit `b_ε` there; for every task
`α_v ≤ κ_v(a) ≤ ω_v`, `bd_v^-` the first digit in which `α_v` and `κ_v(a)` differ (`eq` if equal),
and `bd_v^+` likewise for `ω_v`. -/
def Extends (a : Fin (n x) → ℤ) : Prop :=
  (∀ i : Fin (nI x), firstDiff x C (κ x a ((items x).get i).1) (κ x a ((items x).get i).2) =
      some (dn (𝔣.j i)) ∧ dig x C (κ x a ((items x).get i).1) (dn (𝔣.j i)) = 𝔣.b i) ∧
  ∀ v, α x v ≤ κ x a v ∧ κ x a v ≤ ω x v ∧
    firstDiff x C (α x v) (κ x a v) = (𝔣.bdm v).map dn ∧
    firstDiff x C (ω x v) (κ x a v) = (𝔣.bdp v).map dn

/-- The relation `oc_ε` of an item: `=` if `j_ε > D_val`, otherwise `<` if `b_ε = 0` and `>` if
`b_ε = 1`. -/
def oc (i : Fin (nI x)) : Rel :=
  if NF.Dval x C < dn (𝔣.j i) then .eq else if 𝔣.b i = false then .lt else .gt

/-- `a_U(𝔣) ∈ {0,1}^U`: `1` at `u` exactly if the test pair `(⊥, u)` has the relation `<`. -/
def aU (i : Fin (k x)) : Bool :=
  decide (oc 𝔣 (itemOfTest x ⟨(tests x).length - k x + i, by
    simp only [r', tests, List.length_append, List.length_ofFn]; omega⟩) = .lt)

/-- The test pairs of the constraint `c` (by index in `tests`). -/
def testsOfCon (c : Fin (nc x)) : Finset (Fin (r' x)) :=
  Finset.univ.filter fun t => ((tests x).get t).2.2 = Sum.inl c

/-- `ϖ_c` for given relations of the test pairs of `c`: `f_c(b)` for a `b ∈ Dom(S_c)` such that
`b(x)`, `b(x')` stand in the relation of `(x, x')` for every test pair of `c`, and `0` if there is
no such `b`. -/
def varpiRel (c : Fin (nc x)) (rel : Fin (r' x) → Rel) : ℚ :=
  let cc := (cons1 x).get c
  if h : ∃ bb ∈ scopeBox cc.scope (NF.lo1 x) (NF.hi1 x), ∀ t ∈ testsOfCon c,
      ∀ (h1 : ((tests x).get t).1 ∈ cc.scope) (h2 : ((tests x).get t).2.1 ∈ cc.scope),
        relOf (bb ⟨_, h1⟩) (bb ⟨_, h2⟩) = rel t
  then cc.f h.choose else 0

/-- `ϖ_c(𝔣)`. -/
def varpiC (c : Fin (nc x)) : ℚ := varpiRel c fun t => oc 𝔣 (itemOfTest x t)

/-- `ϖ(𝔣) = Π_c ϖ_c(𝔣)`. -/
def varpi : ℚ := ∏ c : Fin (nc x), varpiC 𝔣 c

/-! ### Kruskal tree, free components, naming (`enc:def-kruskal`) -/

variable (x) in
/-- Spanning trees of `Γ` containing every copy edge (as edge sets). -/
def STC : Finset (Finset (Fin (M1 x))) :=
  Finset.univ.filter fun T => copyEdges x ⊆ T ∧ (gr x T).IsTree ∧ T.card + 1 = nV x

/-- `T_{>j}`: the edges of `T` of weight greater than `j`. -/
def gt (T : Finset (Fin (M1 x))) (j : ℕ) : Finset (Fin (M1 x)) := T.filter fun e => j < weight 𝔣 e

/-- The components (vertex sets) of the spanning subgraph of `Γ` formed by an edge set. -/
def comps (S : Finset (Fin (M1 x))) : Finset (Finset (Fin (nV x))) :=
  Finset.univ.image (Expo.gcomp (gr x S))

/-- `(𝔣, T)` is pin-consistent: no component of any `T_{>j}`, `j ∈ [D]`, contains two pins at
digit `j` with different bits. -/
def PinCons (T : Finset (Fin (M1 x))) : Prop :=
  ∀ j ∈ Finset.Icc 1 (D x C), ∀ X ∈ comps (gt 𝔣 T j),
    Expo.status (frame 𝔣) X j ≠ Expo.Status.conflict

/-- `F(𝔣, T)`: the number of pairs `(j, X)`, `j ∈ [D]`, `X` a component of `T_{>j}` without pin at
digit `j`. -/
def Fcount (T : Finset (Fin (M1 x))) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (D x C), ((comps (gt 𝔣 T j)).filter fun X =>
    Expo.status (frame 𝔣) X j = Expo.Status.none).card

/-- The edges in decreasing priority. -/
def sortedDesc : List (Fin (M1 x)) :=
  (List.finRange (M1 x)).mergeSort fun e e' => decide (prioN 𝔣 e' ≤ prioN 𝔣 e)

/-- **The Kruskal tree `T*`**: take the edges in decreasing priority and keep each one that joins
two components of the edges kept before it. -/
def Tstar : Finset (Fin (M1 x)) :=
  (sortedDesc 𝔣).foldl (fun kept e =>
    if (gr x kept).Reachable (ends x e).1 (ends x e).2 then kept else insert e kept) ∅

/-- `T^{>e}`: the edges of `T` of priority above that of `e`. -/
def above (T : Finset (Fin (M1 x))) (e : Fin (M1 x)) : Finset (Fin (M1 x)) :=
  T.filter fun e' => prioN 𝔣 e < prioN 𝔣 e'

variable (x C) in
/-- A naming candidate of width `w` (it may depend on the fields, as the priorities do). -/
abbrev NamingFn (w : ℕ) := Fields x C → Finset (Fin (M1 x)) → Fin (M1 x) → Fin (nV x) → Fin w → Bool

/-- A *naming* of width `w`: for every spanning tree `T` containing the copy edges, every edge `e`
and every vertex `y`, the word `ν_{T,e}(y)` depends only on the component of `y` in `T^{>e}` and is
injective on these components. -/
def IsNaming {w : ℕ} (ν : NamingFn x C w) : Prop :=
  ∀ T ∈ STC x, ∀ e y y', ν 𝔣 T e y = ν 𝔣 T e y' ↔ (gr x (above 𝔣 T e)).Reachable y y'

/-- The tree test of an edge `e = y y'` (for `e ∉ T`): `ν_{T,e}(y) = ν_{T,e}(y')`. -/
def TreeTest {w : ℕ} (ν : NamingFn x C w) (T : Finset (Fin (M1 x))) (e : Fin (M1 x)) : Prop :=
  ν 𝔣 T e (ends x e).1 = ν 𝔣 T e (ends x e).2

variable (x) in
/-- `w_ν = ⌈log₂(|V(Γ)| + 1)⌉`. -/
def wν : ℕ := Nat.clog 2 (nV x + 1)

variable (x C) in
/-- `Φ = (2D)^{m_1 + r'} (D+1)^{2n}`. -/
def Φ : ℕ := (2 * D x C) ^ nI x * (D x C + 1) ^ (2 * n x)

/-- The common hypotheses of Part F: the data of `enc:reduction-fixed` for `B, C`, and the normal
form defined. (The paper also assumes `N ≥ N_*`; the statements below do not need it.) -/
def PFHyp (B C : ℕ) (x : RedInput) : Prop := x.Hyp B C ∧ NF.Defined x

variable (x) in
/-- The restriction `a|_U` of an assignment of `𝓘_1`, read as bits. -/
def restrU (a : Fin (n x) → ℤ) : Fin (k x) → Bool := fun i => decide (a (uT x i) = 1)

variable (x) in
/-- The product of the constraints of `𝓘_1` that are not comparisons. -/
def wcons (a : Fin (n x) → ℤ) : ℚ := ((cons1 x).map fun c => c.f fun y => a y).prod

/-! ### Statements of F.1 -/

/-- **The claims of `enc:def-copy-fixed`** (text of the definition). Tier **M**. `Γ` is connected,
has maximum degree `3`, no loop and no two edges with the same ends (so the edge indices are the
edges of the simple graph `Γ`), `|V(Γ)| = n + 2(m_1 + r')` and `M_1 = 3(m_1 + r') + n - 1`
(definitions), and there are at most `Φ` fields. -/
def EncCopyGraphM : Prop :=
  ∀ (x : RedInput) (C : ℕ), (Γ x).Connected ∧
    (∀ y, (Finset.univ.filter ((Γ x).Adj y)).card ≤ 3) ∧
    (∀ e, (ends x e).1 ≠ (ends x e).2) ∧
    Function.Injective (fun e => s((ends x e).1, (ends x e).2)) ∧
    nV x = n x + 2 * (m1 x + r' x) ∧ M1 x = 3 * (m1 x + r' x) + n x - 1 ∧
    (Finset.univ.filter fun 𝔣 : Fields x C => 𝔣.Allowed).card ≤ Φ x C

/-- **`ϖ_c(𝔣)` is well defined** (text after `enc:def-copy-fixed`). Tier **M**. All `b ∈ Dom(S_c)`
realising the relations of the test pairs of `c` give the same value `f_c(b)`; so `varpiRel`, which
picks one, is the paper's `ϖ_c`. -/
def VarpiWellDefinedM : Prop :=
  ∀ x : RedInput, NF.Defined x → ∀ (c : Fin (nc x)) (rel : Fin (r' x) → Rel),
    ∀ bb ∈ scopeBox ((cons1 x).get c).scope (NF.lo1 x) (NF.hi1 x),
    ∀ bb' ∈ scopeBox ((cons1 x).get c).scope (NF.lo1 x) (NF.hi1 x),
    (∀ t ∈ testsOfCon (x := x) c, ∀ (h1 : ((tests x).get t).1 ∈ ((cons1 x).get c).scope)
        (h2 : ((tests x).get t).2.1 ∈ ((cons1 x).get c).scope),
        relOf (bb ⟨_, h1⟩) (bb ⟨_, h2⟩) = rel t ∧ relOf (bb' ⟨_, h1⟩) (bb' ⟨_, h2⟩) = rel t) →
    ((cons1 x).get c).f bb = ((cons1 x).get c).f bb'

/-- **enc:kruskal** (Kruskal tree). Tier **M**. For all fields and every naming: `T*` is a spanning
tree of `Γ` containing the copy edges; a spanning tree `T` containing the copy edges passes all its
tree tests exactly if `T = T*`; and for every `j` the components of `T*_{>j}` are those of `Γ_{>j}`
(same reachability). (`T* ∈ STC` contains "`T*` contains the copy edges".) -/
def EncKruskalM : Prop :=
  ∀ (x : RedInput) (C : ℕ) (𝔣 : Fields x C) (w : ℕ) (ν : NamingFn x C w), IsNaming 𝔣 ν →
    Tstar 𝔣 ∈ STC x ∧
    (∀ T ∈ STC x, (∀ e ∉ T, TreeTest 𝔣 ν T e) ↔ T = Tstar 𝔣) ∧
    ∀ (j : ℕ) (y y' : Fin (nV x)),
      (gr x (gt 𝔣 (Tstar 𝔣) j)).Reachable y y' ↔ (gr x (gt 𝔣 Finset.univ j)).Reachable y y'

/-- **enc:count** (count of extensions). Tier **M**. For all (allowed) fields `𝔣`: the number of
assignments of `𝓘_1` extending `𝔣` is `2^{F(𝔣,T*)}` if `(𝔣, T*)` is pin-consistent and `0`
otherwise; every assignment extending `𝔣` has the product `ϖ(𝔣)` of the constraints that are not
comparisons and `a|_U = a_U(𝔣)`, and satisfies every comparison of `𝓘_1` if `𝔣` passes the
direction checks.

Hypothesis `∀ u, lo u ≤ n0^C` (fix of 2026-12-29, needs new reviews): the paper's thm:tandon has
domains in `{0, …, n0^C}`, while `RedInput.Hyp` (frozen, batch 5) bounds only `hi u ≤ n0^C`. Without
it the statement is false: a variable with the empty domain `{lo, …, hi}`, `lo > n0^C`, has no
assignment, yet allowed pin-consistent fields exist (proved in `Proofs/Enc7Count.lean`,
`Count.encCountOld_false`, for the earlier statement). The hypothesis is not needed by
`EncRecordFixedM` (an empty domain makes both sides `0`) nor by `RedF.EncReductionFixedExplicit`
(`lo > n0^C ≥ hi` is an empty domain, which `redF` sends to the branch with no class). -/
def EncCountM : Prop :=
  ∀ (B C : ℕ) (x : RedInput), PFHyp B C x → (∀ u, x.I0.lo u ≤ x.I0.n0 ^ C) →
    ∀ 𝔣 : Fields x C, 𝔣.Allowed →
    ((NF.I1 x).assignments.filter (Extends 𝔣)).card =
      (if PinCons 𝔣 (Tstar 𝔣) then 2 ^ Fcount 𝔣 (Tstar 𝔣) else 0) ∧
    ∀ a ∈ (NF.I1 x).assignments, Extends 𝔣 a →
      wcons x a = varpi 𝔣 ∧ restrU x a = aU 𝔣 ∧ (𝔣.Dir → ∀ c ∈ NF.cmp1 x, c.holds a)

variable (x) in
/-- The right side of the record identity: `Σ_𝔣 Σ_T 1[T = T*] 1[(𝔣,T) pin-consistent] 2^{F(𝔣,T)}
ϖ(𝔣) A(a_U(𝔣))` over the (allowed) fields passing the direction checks and the spanning trees
containing the copy edges. -/
def recSum (A : (Fin (k x) → Bool) → ℤ) : ℚ :=
  ∑ 𝔣 ∈ Finset.univ.filter (fun 𝔣 : Fields x C => 𝔣.Allowed ∧ 𝔣.Dir), ∑ T ∈ STC x,
    (if T = Tstar 𝔣 then 1 else 0) * (if PinCons 𝔣 T then 1 else 0) * 2 ^ Fcount 𝔣 T *
      varpi 𝔣 * (A (aU 𝔣) : ℚ)

/-- **enc:record-fixed** (record identity of a copy graph). Tier **M**. For every
`A : {0,1}^U → ℤ`, the sum of `wt_A(a) = A(a|_U) Π_c f_c(a|_{S_c})` over the assignments of `𝓘_1`
(which have `α_v ≤ κ_v(a) ≤ ω_v`) satisfying every arc item is `recSum A`; and for the items and
intervals of Part F (`A` with values in `ℕ`) it is `Z_A(𝓘_0)`. -/
def EncRecordFixedM : Prop :=
  ∀ (B C : ℕ) (x : RedInput), PFHyp B C x →
    (∀ A : (Fin (k x) → Bool) → ℤ,
      ∑ a ∈ (NF.I1 x).assignments.filter (fun a => ∀ p ∈ arcs x, κ x a p.1 < κ x a p.2),
        (A (restrU x a) : ℚ) * wcons x a = recSum (C := C) x A) ∧
    ∀ A : (Fin (k x) → Bool) → ℕ, recSum (C := C) x (fun b => (A b : ℤ)) = x.ZA A

/-! ## §2 F.2: signed sums -/

variable (x) in
/-- `λ_ν = ⌈log₂(2 w_ν)⌉`. -/
def lν : ℕ := Codes.lamW (wν x)

variable (x C) in
/-- `H_0 = ⌈log Φ⌉ + ⌈|V(Γ)| log 3⌉`. -/
def H0 : ℕ := Nat.clog 2 (Φ x C) + ⌈(nV x : ℝ) * Real.logb 2 3⌉₊

variable (x C) in
/-- `H' = H_0 + μ'`. -/
def H' : ℕ := H0 x C + x.μ'

variable (x C) in
/-- `R_1 = 2(H' + 4M_1 + 4)`. -/
def R1 : ℕ := 2 * (H' x C + 4 * M1 x + 4)

variable (x C) in
/-- `E_1 = R_1 + M_1 λ_ν`. -/
def E1 : ℕ := R1 x C + M1 x * lν x

variable (x C) in
/-- `K = H' + 3R_1 + M_1(2λ_ν + 1)`. -/
def Kf : ℕ := H' x C + 3 * R1 x C + M1 x * (2 * lν x + 1)

variable (x) in
/-- `S_F(A) = Σ_{𝔣,T} 1[T = T*] 1[pin-consistent] 1[F(𝔣,T) = F] ϖ(𝔣) A(a_U(𝔣))`. -/
def SF (F : ℕ) (A : (Fin (k x) → Bool) → ℕ) : ℚ :=
  ∑ 𝔣 ∈ Finset.univ.filter (fun 𝔣 : Fields x C => 𝔣.Allowed ∧ 𝔣.Dir), ∑ T ∈ STC x,
    (if T = Tstar 𝔣 then 1 else 0) * (if PinCons 𝔣 T then 1 else 0) *
      (if Fcount 𝔣 T = F then 1 else 0) * varpi 𝔣 * (A (aU 𝔣) : ℚ)

/-- The codes of width `w` (`enc:def-codes`), of every grade `ρ ∈ [w]`. -/
def codeSet (w : ℕ) : Finset Codes.Code := (Finset.Icc 1 w).biUnion (Codes.codesOf w)

variable (x) in
/-- Codes of width `w_ν`. -/
structure CodeT where
  /-- The code. -/
  val : Codes.Code
  /-- It is a code of width `w_ν`. -/
  mem : val ∈ codeSet (wν x)

instance : Fintype (CodeT x) :=
  Fintype.ofEquiv {c : Codes.Code // c ∈ codeSet (wν x)}
    ⟨fun c => ⟨c.1, c.2⟩, fun c => ⟨c.1, c.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : DecidableEq (CodeT x) := fun a b =>
  decidable_of_iff (a.val = b.val) (by cases a; cases b; simp)


/-- The binary exponent of the denominator of a code: `ρ' + λ_w` if `ρ' < w`, else `0`. -/
def cexp (w : ℕ) (c : Codes.Code) : ℕ := if c.rho' < w then c.rho' + Codes.lamW w else 0

variable (x C) in
/-- The codes of a fixed term: one code of width `w_ν` for every edge outside `T`. -/
abbrev CodesFor (T : Finset (Fin (M1 x))) := {e // e ∉ T} → CodeT x

/-- `(𝔣, T, (c_e)_e)` is a *fixed term* of class `F` (`enc:def-terms-fixed`): `𝔣` (allowed) passes
the direction checks, `T` is a spanning tree containing the copy edges, `(𝔣, T)` is
pin-consistent with `F(𝔣, T) = F`, and the codes have total grade at most `R_1` (cap (K1)). -/
def IsFixedTerm (F : ℕ) (T : Finset (Fin (M1 x))) (cs : CodesFor x T) : Prop :=
  𝔣.Allowed ∧ 𝔣.Dir ∧ T ∈ STC x ∧ PinCons 𝔣 T ∧ Fcount 𝔣 T = F ∧
    ∑ e, (cs e).1.ρ ≤ R1 x C

/-- A fixed term is *valid* for a naming `ν` of width `w_ν`: `ϖ(𝔣) = 1` and every evaluation check
holds (both checks of the code `c_e` of every edge `e = y y'` outside `T`, at the operands
`ν_{T,e}(y)` and `ν_{T,e}(y')`). -/
def ValidTerm (ν : NamingFn x C (wν x)) (T : Finset (Fin (M1 x))) (cs : CodesFor x T) : Prop :=
  varpi 𝔣 = 1 ∧ ∀ e (h : e ∉ T), (cs ⟨e, h⟩).1.check (wν x) (ν 𝔣 T e (ends x e).1) ∧
    (cs ⟨e, h⟩).1.check (wν x) (ν 𝔣 T e (ends x e).2)

/-- The case `(σ, E)` of a fixed term: the parity of its negative branches (`true`: `σ = -1`) and
the total denominator exponent `E`; its coefficient is `σ 2^{-E}`. -/
def caseOf {T : Finset (Fin (M1 x))} (cs : CodesFor x T) : Bool × ℕ :=
  (decide (Odd ((Finset.univ.filter fun e => (cs e).1.plus = false).card)),
    ∑ e, cexp (wν x) (cs e).1)

/-- The sign `σ` of a case. -/
def sgn (s : Bool) : ℚ := if s then -1 else 1

variable (x) in
/-- The unsigned count `N_{σ,E}(A)`: `Σ A(a_U(𝔣))` over the valid fixed terms of class `F` and case
`(σ, E)`. -/
def Ncount (F : ℕ) (s : Bool) (E : ℕ) (ν : NamingFn x C (wν x)) (A : (Fin (k x) → Bool) → ℕ) :
    ℕ :=
  ∑ 𝔣 : Fields x C, ∑ T ∈ STC x, ∑ cs : CodesFor x T,
    if IsFixedTerm 𝔣 F T cs ∧ ValidTerm 𝔣 ν T cs ∧ caseOf cs = (s, E) then A (aU 𝔣) else 0

variable (x) in
/-- `Σ_{(σ,E)} σ 2^{-E} N_{σ,E}(A)`, over `σ = ±1` and `0 ≤ E ≤ E_1`. -/
def caseSum (F : ℕ) (ν : NamingFn x C (wν x)) (A : (Fin (k x) → Bool) → ℕ) : ℚ :=
  ∑ s : Bool, ∑ E ∈ Finset.range (E1 x C + 1), sgn s / 2 ^ E * (Ncount (C := C) x F s E ν A : ℚ)

/-- The product of the code coefficients of a fixed term. -/
def coefOf {T : Finset (Fin (M1 x))} (cs : CodesFor x T) : ℚ := ∏ e, (cs e).1.coef (wν x)

/-- **enc:rounding-fixed** (rounding identity, fixed graph). Tier **M**. For every naming `ν` of
width `w_ν`, class `F` and `A : {0,1}^U → {0, …, 2^{μ'} - 1}`:
`|S_F(A) - Σ_{(σ,E)} σ2^{-E} N_{σ,E}(A)| ≤ 1/16` and `S_F(A) = ⌊Σ …⌉`; every fixed term has
coefficient `σ 2^{-E}` with its case `(σ, E)`, `0 ≤ E ≤ E_1`, codes of at most
`2R_1 + M_1(3λ_ν + 1)` bits in all and a single code of at most `6 w_ν` bits; and
`0 ≤ N_{σ,E}(A) < 2^K`. (The `O(Nλ + μ')` forms of `E_1`, `K` and the code length are in
`EncParamsF2M`.) -/
def EncRoundingFixedM : Prop :=
  ∀ (B C : ℕ) (x : RedInput), PFHyp B C x → ∀ ν : NamingFn x C (wν x),
    (∀ 𝔣, IsNaming 𝔣 ν) → ∀ (F : ℕ) (A : (Fin (k x) → Bool) → ℕ), (∀ b, A b < 2 ^ x.μ') →
    |SF (C := C) x F A - caseSum (C := C) x F ν A| ≤ 1 / 16 ∧
    SF (C := C) x F A = (rnd (caseSum (C := C) x F ν A) : ℚ) ∧
    (∀ (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) (cs : CodesFor x T), IsFixedTerm 𝔣 F T cs →
      coefOf cs = sgn (caseOf cs).1 / 2 ^ (caseOf cs).2 ∧ (caseOf cs).2 ≤ E1 x C ∧
      ∑ e, (cs e).1.bits (wν x) ≤ 2 * R1 x C + M1 x * (3 * lν x + 1) ∧
      ∀ e, (cs e).1.bits (wν x) ≤ 6 * wν x) ∧
    ∀ s E, Ncount (C := C) x F s E ν A < 2 ^ Kf x C

/-- **The parameter bounds of F.2** (text before `enc:def-terms-fixed`, and the `O(·)` forms in
`enc:rounding-fixed`). Tier **M**. With `N = n0 + m0 + r` and `λ = λ(n0 + r)`: `R_1`, `E_1`, `K` and
the total length `2R_1 + M_1(3λ_ν+1)` of the codes of a fixed term are `O(Nλ + μ')`, uniformly over
the inputs meeting the hypotheses (constant depending on `B`, `C`). -/
def EncParamsF2M : Prop :=
  ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ x : RedInput, PFHyp B C x →
    (R1 x C : ℝ) ≤ c * ((x.Nfix : ℝ) * x.lamR + x.μ' + 1) ∧
    (E1 x C : ℝ) ≤ c * ((x.Nfix : ℝ) * x.lamR + x.μ' + 1) ∧
    (Kf x C : ℝ) ≤ c * ((x.Nfix : ℝ) * x.lamR + x.μ' + 1) ∧
    ((2 * R1 x C + M1 x * (3 * lν x + 1) : ℕ) : ℝ) ≤ c * ((x.Nfix : ℝ) * x.lamR + x.μ' + 1)

/-! ## §3 F.3: the instances

Opening of F.3: the exposure of a spanning tree `T` of `Γ` containing the copy edges, with unit
masses, `B_e = ℓ²` (`ℓ = ℓ(n0 + r)`), and the weights, priorities and pins of the fields; the
naming `ν_{T,e} = ν_θ`, `θ` the priority of `e`, written as the `w_ν`-bit binary word of the vertex;
`ℓ_0 = max{1, ⌊log₄ λ⌋}`. -/

variable (x) in
/-- `ℓ = ℓ(n0 + r)`. -/
abbrev ellR : ℕ := ell (x.I0.n0 + x.I0.r)

variable (x) in
/-- `B_e = ℓ²`. -/
abbrev Be : ℕ := ellR x ^ 2

variable (x) in
/-- `ℓ_0 = max{1, ⌊log₄ λ⌋}`. -/
def ℓ0 : ℕ := max 1 (Nat.log 4 x.lamR)

variable (x) in
/-- `𝔡 = ⌊log₂ B_e / ℓ_0⌋ + 1` (`enc:assembly-fixed`). -/
abbrev dd : ℕ := Asm.dd (ℓ0 x) (Be x)

variable (x) in
/-- The `w_ν`-bit word of a vertex (its index in binary, least significant bit first). -/
def nameW (z : Fin (nV x)) : Fin (wν x) → Bool := fun i => Nat.testBit z i

/-- The normal form of a candidate: masses `0` and flags `small` outside the hosts, statuses `none`
outside the terminals and the digits `[D]` (data that a candidate does not list). -/
def normC {nn : ℕ} (D : ℕ) (X : Expo.Cand nn) : Expo.Cand nn :=
  { X with
    hmass := fun h => if h ∈ X.hosts then X.hmass h else 0
    exposed := fun h => decide (h ∈ X.hosts) && X.exposed h
    status := fun t j => if t ∈ X.terms ∧ 1 ≤ j ∧ j ≤ D then X.status t j else .none }

/-- The exterior data `𝔛(𝔣, T)` (`Expo.extData` for the frame of `𝔣`), in normal form (`normC`). -/
def Xof (T : Finset (Fin (M1 x))) : Expo.Cand (nV x) :=
  normC (D x C) (Expo.extData (frame 𝔣) (gr x T) (Be x) (D x C))

variable (x C) in
/-- **The naming of F.3**: `ν_{T,e}(y) = ν_θ(y)` (`enc:exposure` (v)), `θ` the priority of `e`, as a
word of width `w_ν`. -/
def νF : NamingFn x C (wν x) := fun 𝔣 T e y =>
  nameW x (Expo.nu (frame 𝔣) (gr x T) (Be x) (.prio (prio 𝔣 e)) y)

/-! ### Cells and blocks (`enc:def-blocks-fixed`) -/

variable (x) in
/-- `J = ⌈N^{1/4}⌉` (at least `1`), `N = n0 + m0 + r`. -/
def J : ℕ := max 1 ⌈(x.Nfix : ℝ) ^ ((1 : ℝ) / 4)⌉₊

lemma J_pos : 0 < J x := lt_max_of_lt_left Nat.one_pos

variable (x) in
/-- The cells: the vertices of `Γ`, one constraint cell `δ_c` per constraint of `𝓘_1` that is not a
comparison, one test cell `δ_u` per `u ∈ U`. -/
abbrev Cell := Fin (nV x) ⊕ Fin (nc x) ⊕ Fin (k x)

/-- The part of index `i` when `s` elements are split, in order, into `J` parts whose sizes differ
by at most one: `⌊iJ/s⌋`. -/
def part (J s i : ℕ) (hJ : 0 < J) (h : i < s) : Fin J :=
  ⟨i * J / s, by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact Nat.mul_lt_mul_of_pos_right h hJ |>.trans_eq (Nat.mul_comm _ _) |>.trans_le le_rfl⟩

variable (x) in
/-- The block of a cell: each cell sort is split in its index order into `J` parts, and block `g`
is the union of the `g`-th parts. -/
def blk : Cell x → Fin (J x)
  | .inl v => part (J x) (nV x) v (J_pos) v.2
  | .inr (.inl c) => part (J x) (nc x) c (J_pos) c.2
  | .inr (.inr u) => part (J x) (k x) u (J_pos) u.2

/-! ### Bit formats -/

/-- The `m`-bit binary word of `q` (most significant first). -/
def natBits (m q : ℕ) : List Bool := List.ofFn fun i : Fin m => Nat.testBit q (m - 1 - i)

variable (x C) in
/-- `⌈log₂(D + 1)⌉`: the width of a digit or a bound record. -/
def dB : ℕ := Nat.clog 2 (D x C + 1)

/-- A code as a word: `ρ` in `⌈log₂(w+1)⌉` bits, the branch bit, the summand (`Codes.Code.bits`
bits). -/
def codeWord (w : ℕ) (c : Codes.Code) : List Bool :=
  natBits (Nat.clog 2 (w + 1)) c.ρ ++ c.plus :: c.summand

/-- A relation in two bits. -/
def relWord : Rel → List Bool
  | .lt => [false, false]
  | .eq => [false, true]
  | .gt => [true, false]

/-- The relation written by a two-bit word. -/
def relOfWord (w : List Bool) : Option Rel :=
  if w = [false, false] then some .lt else if w = [false, true] then some .eq
  else if w = [true, false] then some .gt else none

/-- A bound record as a number (`eq ↦ 0`, digit `j ↦ j`). -/
def bdNum (o : Option (Fin (D x C))) : ℕ := o.elim 0 dn

/-- Words of length at most `m`. -/
structure BW (m : ℕ) where
  /-- The length. -/
  len : Fin (m + 1)
  /-- The bits. -/
  bits : Fin len → Bool

instance (m : ℕ) : Fintype (BW m) :=
  Fintype.ofEquiv (Σ l : Fin (m + 1), (Fin l → Bool))
    ⟨fun p => ⟨p.1, p.2⟩, fun w => ⟨w.1, w.2⟩, fun _ => rfl, fun _ => rfl⟩

instance (m : ℕ) : DecidableEq (BW m) := fun a b =>
  decidable_of_iff ((⟨a.1, a.2⟩ : Σ l : Fin (m + 1), (Fin l → Bool)) = ⟨b.1, b.2⟩)
    (by cases a; cases b; simp)

/-- The list of a bounded word. -/
def BW.toL {m : ℕ} (w : BW m) : List Bool := List.ofFn w.bits

/-- The empty bounded word. -/
def BW.nil (m : ℕ) : BW m := ⟨0, Fin.elim0⟩

/-! ### Designated and incoming edges -/

variable (x) in
/-- The edge of which `y` is the designated end (item edge of the item of the port `y = n + 2i`, or
the dummy edge `{v, v+1}` at the anchor `v`), if any. -/
def desEdge (y : Fin (nV x)) : Option (Fin (M1 x)) :=
  if h : ∃ e, ¬ IsCopy x e ∧ (ends x e).1 = y then some h.choose else none

variable (x) in
/-- The item or dummy edge of which `y` is the other end, if any (at most one). -/
def inEdge (y : Fin (nV x)) : Option (Fin (M1 x)) :=
  if h : ∃ e, ¬ IsCopy x e ∧ (ends x e).2 = y then some h.choose else none

variable (x) in
/-- An item edge (not a dummy edge) among the non-copy edges. -/
def IsItemE (e : Fin (M1 x)) : Prop := 2 * nI x ≤ e ∧ (e : ℕ) < 3 * nI x

variable (x) in
/-- The item edge of an arc. -/
def IsArcE (e : Fin (M1 x)) : Prop := 2 * nI x ≤ e ∧ (e : ℕ) < 2 * nI x + m1 x

/-! ### The fields of an edge, payloads and records -/

variable (x C) in
/-- The fields of an item or dummy edge, held at its designated end: digit, bit, membership in `T`
(`mb = true`: in `T`), and the code if the edge is not in `T`. For a dummy edge (and at a vertex
that is no designated end) the digit is `0` and the bit `false`. -/
structure EInfo where
  /-- `j_ε` (digit `j + 1`). -/
  j : Fin (D x C)
  /-- `b_ε`. -/
  b : Bool
  /-- `mb`. -/
  mb : Bool
  /-- The code `c_e`. -/
  code : Option (CodeT x)

instance : Fintype (EInfo x C) :=
  Fintype.ofEquiv (Fin (D x C) × Bool × Bool × Option (CodeT x))
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun e => (e.j, e.b, e.mb, e.code)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `D ≥ 1`. -/
lemma D_pos : 0 < D x C := by
  unfold D NF.D NF.Diota
  have : 0 < Nat.clog 2 (2 * x.I0.n0 + 2) := Nat.clog_pos (by norm_num) (by omega)
  omega

variable (x C) in
/-- The default fields (digit `0`, bit `false`, in `T`, no code). -/
def EInfo.dflt : EInfo x C := ⟨⟨0, D_pos⟩, false, true, none⟩

/-- Well-formed fields of edge `e`: a code exactly if not in `T`; digit `0` and bit `false` for a
dummy edge. -/
def EInfo.WF (e : Fin (M1 x)) (ei : EInfo x C) : Prop :=
  (ei.code.isSome ↔ ei.mb = false) ∧ (¬ IsItemE x e → (ei.j : ℕ) = 0 ∧ ei.b = false)

/-- The code part of a payload or record entry: nothing if in `T`, else the code. -/
def codePart (ei : EInfo x C) : List Bool :=
  if ei.mb then [] else (ei.code.map fun c => codeWord (wν x) c.1).getD []

variable (C) in
/-- The payload of the link *edge* of `e`: `(j_ε, b_ε, mb_ε, c_ε)` for an item edge (digit in
`⌈log₂(D+1)⌉` bits), `(mb_e, c_e)` for a dummy edge. -/
def payWord (e : Fin (M1 x)) (ei : EInfo x C) : List Bool :=
  if IsItemE x e then natBits (dB x C) (dn ei.j) ++ [ei.b, ei.mb] ++ codePart ei
  else ei.mb :: codePart ei

/-- The fields of edge `e` decoded from a payload (`none` if the word is no payload). -/
def decPay (e : Fin (M1 x)) (w : List Bool) : Option (EInfo x C) :=
  if h : ∃ ei : EInfo x C, ei.WF e ∧ payWord C e ei = w then some h.choose else none

/-- The entry of an edge `e` at a vertex in a record: membership, for an item edge the digit and the
bit `pb` of the pin at the vertex, and for an edge outside `T` a flag and its code. -/
def entry (e : Fin (M1 x)) (ei : EInfo x C) (pb : Bool) : List Bool :=
  ei.mb :: ((if IsItemE x e then natBits (dB x C) (dn ei.j) ++ [pb] else []) ++
    (if ei.mb then [] else true :: codePart ei))

variable (x C) in
/-- The data of a record: the fields of the designated edge (default if none), those of the
incoming edge (copied), and the bound records (anchors). -/
structure RecD where
  /-- Fields of the designated edge. -/
  own : EInfo x C
  /-- Copied fields of the incoming edge. -/
  inc : Option (EInfo x C)
  /-- `bd^-`. -/
  bdm : Option (Fin (D x C))
  /-- `bd^+`. -/
  bdp : Option (Fin (D x C))

/-- Well-formed record data at `y`. -/
def RecD.WF (y : Fin (nV x)) (d : RecD x C) : Prop :=
  (match desEdge x y with | some e => d.own.WF e | none => d.own = EInfo.dflt x C) ∧
  (match inEdge x y with
    | some e => ∃ ei, d.inc = some ei ∧ ei.WF e
    | none => d.inc = none) ∧
  ((y : ℕ) ≥ n x → d.bdm = none ∧ d.bdp = none)

variable (C) in
/-- **The record `rec_y`** of a vertex: for the edges of `Γ` at `y` in their fixed order, nothing for
a copy edge and the entry of an item or dummy edge (pin bit `b_ε` at the port of the first end,
`1 - b_ε` at the other); then, at an anchor, the two bound records in `⌈log₂(D+1)⌉` bits each. -/
def recWord (y : Fin (nV x)) (d : RecD x C) : List Bool :=
  ((edgesAt x y).flatMap fun e =>
    if desEdge x y = some e then entry e d.own d.own.b
    else if inEdge x y = some e then (d.inc.map fun ei => entry e ei (!ei.b)).getD []
    else []) ++
  (if (y : ℕ) < n x then natBits (dB x C) (bdNum d.bdm) ++ natBits (dB x C) (bdNum d.bdp) else [])

/-- The record data written by a word at `y` (`none` if it is no record). -/
def decRec (y : Fin (nV x)) (w : List Bool) : Option (RecD x C) :=
  if h : ∃ d : RecD x C, d.WF y ∧ recWord C y d = w then some h.choose else none

variable (x C) in
/-- `r_0`: a bound on the length of a record without codes. -/
@[irreducible] def r0 : ℕ := 3 * (dB x C + 3) + 2 * dB x C

variable (x) in
/-- A bound on the length of a code of width `w_ν` (`⌈log₂(w_ν+1)⌉ + 1 + 2(w_ν + λ_ν)`). -/
@[irreducible] def codeMax : ℕ := Nat.clog 2 (wν x + 1) + 1 + 2 * (wν x + lν x)

variable (x C) in
/-- `r_max`: a bound on the length of a record. -/
@[irreducible] def rmax : ℕ := r0 x C + 3 * (1 + codeMax x)

variable (x C) in
/-- A bound on the length of an *edge* payload. -/
@[irreducible] def Wc : ℕ := dB x C + 2 + codeMax x

/-! ### Node words -/

variable (x) in
/-- The neighbours of `y` in `Γ`, along the edges at `y` in their fixed order. -/
def nbrs (y : Fin (nV x)) : List (Fin (nV x)) := (edgesAt x y).map fun e => other x e y

variable (x) in
/-- The depth-first search writing a node word (with fuel). -/
def dfs (S : Finset (Fin (nV x))) (r : Fin (nV x) → List Bool) :
    ℕ → Finset (Fin (nV x)) → Fin (nV x) → List Bool × Finset (Fin (nV x))
  | 0, vis, _ => ([], vis)
  | fuel + 1, vis, z =>
    (nbrs x z).foldl (fun acc y =>
      if y ∈ S ∧ y ∉ acc.2 then
        (acc.1 ++ true :: (dfs S r fuel acc.2 y).1, (dfs S r fuel acc.2 y).2)
      else (acc.1 ++ [false], acc.2)) (r z, insert z vis)

variable (x) in
/-- **The node word `E_v(S, (r_y)_y)`**: a depth-first search of `Γ[S]` from `v`; at a visited vertex
`y` write `r_y`, then for every edge `y z` at `y` in the fixed order write `1` and continue at `z`
if `z ∈ S` is not yet visited, and `0` otherwise. -/
def nodeWord (v : Fin (nV x)) (S : Finset (Fin (nV x))) (r : Fin (nV x) → List Bool) : List Bool :=
  (dfs x S r (nV x + 1) ∅ v).1

/-- A node word of sender `w` decoded: the set and the records (genuine records of their
vertices; `none` if there is no such reading). As in the paper, the set `S ∋ w` of a node word is
connected in `Γ` (here: every vertex of `S` is reachable from `w` in `Γ[S]`).

The reading is unique, so `decNode` is the inverse of `nodeWord` on such pairs (the paper: "given
`v`, `E_v` is injective"). Reason: records are self-delimiting (fixed widths; a code determines its
length), so a word is read from the front as `r_w`, then one bit per edge of `Γ` at `w` in the fixed
order, a `1` being followed by the word of the next visited vertex; this reconstructs the DFS, and
hence the visited set and its records. The DFS from `w` visits exactly the vertices of `S`
reachable from `w` in `Γ[S]` (its fuel `nV + 1` exceeds the depth), which is all of `S` by the
connectivity condition, and `r` is `[]` off `S`. Without the connectivity condition the reading is
not unique: a vertex of `Γ` not adjacent to `S` can be added to `S` with any record without
changing the word (`Proofs/Enc7DecNodeAmbig.lean`, `nodeWord_far`, `decNode_spec_far`).

Change (2026-12-29, needs two new reviews): the connectivity condition was added. -/
def decNode (w : Fin (nV x)) (p : List Bool) :
    Option (Finset (Fin (nV x)) × (Fin (nV x) → List Bool)) :=
  if h : ∃ S : Finset (Fin (nV x)), ∃ r : Fin (nV x) → List Bool, w ∈ S ∧
      (∀ y ∈ S, (Expo.restr (Γ x) S).Reachable w y) ∧
      (∀ y ∈ S, (decRec (C := C) y (r y)).isSome) ∧ (∀ y ∉ S, r y = []) ∧ nodeWord x w S r = p
  then some (h.choose, h.choose_spec.choose) else none

/-! ### Reading fields, memberships, priorities and pins from records -/

/-- The fields of an edge `e` read from the record data `d` of its end `y`. -/
def infoAt (y : Fin (nV x)) (d : RecD x C) (e : Fin (M1 x)) : Option (EInfo x C) :=
  if desEdge x y = some e then some d.own else if inEdge x y = some e then d.inc else none

/-- What the records `r_y`, `y ∈ S`, say: fields `𝔣_S` (digits and bits of the items with a port in
`S`, bound records of the anchors in `S`; default elsewhere), the edges `T_S` of `Γ[S]` in `T`
(copy edges, and the others with membership `1` at an end in `S`), and the codes of the edges at
the vertices of `S`. `none` if some `r_y`, `y ∈ S`, is no record of `y`. -/
def view (S : Finset (Fin (nV x))) (r : Fin (nV x) → List Bool) :
    Option (Fields x C × Finset (Fin (M1 x)) × (Fin (M1 x) → Option (CodeT x))) :=
  if hS : ∀ y ∈ S, (decRec (C := C) y (r y)).isSome then
    let d : Fin (nV x) → RecD x C := fun y => ((decRec (C := C) y (r y)).getD
      ⟨EInfo.dflt x C, none, none, none⟩)
    let inf : Fin (M1 x) → Option (EInfo x C) := fun e =>
      if (ends x e).1 ∈ S then infoAt (ends x e).1 (d (ends x e).1) e
      else if (ends x e).2 ∈ S then infoAt (ends x e).2 (d (ends x e).2) e else none
    let itemE : Fin (nI x) → Fin (M1 x) := fun i => ⟨2 * nI x + i, by
      have := i.2; have := M1_eq x; omega⟩
    some (⟨fun i => ((inf (itemE i)).map EInfo.j).getD ⟨0, D_pos⟩,
        fun i => ((inf (itemE i)).map EInfo.b).getD false,
        fun v => if anchor x v ∈ S then (d (anchor x v)).bdm else none,
        fun v => if anchor x v ∈ S then (d (anchor x v)).bdp else none⟩,
      Finset.univ.filter (fun e => IsCopy x e ∨ ((inf e).map EInfo.mb).getD false),
      fun e => (inf e).bind EInfo.code)
  else none

/-! ### Local values -/

variable (x C) in
/-- The primary fields at a vertex: the fields of its designated edge and its bound records. -/
structure Prim where
  /-- Fields of the designated edge. -/
  own : EInfo x C
  /-- `bd^-`. -/
  bdm : Option (Fin (D x C))
  /-- `bd^+`. -/
  bdp : Option (Fin (D x C))

instance : Fintype (Prim x C) :=
  Fintype.ofEquiv (EInfo x C × Option (Fin (D x C)) × Option (Fin (D x C)))
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun e => (e.own, e.bdm, e.bdp)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable (x) in
/-- `⌊log₂ B_e⌋`. -/
abbrev Kmax : ℕ := Nat.log 2 (Be x)

variable (x C) in
/-- The computed fields at a vertex: the copy of the incoming *edge* payload, the record, the
active bit, the stored node (a set with a word per vertex), the pointer and the local free count. -/
structure Comp where
  /-- Copy of the incoming *edge* payload. -/
  copy : Option (BW (Wc x C))
  /-- The record `rec_v`. -/
  rcd : BW (rmax x C)
  /-- `a_v`. -/
  act : Bool
  /-- The stored set `S_v`. -/
  S : Finset (Fin (nV x))
  /-- The stored records. -/
  srec : Fin (nV x) → BW (rmax x C)
  /-- `ptr_v`. -/
  ptr : Option (Fin (nV x) × Fin (Kmax x + 1))
  /-- `F_v`. -/
  Fv : Fin (D x C * Be x + 1)

instance : Fintype (Comp x C) :=
  Fintype.ofEquiv (Option (BW (Wc x C)) × BW (rmax x C) × Bool × Finset (Fin (nV x)) ×
      (Fin (nV x) → BW (rmax x C)) × Option (Fin (nV x) × Fin (Kmax x + 1)) ×
      Fin (D x C * Be x + 1))
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
      invFun := fun c => (c.copy, c.rcd, c.act, c.S, c.srec, c.ptr, c.Fv)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `out_v`: `S_v` if active, else `{v}`. -/
def Comp.out (v : Fin (nV x)) (c : Comp x C) : Finset (Fin (nV x)) := if c.act then c.S else {v}

/-- The primary fields are of the format of vertex `y`: default where `y` is no designated end, digit
`0` and bit `false` for a dummy edge, code exactly when not in `T`; no bound records at a port. -/
def PrimShape (y : Fin (nV x)) (p : Prim x C) : Prop :=
  (match desEdge x y with | some e => p.own.WF e | none => p.own = EInfo.dflt x C) ∧
    ((y : ℕ) ≥ n x → p.bdm = none ∧ p.bdp = none)

/-- The domains of the computed fields at `y` (table `tab:enc-fields-F` and the paragraph *The
local system*): a copy only if `y` receives an *edge* link; `S_v ∋ v` a set of at most `B_e`
vertices, connected in `Γ`, with `|S_v| ≥ 2` if `a_v = 1` and empty stored words outside `S_v`; and
`ptr_v` none or `(p, k)` with `p ≠ v`, `1 ≤ k ≤ ⌊log₂ B_e⌋`, `p` at distance less than `2^{k+1}`
from `v` and `|out_v| < 2^k`. -/
def CompShape (y : Fin (nV x)) (c : Comp x C) : Prop :=
  (inEdge x y = none → c.copy = none) ∧
  y ∈ c.S ∧ c.S.card ≤ Be x ∧ (∀ a ∈ c.S, ∀ b ∈ c.S, (Expo.restr (Γ x) c.S).Reachable a b) ∧
  (c.act = true → 2 ≤ c.S.card) ∧ (∀ z ∉ c.S, c.srec z = BW.nil _) ∧
  ∀ p kk, c.ptr = some (p, kk) → p ≠ y ∧ 1 ≤ (kk : ℕ) ∧ (Γ x).dist y p < 2 ^ ((kk : ℕ) + 1) ∧
    (c.out y).card < 2 ^ (kk : ℕ)

/-- The local values of a vertex. -/
abbrev VVal (y : Fin (nV x)) := {z : Prim x C × Comp x C // PrimShape y z.1 ∧ CompShape y z.2}

/-! ### Links -/

variable (x) in
/-- The potential links: *edge* links (one per item or dummy edge, from its designated end to its
other end), *outcome* links (one per test pair, from the designated port to the destination), and
*assembly*`_k` links `(v, p)` for `1 ≤ k ≤ ⌊log₂ B_e⌋` and vertices at distance less than
`2^{k+1}` in `Γ`. -/
def LinkOK : Fin (M1 x) ⊕ Fin (r' x) ⊕ (Fin (Kmax x + 1) × Fin (nV x) × Fin (nV x)) → Prop
  | .inl e => ¬ IsCopy x e
  | .inr (.inl _) => True
  | .inr (.inr (kk, v, p)) => 1 ≤ (kk : ℕ) ∧ v ≠ p ∧ (Γ x).dist v p < 2 ^ ((kk : ℕ) + 1)

variable (x) in
/-- Potential links. -/
abbrev Link := {l : Fin (M1 x) ⊕ Fin (r' x) ⊕ (Fin (Kmax x + 1) × Fin (nV x) × Fin (nV x)) //
  LinkOK x l}

variable (x) in
/-- Link types: *edge* (`none`), *outcome* (`some none`), *assembly*`_k` (`some (some k)`). -/
abbrev Ty := Option (Option (Fin (Kmax x + 1)))

variable (x) in
/-- The destination cell of a test pair. -/
def destCell (t : Fin (r' x)) : Cell x :=
  match ((tests x).get t).2.2 with
  | .inl c => .inr (.inl c)
  | .inr u => .inr (.inr u)

variable (x) in
/-- The sender of a link. -/
def snd (ψ : Link x) : Cell x :=
  match ψ.1 with
  | .inl e => .inl (ends x e).1
  | .inr (.inl t) => .inl (port x (itemOfTest x t) false)
  | .inr (.inr (_, v, _)) => .inl v

variable (x) in
/-- The receiver of a link. -/
def rcv (ψ : Link x) : Cell x :=
  match ψ.1 with
  | .inl e => .inl (ends x e).2
  | .inr (.inl t) => destCell x t
  | .inr (.inr (_, _, p)) => .inl p

lemma ends_ne_of_not_copy (e : Fin (M1 x)) (h : ¬ IsCopy x e) : (ends x e).1 ≠ (ends x e).2 := by
  unfold IsCopy at h
  unfold ends port
  split_ifs <;> simp_all [Fin.ext_iff]

lemma rcv_ne_snd (ψ : Link x) : rcv x ψ ≠ snd x ψ := by
  obtain ⟨l, hl⟩ := ψ
  rcases l with e | t | ⟨kk, v, p⟩
  · simp only [rcv, snd, ne_eq, Sum.inl.injEq]
    exact fun h => ends_ne_of_not_copy e hl h.symm
  · simp only [rcv, snd, destCell]
    split <;> simp
  · simp only [rcv, snd, ne_eq, Sum.inl.injEq]
    exact fun h => hl.2.1 h.symm

variable (x) in
/-- The type of a link. -/
def ty (ψ : Link x) : Ty x :=
  match ψ.1 with
  | .inl _ => none
  | .inr (.inl _) => some none
  | .inr (.inr (kk, _, _)) => some (some kk)

/-! ### Payload maps -/

variable (x C) in
/-- The local values of a cell: a vertex value; nothing at a constraint cell; the copy `oc_u` of the
relation of `(⊥, u)` at a test cell. -/
def LV : Cell x → Type
  | .inl v => VVal (C := C) v
  | .inr (.inl _) => Unit
  | .inr (.inr _) => Rel

instance (δ : Cell x) : Fintype (LV x C δ) := by
  rcases δ with v | c | u
  · exact (inferInstance : Fintype (VVal (C := C) v))
  · exact (inferInstance : Fintype Unit)
  · exact (inferInstance : Fintype Rel)

/-- The relation `oc` written at the designated port from its fields. -/
def ocOf (ei : EInfo x C) : Rel :=
  if NF.Dval x C < dn ei.j then .eq else if ei.b = false then .lt else .gt

/-- The words of the stored records. -/
def Comp.recs (c : Comp x C) : Fin (nV x) → List Bool := fun z => (c.srec z).toL

variable (x C) in
/-- The payload maps: an *edge* link carries `payWord` of the sender's designated edge; an
*outcome* link the two-bit relation `oc_ε`; an *assembly*`_k` link `(v, p)` the node word
`E_v(out_v, r)` (stored records) if `ptr_v = (p, k)`, and nothing otherwise. -/
def pay (ψ : Link x) : LV x C (snd x ψ) → Option (List Bool) :=
  match ψ with
  | ⟨.inl e, _⟩ => fun z => some (payWord C e (z : VVal (C := C) _).1.1.own)
  | ⟨.inr (.inl _), _⟩ => fun z => some (relWord (ocOf (z : VVal (C := C) _).1.1.own))
  | ⟨.inr (.inr (kk, v, p)), _⟩ => fun z =>
      let c := (z : VVal (C := C) v).1.2
      if c.ptr = some (p, kk) then some (nodeWord x v (c.out v) c.recs) else none

/-! ### Checks (`tab:enc-checks-F`) -/

/-- The received payloads at a cell, as a function of the link. -/
abbrev Recv (δ : Cell x) := {ψ : Link x // rcv x ψ = δ} → Option (List Bool)

/-- The *edge* link of an item or dummy edge `e`. -/
def edgeLink (e : Fin (M1 x)) (h : ¬ IsCopy x e) : Link x := ⟨.inl e, h⟩

/-- The tree of `Γ[S]` read from records, as a simple graph. -/
def grS (S : Finset (Fin (nV x))) (T : Finset (Fin (M1 x))) : SimpleGraph (Fin (nV x)) :=
  Expo.restr (gr x T) S

/-- The terminals at a host `h` of a candidate: the endpoints whose endpoint host is `h`. -/
def termsAt (X : Expo.Cand (nV x)) (h : Fin (nV x)) : Finset (Fin (nV x)) :=
  (X.cuts.filter fun e => e.hu = h).image Expo.CutRec.u ∪
    (X.cuts.filter fun e => e.hv = h).image Expo.CutRec.v

/-- The compressed tree of `P` in the graph `G` with terminal set `Tm` and frame `Fr`, as compressed
edge records hosted by `h` (each edge once, as `u < v`, the format of `Expo.extData`; labels the
least priority on the path): vertices the terminals and the vertices of degree `3` of the least
subtree containing them. -/
def compTreeLoc (Fr : Expo.Frame (nV x)) (G : SimpleGraph (Fin (nV x))) (P Tm : Finset (Fin (nV x)))
    (h : Fin (nV x)) : Finset (Expo.CompRec (nV x)) :=
  let st := P.filter fun v => ∃ t ∈ Tm, ∃ t' ∈ Tm, ∃ p : (Expo.restr G P).Walk t t',
    p.IsPath ∧ v ∈ p.support
  let cv := Tm ∪ st.filter fun v => (st.filter (G.Adj v)).card = 3
  ((cv ×ˢ cv).filter fun uv => uv.1 < uv.2 ∧
      ∃ p : (Expo.restr G P).Walk uv.1 uv.2, p.IsPath ∧ 0 < p.length ∧
      ∀ z ∈ p.support, z ≠ uv.1 → z ≠ uv.2 → z ∉ cv).image fun uv =>
    ⟨h, uv.1, uv.2, if hp : ∃ p : (Expo.restr G P).Walk uv.1 uv.2, p.IsPath ∧ 0 < p.length then
      ((hp.choose.edges.map Fr.prio).min?).getD (toLex (0, 0)) else toLex (0, 0)⟩

/-- The local free count `F_loc` of `P` with terminal set `Tm`: pairs `(j, Y)`, `j ∈ [D]`, `Y` a
component of `G[P]_{>j}` without terminal, of status `none` at `j`. -/
def FlocLoc (Fr : Expo.Frame (nV x)) (G : SimpleGraph (Fin (nV x))) (P Tm : Finset (Fin (nV x))) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (D x C), ((P.image (Expo.comp (Expo.Tgt Fr G j) P)).filter fun Y =>
    Y ∩ Tm = ∅ ∧ Expo.status Fr Y j = .none).card

/-- The name `ν_θ(y)` computed by `enc:exposure` (v) from the piece `P` of host `h` (its tree `G`,
priorities `Fr`), its terminals `Tm` and `Ext(𝔛)`: the least vertex of the component `Y` of `y` in
`G[P]^{>θ}` if `Y` has no terminal; otherwise the least terminal of `𝔛` in the component of
`Ext(𝔛)^{>θ}` containing a terminal of `Y`. -/
def nuLoc (X : Expo.Cand (nV x)) (Fr : Expo.Frame (nV x)) (G : SimpleGraph (Fin (nV x)))
    (P Tm : Finset (Fin (nV x))) (θ : Expo.Cutoff) (y : Fin (nV x)) : Fin (nV x) :=
  let Y := Expo.comp (Expo.above Fr G θ) P y
  if hY : (Y ∩ Tm).Nonempty then
    let t := (Y ∩ Tm).min' hY
    if ht : (Expo.gcomp (Expo.labAbove X.ExtEdge θ) t ∩ X.terms).Nonempty then
      (Expo.gcomp (Expo.labAbove X.ExtEdge θ) t ∩ X.terms).min' ht else t
  else if hY' : Y.Nonempty then Y.min' hY' else y

variable (x C) in
/-- **The checks (C1), (C2) at a vertex `v`** (primary fields `p`). -/
structure VChecks12 (v : Fin (nV x)) (p : Prim x C) : Prop where
  /-- (C1): direction check; a code exactly if the edge is not in `T` (codes have width `w_ν` by
  their domain, digits lie in `[D]` by theirs). -/
  c1 : ∀ e, desEdge x v = some e → (IsArcE x e → p.own.b = false) ∧
    (p.own.code.isSome ↔ p.own.mb = false)
  /-- (C2): bound records allowed by `α_v`, `ω_v`. -/
  c2 : ∀ hv : (v : ℕ) < n x,
    (∀ j, p.bdm = some j → dig x C (α x ⟨v, hv⟩) (dn j) = false) ∧
    (∀ j, p.bdp = some j → dig x C (ω x ⟨v, hv⟩) (dn j) = true)

variable (x C) in
/-- **The checks (C5)-(C7) at a vertex `v`** (raw local value `(p, c)`), as in `tab:enc-checks-F`.
`rcE e` is the payload received on the *edge* link of `e`, `rcA` the payloads received on
*assembly* links (sender, type, payload). -/
structure VChecks567 (X : Expo.Cand (nV x)) (v : Fin (nV x)) (p : Prim x C) (c : Comp x C)
    (rcE : Fin (M1 x) → Option (List Bool))
    (rcA : Finset (Fin (nV x) × ℕ × List Bool)) : Prop where
  /-- (C5) copies: the copy is the received *edge* payload. -/
  c5copy : ∀ e, inEdge x v = some e → (c.copy.map BW.toL) = rcE e
  /-- (C5) record: `rec_v` is the record of the fields and copies at `v`. -/
  c5rec : ∃ inc : Option (EInfo x C),
    (match inEdge x v with
      | some e => ∃ w ei, c.copy.map BW.toL = some w ∧ decPay e w = some ei ∧ inc = some ei
      | none => inc = none) ∧
    c.rcd.toL = recWord C v ⟨p.own, inc, p.bdm, p.bdp⟩
  /-- (C5) (A1) at `v`. -/
  a1 : (v ∈ X.hosts → c.ptr = none ∧ (X.exposed v = true ∨ X.hmass v = 1 → c.act = false)) ∧
    (v ∉ X.hosts → c.ptr ≠ none)
  /-- (C5) (A2) at `v`. -/
  a2 : c.act = false → c.S = {v} ∧ rcA = ∅
  /-- (C5): if `a_v = 0`, the stored node is `{v}` with the record `rec_v`. -/
  c5node : c.act = false → (c.srec v).toL = c.rcd.toL
  /-- (C5): `F_v = 0` if `v` is not a host. -/
  c5F : v ∉ X.hosts → (c.Fv : ℕ) = 0
  /-- (C6): payloads decode as node words of their senders; stored records are `rec_v` and the
  received ones; (A3) at `v` (with the tree `T_S` and the priorities read from the stored records). -/
  c6 : c.act = true → ∃ dec : Fin (nV x) × ℕ × List Bool →
      Finset (Fin (nV x)) × (Fin (nV x) → List Bool),
    (∀ q ∈ rcA, decNode (C := C) q.1 q.2.2 = some (dec q)) ∧
    (c.srec v).toL = c.rcd.toL ∧
    (∀ q ∈ rcA, ∀ y ∈ (dec q).1, (c.srec y).toL = (dec q).2 y) ∧
    (∀ q ∈ rcA, ∀ q' ∈ rcA, q.1 ≠ q'.1 → Disjoint (dec q).1 (dec q').1) ∧
    (∀ q ∈ rcA, v ∉ (dec q).1) ∧
    c.S = insert v (rcA.biUnion fun q => (dec q).1) ∧
    ∃ vw, view (C := C) c.S c.recs = some vw ∧
      Asm.IsTreeOn (grS c.S vw.2.1) c.S ∧ Expo.IsLC (frame vw.1) (grS c.S vw.2.1) c.S v ∧
      Asm.Fr (frame vw.1) (grS c.S vw.2.1) (ℓ0 x) c.S =
        ↑(insert {v} (rcA.image fun q => (dec q).1)) ∧
      ∀ q ∈ rcA, 2 ^ q.2.1 ≤ c.S.card ∧ c.S.card < 2 ^ (q.2.1 + 1)
  /-- (C7a) and (C7b) at a host `v` of `𝔛`, with `P = out_v`, `Tm` the terminals at `v`, and the
  fields, tree and codes read from the stored records of `P`. -/
  c7 : v ∈ X.hosts → ∃ vw, view (C := C) (c.out v) c.recs = some vw ∧
    let P := c.out v
    let G := grS P vw.2.1
    let Fr := frame vw.1
    let Tm := termsAt X v
    -- (A4) at v
    P.card = X.hmass v ∧ (X.exposed v = true → P = {v}) ∧
    (∀ a ∈ P, ∀ b ∈ P, G.Reachable a b) ∧
    (∀ a b : Fin (nV x),
      (∃ e ∈ vw.2.1, (ends x e = (a, b) ∨ ends x e = (b, a)) ∧ a ∈ P ∧ b ∉ P) ↔
        ∃ cr ∈ X.cuts, (cr.u = a ∧ cr.v = b ∧ cr.hu = v) ∨ (cr.u = b ∧ cr.v = a ∧ cr.hv = v)) ∧
    (∀ e ∈ vw.2.1, ∀ cr ∈ X.cuts, ∀ a b : Fin (nV x), (ends x e = (a, b) ∨ ends x e = (b, a)) →
      a ∈ P → b ∉ P → ((cr.u = a ∧ cr.v = b ∧ cr.hu = v) ∨ (cr.u = b ∧ cr.v = a ∧ cr.hv = v)) →
      cr.prio = prio vw.1 e) ∧
    -- compressed tree and statuses
    compTreeLoc Fr G P Tm v = X.comps.filter (fun cr => cr.host = v) ∧
    (∀ t ∈ Tm, ∀ j ∈ Finset.Icc 1 (D x C),
      Expo.status Fr (Expo.comp (Expo.Tgt Fr G j) P t) j = X.status t j) ∧
    (∀ j ∈ Finset.Icc 1 (D x C), ∀ y ∈ P, Expo.comp (Expo.Tgt Fr G j) P y ∩ Tm = ∅ →
      Expo.status Fr (Expo.comp (Expo.Tgt Fr G j) P y) j ≠ .conflict) ∧
    (c.Fv : ℕ) = FlocLoc (C := C) Fr G P Tm ∧
    -- (C7b)
    ∀ y ∈ P, ∀ e ∈ edgesAt x y, ∀ cd, vw.2.2 e = some cd → e ∉ vw.2.1 →
      cd.1.check (wν x) (nameW x (nuLoc X Fr G P Tm (.prio (prio vw.1 e)) y))

/-- The payloads received on *edge* links, by edge. -/
def recvE {δ : Cell x} (rc : Recv δ) (e : Fin (M1 x)) : Option (List Bool) :=
  if h : ¬ IsCopy x e then
    if h2 : rcv x (edgeLink e h) = δ then rc ⟨edgeLink e h, h2⟩ else none
  else none

/-- The payloads received on *assembly* links: (sender, type, payload). -/
def recvA {δ : Cell x} (rc : Recv δ) : Finset (Fin (nV x) × ℕ × List Bool) :=
  (Finset.univ.filter fun ψ : {ψ : Link x // rcv x ψ = δ} =>
      (∃ kk v p, ψ.1.1 = .inr (.inr (kk, v, p))) ∧ (rc ψ).isSome).image fun ψ =>
    match ψ.1.1 with
    | .inr (.inr (kk, v, _)) => (v, (kk : ℕ), (rc ψ).getD [])
    | _ => (⟨0, by have := nV_eq x; unfold n NF.nT at this; omega⟩, 0, [])

/-- The relation received on the *outcome* link of test pair `t`. -/
def recvO {δ : Cell x} (rc : Recv δ) (t : Fin (r' x)) : Option Rel :=
  if h : rcv x ⟨.inr (.inl t), trivial⟩ = δ then (rc ⟨⟨.inr (.inl t), trivial⟩, h⟩).bind relOfWord
  else none

variable (x C) in
/-- **The check of a cell** of `ℒ_{F,𝔛}`: `VChecks` at a vertex; (C3) at `δ_c` (`ϖ_c = 1` on the
received relations); (C4) at `δ_u` (`oc_u` is the received relation). -/
def Chk (X : Expo.Cand (nV x)) : (δ : Cell x) → LV x C δ → Recv δ → Prop
  | .inl v, z, rc => VChecks12 x C v z.1.1 ∧ VChecks567 x C X v z.1.1 z.1.2 (recvE rc) (recvA rc)
  | .inr (.inl c), _, rc => (∀ t ∈ testsOfCon c, (recvO rc t).isSome) ∧
      varpiRel c (fun t => (recvO rc t).getD .eq) = 1
  | .inr (.inr u), z, rc =>
      recvO rc ⟨(tests x).length - k x + u, by
        simp only [r', tests, List.length_append, List.length_ofFn]; omega⟩ = some z

variable (x C) in
/-- The additive quantities (four coordinates): at the designated end of an edge outside `T` the
grade, the binary exponent of the denominator and the indicator of a negative sign of its code;
at every vertex the local free count `F_v`. -/
def add : (δ : Cell x) → LV x C δ → Fin 4 → ℤ
  | .inl _, z, i =>
      let p := (z : VVal (C := C) _).1.1
      let cc := z.1.2
      match i, p.own.code, p.own.mb with
      | 0, some cd, false => cd.1.ρ
      | 1, some cd, false => cexp (wν x) cd.1
      | 2, some cd, false => if cd.1.plus then 0 else 1
      | 3, _, _ => (cc.Fv : ℕ)
      | _, _, _ => 0
  | .inr _, _, _ => 0

variable (x C) in
/-- **The local system `ℒ_{F,𝔛}`** of the fixed graph (paragraph *The local system of the fixed
graph*), for a candidate `𝔛` (it does not depend on the class and the case, which enter through
the outer index): cells and blocks of `enc:def-blocks-fixed`, the local values of
`tab:enc-fields-F`, the links *edge*, *outcome*, *assembly*`_k`, the checks of
`tab:enc-checks-F`, the additive quantities, and the output `y_u = 1[oc_u = <]` at `δ_u`. -/
def Lsys (X : Expo.Cand (nV x)) : Loc.LocalSystem (k x) where
  Cell := Cell x
  J := J x
  blk := blk x
  X := LV x C
  Link := Link x
  snd := snd x
  rcv := rcv x
  rcv_ne := rcv_ne_snd
  Ty := Ty x
  ty := ty x
  pay := pay x C
  chk δ z rc := decide (Chk x C X δ z rc)
  k := 4
  add := add x C
  cellU u := .inr (.inr u)
  ups _ z := decide ((z : Rel) = .lt)

/-! ### Outer data, candidates of bounded format, outer indices -/

variable (x) in
/-- The number of cells of block `g`. -/
def blkSize (g : Fin (J x)) : ℕ := (Finset.univ.filter fun δ : Cell x => blk x δ = g).card

variable (x) in
/-- The number of cells of `Ξ_g` with an outgoing potential link of type `ϑ` into `Ξ_{g'}`. -/
def potCells (g g' : Fin (J x)) (ϑ : Ty x) : ℕ :=
  (Finset.univ.filter fun δ : Cell x => blk x δ = g ∧
    ∃ ψ : Link x, snd x ψ = δ ∧ ty x ψ = ϑ ∧ blk x (rcv x ψ) = g').card

variable (x C) in
/-- The largest payload of type `ϑ`; for *assembly*`_k` the paper's bound `2^k (r_max + 3)`. -/
def maxPay : Ty x → ℕ
  | some (some kk) => 2 ^ (kk : ℕ) * (rmax x C + 3)
  | ϑ => (Finset.univ : Finset (Σ ψ : Link x, LV x C (snd x ψ))).sup fun q =>
      if ty x q.1 = ϑ then ((pay x C q.1 q.2).map List.length).getD 0 else 0

variable (x C) in
/-- `b_max`: the bound `2R_1 + M_1(3λ_ν + 1)` of `enc:trunc-codes` (b) on the total length of codes
of width `w_ν` for at most `M_1` tests of total grade at most `R_1`. -/
def bmax : ℕ := 2 * R1 x C + M1 x * (3 * lν x + 1)

variable (x) in
/-- `Δ_F = 3 + max{B,2}² + 4^{ℓ_0}`. -/
def ΔF (B : ℕ) : ℕ := 3 + max B 2 ^ 2 + 4 ^ ℓ0 x

variable (x C) in
/-- `cnt^max` and `len^max` of the kinds: *edge* (number of item and dummy edges, and that number
times `⌈log₂(D+1)⌉ + 2` plus `b_max`), *outcome* (number of test pairs, twice that), all *assembly*
types together (`|V(Γ)|`, `(𝔡+1)(|V(Γ)|(r_0+3) + 2b_max)`). Kind `0`, `1`, `2`. -/
def cntMax : Fin 3 → ℕ
  | 0 => nI x + (n x - 1)
  | 1 => r' x
  | 2 => nV x

variable (x C) in
/-- `len^max` of the three kinds. -/
def lenMax : Fin 3 → ℕ
  | 0 => (nI x + (n x - 1)) * (dB x C + 2) + bmax x C
  | 1 => 2 * r' x
  | 2 => (dd x + 1) * (nV x * (r0 x C + 3) + 2 * bmax x C)

/-- The kind of a type. -/
def kindOf : Ty x → Fin 3
  | none => 0
  | some none => 1
  | some (some _) => 2

variable (x C) in
/-- The bound on the subtotals per block of the format of outer data:
`|V(Γ)|(w_ν + ⌈log₂(2w_ν)⌉ + Dℓ² + 1)` (proof of `enc:parameters-fixed`). -/
def subB : ℕ := nV x * (wν x + lν x + D x C * Be x + 1)

variable (x C) in
/-- **Admissible outer data** of `ℒ_{F,𝔛}` (for `B`): per channel, the count at most the number of
cells of the sending block with an outgoing potential link of its type into the receiving block,
and the length at most the count times the largest payload of the type; the caps per block
(`Δ_F |Ξ_g|` on the counts from, and into, every block); the totals of each kind at most
`cnt^max`, `len^max`; and `Σ_k 2^k cnt_k ≤ 4^{ℓ_0} 𝔡 |V(Γ)|`. Subtotals lie in `[0, subB]` (the
format of outer data, proof of `enc:parameters-fixed`). -/
def Admissible (B : ℕ) (X : Expo.Cand (nV x)) (o : (Lsys x C X).OuterData) : Prop :=
  (∀ g i, 0 ≤ o.sub g i ∧ o.sub g i ≤ subB x C) ∧
  (∀ γ : (Lsys x C X).Chan, o.cnt γ ≤ potCells x γ.1.1 γ.1.2.1 γ.1.2.2 ∧
    o.len γ ≤ o.cnt γ * maxPay x C γ.1.2.2) ∧
  (∀ g : Fin (J x), ∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => γ.1.1 = g), o.cnt γ ≤
      ΔF x B * blkSize x g) ∧
  (∀ g : Fin (J x), ∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => γ.1.2.1 = g), o.cnt γ ≤
      ΔF x B * blkSize x g) ∧
  (∀ κ : Fin 3,
    ∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => kindOf γ.1.2.2 = κ), o.cnt γ ≤
      cntMax x κ ∧
    ∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => kindOf γ.1.2.2 = κ), o.len γ ≤
      lenMax x C κ) ∧
  ∑ γ : (Lsys x C X).Chan, (match γ.1.2.2 with | some (some kk) => 2 ^ (kk : ℕ) | _ => 0) *
      o.cnt γ ≤ 4 ^ ℓ0 x * dd x * nV x

variable (x C) in
/-- The admissible outer data of `ℒ_{F,𝔛}`, a finite set. -/
def admSet (B : ℕ) (X : Expo.Cand (nV x)) : Finset ((Lsys x C X).OuterData) :=
  ((Finset.univ : Finset ((Fin (J x) → Fin 4 → Fin (subB x C + 1)) ×
      ((Lsys x C X).Chan → Fin (cntMax x 0 + cntMax x 1 + cntMax x 2 + 1)) ×
      ((Lsys x C X).Chan → Fin (lenMax x C 0 + lenMax x C 1 + lenMax x C 2 + 1)))).image
    fun t => (⟨fun g i => ((t.1 g i : ℕ) : ℤ), fun γ => t.2.1 γ, fun γ => t.2.2 γ⟩ :
      (Lsys x C X).OuterData)).filter (Admissible x C B X)

/-- Statuses from `Fin 4`. -/
def st4 (i : Fin 4) : Expo.Status :=
  if (i : ℕ) = 0 then .none else if (i : ℕ) = 1 then .bit false else if (i : ℕ) = 2 then .bit true
  else .conflict

variable (x C) in
/-- Raw candidates: hosts, masses, flags, cut edges (weight, rank, endpoints, endpoint hosts),
compressed edges (host, ends, weight, rank), statuses per vertex and digit. -/
abbrev RawCand := Finset (Fin (nV x)) × (Fin (nV x) → Fin (nV x + 1)) × (Fin (nV x) → Bool) ×
  Finset (Fin (D x C + 2) × Fin (M1 x) × Fin (nV x) × Fin (nV x) × Fin (nV x) × Fin (nV x)) ×
  Finset (Fin (nV x) × Fin (nV x) × Fin (nV x) × Fin (D x C + 2) × Fin (M1 x)) ×
  (Fin (nV x) → Fin (D x C) → Fin 4)

variable (x C) in
/-- The candidate of a raw candidate, normalised (masses `0` and flags `small` outside the hosts,
statuses `none` outside the terminals and digits `[D]`), so that a candidate is determined by
its listed data. -/
def toCand (r : RawCand x C) : Expo.Cand (nV x) :=
  let cuts : Finset (Expo.CutRec (nV x)) := r.2.2.2.1.image fun c =>
    ⟨toLex ((c.1 : ℕ), (c.2.1 : ℕ)), c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2⟩
  let terms := cuts.image Expo.CutRec.u ∪ cuts.image Expo.CutRec.v
  { hosts := r.1
    hmass := fun h => if h ∈ r.1 then r.2.1 h else 0
    exposed := fun h => decide (h ∈ r.1) && r.2.2.1 h
    cuts := cuts
    comps := r.2.2.2.2.1.image fun c =>
      ⟨c.1, c.2.1, c.2.2.1, toLex ((c.2.2.2.1 : ℕ), (c.2.2.2.2 : ℕ))⟩
    status := fun t j => if h : t ∈ terms ∧ 1 ≤ j ∧ j ≤ D x C then
      st4 (r.2.2.2.2.2 t ⟨j - 1, by omega⟩) else .none }

/-- A candidate is *of bounded format*: at most `8|V(Γ)|/B_e + 1` hosts, one cut edge fewer than
hosts, cut and compressed edges listed once each as `u < v` (the format of `Expo.extData`), every
compressed edge hosted by a host and carrying one label, and for every host with `t` distinct
terminals at it, its compressed tree is a tree with at most `2t - 1` vertices if `t ≥ 1` and empty
if `t = 0`. -/
def BoundedFmt (X : Expo.Cand (nV x)) : Prop :=
  X.hosts.card * Be x ≤ 8 * nV x + Be x ∧ X.cuts.card + 1 = X.hosts.card ∧
  (∀ cr ∈ X.cuts, cr.u < cr.v) ∧
  (∀ cr ∈ X.comps, cr.host ∈ X.hosts ∧ cr.u < cr.v) ∧
  (∀ cr ∈ X.comps, ∀ cr' ∈ X.comps, cr.host = cr'.host → cr.u = cr'.u → cr.v = cr'.v → cr = cr') ∧
  ∀ h ∈ X.hosts,
    let Tm := termsAt X h
    let E := X.comps.filter fun cr => cr.host = h
    let V := Tm ∪ E.image Expo.CompRec.u ∪ E.image Expo.CompRec.v
    (Tm = ∅ → E = ∅) ∧
    (Tm.Nonempty → Asm.IsTreeOn (SimpleGraph.fromRel fun a b => ∃ cr ∈ E, cr.u = a ∧ cr.v = b) V ∧
      V.card ≤ 2 * Tm.card - 1)

variable (x C) in
/-- The candidates of bounded format (normalised, with masses at most `|V(Γ)|`, priorities of
weight at most `D + 1` and rank below `M_1`): a finite set. -/
def candSet : Finset (Expo.Cand (nV x)) :=
  ((Finset.univ : Finset (RawCand x C)).image (toCand x C)).filter BoundedFmt

variable (x C) in
/-- Outer indices `o = (𝔛, o')`. -/
abbrev OuterIdx := Σ X : Expo.Cand (nV x), (Lsys x C X).OuterData

variable (x C) in
/-- **The outer indices** (of every class and case): a candidate of bounded format and admissible
outer data of `ℒ_{F,𝔛}`. -/
def outerSet (B : ℕ) : Finset (OuterIdx x C) := (candSet x C).sigma (admSet x C B)

/-- The total over the blocks of coordinate `i` of the subtotals of an outer index (`0` grade, `1`
exponent, `2` negative signs, `3` local free count). -/
def subTot (o : OuterIdx x C) (i : Fin 4) : ℤ := ∑ g : Fin (J x), o.2.sub g i

variable (x C) in
/-- The outer index is *kept* for class `F` and case `(σ, E)` (`s = true`: `σ = -1`): `𝔛` passes
(E), and the subtotals of `o'` have total grade at most `R_1`, total exponent `E`, a number of
negative signs of parity `1[σ = -1]`, and total local free count `F - F_ext(𝔛)`. -/
def Kept (F : ℕ) (s : Bool) (E : ℕ) (o : OuterIdx x C) : Prop :=
  o.1.E (Be x) (D x C) ∧
  subTot o 0 ≤ R1 x C ∧ subTot o 1 = E ∧ subTot o 2 % 2 = (if s then 1 else 0) ∧
  subTot o 3 = (F : ℤ) - o.1.Fext (D x C)

variable (x C) in
/-- `𝒬_o = 𝒬_{o'}(ℒ_{F,𝔛})` (`enc:def-instances`). -/
def Qo (o : OuterIdx x C) : YInst := (Lsys x C o.1).inst o.2

/-! ### Statements of F.3 -/

/-- **The claims of `enc:def-blocks-fixed`**. Tier **M**. There are `O(N)` cells, every block has
`O(N^{3/4})` cells. (That the parts of each sort have sizes differing by at most one is a
property of the construction `part`, not part of the claim.) -/
def EncBlocksFixedM : Prop :=
  ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ x : RedInput, PFHyp B C x →
    (Fintype.card (Cell x) : ℝ) ≤ c * (x.Nfix + 1) ∧
    ∀ g : Fin (J x), (blkSize x g : ℝ) ≤ c * ((x.Nfix : ℝ) + 1) ^ ((3 : ℝ) / 4)

/-- The fields, the tree and the codes given by primary fields at the vertices: digit and bit of
item `ε` at the port of its first end, bound records at the anchors, `T` the copy edges and the
edges with membership `1` at their designated end, the code of an edge at its designated end. -/
def primData (pr : Fin (nV x) → Prim x C) :
    Fields x C × Finset (Fin (M1 x)) × (Fin (M1 x) → Option (CodeT x)) :=
  (⟨fun i => (pr (port x i false)).own.j, fun i => (pr (port x i false)).own.b,
      fun v => (pr (anchor x v)).bdm, fun v => (pr (anchor x v)).bdp⟩,
    Finset.univ.filter (fun e => IsCopy x e ∨ (pr (ends x e).1).own.mb),
    fun e => (pr (ends x e).1).own.code)

/-- The payloads received at `v` on *edge* links, from raw vertex values. -/
def rcEz (z : Fin (nV x) → Prim x C × Comp x C) (v : Fin (nV x)) (e : Fin (M1 x)) :
    Option (List Bool) :=
  if ¬ IsCopy x e ∧ (ends x e).2 = v then some (payWord C e (z (ends x e).1).1.own) else none

/-- The payloads received at `v` on *assembly* links, from raw vertex values: (sender, type, node
word) for every `w` with `ptr_w = (v, k)` (a potential link). -/
def rcAz (z : Fin (nV x) → Prim x C × Comp x C) (v : Fin (nV x)) :
    Finset (Fin (nV x) × ℕ × List Bool) :=
  ((Finset.univ : Finset (Fin (Kmax x + 1) × Fin (nV x))).filter fun q =>
      LinkOK x (.inr (.inr (q.1, q.2, v))) ∧ (z q.2).2.ptr = some (v, q.1)).image fun q =>
    (q.2, (q.1 : ℕ), nodeWord x q.2 ((z q.2).2.out q.2) (z q.2).2.recs)

/-- **enc:tree-part** (tree part), for the copy graph of the fixed graph. Tier **M**. Let `𝔛` be a
candidate passing (E).
(i) If vertex values pass (C5)-(C7) at every vertex, then, for the fields, edge set and codes of
their primary fields: `T` is a spanning tree (containing the copy edges), `𝔛 = 𝔛(𝔣, T)`, `(𝔣, T)` is
pin-consistent, every evaluation check of a code holds with the names `ν_{T,e}`, and
`F_h = F_loc(Π_h)` at every host `h`.
(ii) If primary fields (of the format of their vertices) satisfy these conclusions, exactly one
value of the computed fields at the vertices passes (C5)-(C7); it has the assembly data of
`enc:assembly-fixed` (`Asm.canon`) and `F_h = F_loc(Π_h)` at hosts, `F_v = 0` elsewhere. (The copies,
records and stored records are determined by the checks.) The variant for the copy graphs
`Γ(𝔟, 𝔯)` of Part G is not stated here.

Formal: `𝔛` ranges over the candidates of the enumerated format (`candSet`: normalised, cut and
compressed edges once each as `u < v`, compressed edges hosted by hosts with one label each). The
paper reads candidates as unordered lists of their data; the format makes `𝔛 = 𝔛(𝔣, T)` a
statement about the listed data. -/
def EncTreePartM : Prop :=
  ∀ (B C : ℕ) (x : RedInput), PFHyp B C x → ∀ X ∈ candSet x C, X.E (Be x) (D x C) →
    (∀ zv : (v : Fin (nV x)) → VVal (C := C) v,
      (∀ v, VChecks567 x C X v (zv v).1.1 (zv v).1.2 (rcEz (fun w => (zv w).1) v)
        (rcAz (fun w => (zv w).1) v)) →
      let d := primData (fun v => (zv v).1.1)
      d.2.1 ∈ STC x ∧ X = Xof d.1 d.2.1 ∧ PinCons d.1 d.2.1 ∧
      (∀ e ∉ d.2.1, ∀ cd, d.2.2 e = some cd →
        cd.1.check (wν x) (νF x C d.1 d.2.1 e (ends x e).1) ∧
        cd.1.check (wν x) (νF x C d.1 d.2.1 e (ends x e).2)) ∧
      ∀ h ∈ X.hosts, ((zv h).1.2.Fv : ℕ) = Expo.Floc (frame d.1) (gr x d.2.1) (Be x) (D x C)
        (Expo.pieceOf (frame d.1) (gr x d.2.1) (Be x) h)) ∧
    ∀ pr : Fin (nV x) → Prim x C, (∀ v, PrimShape v (pr v)) →
      let d := primData pr
      d.2.1 ∈ STC x → X = Xof d.1 d.2.1 → PinCons d.1 d.2.1 →
      (∀ e ∉ d.2.1, ∀ cd, d.2.2 e = some cd →
        cd.1.check (wν x) (νF x C d.1 d.2.1 e (ends x e).1) ∧
        cd.1.check (wν x) (νF x C d.1 d.2.1 e (ends x e).2)) →
      let Good : (Fin (nV x) → Comp x C) → Prop := fun cp =>
        (∀ v, CompShape v (cp v)) ∧ ∀ v, VChecks567 x C X v (pr v) (cp v)
          (rcEz (fun w => (pr w, cp w)) v) (rcAz (fun w => (pr w, cp w)) v)
      (∃! cp, Good cp) ∧
      ∀ cp, Good cp → ∀ v,
        let ad := Asm.canon (frame d.1) (gr x d.2.1) (ℓ0 x) (Be x)
        (cp v).act = ad.act v ∧ (cp v).S = ad.S v ∧
        (cp v).ptr.map (fun q => (q.1, (q.2 : ℕ))) = ad.ptr v ∧
        ((cp v).Fv : ℕ) = if v ∈ X.hosts then Expo.Floc (frame d.1) (gr x d.2.1) (Be x) (D x C)
          (Expo.pieceOf (frame d.1) (gr x d.2.1) (Be x) v) else 0

/-- **enc:bijection-fixed** (bijection, fixed graph). Tier **M**. For every class `F`, case
`(σ, E)` and `A : {0,1}^U → ℤ_{≥0}`: `N_{σ,E}(A) = Σ_o Z(𝒬_o^A)` over the kept outer indices of that
class and case (with the naming `ν` of F.3), and each summand is a nonnegative integer. -/
def EncBijectionFixedM : Prop :=
  ∀ (B C : ℕ) (x : RedInput), PFHyp B C x → ∀ (F : ℕ) (s : Bool) (E : ℕ)
    (A : (Fin (k x) → Bool) → ℕ),
    (Ncount (C := C) x F s E (νF x C) A : ℤ) =
      ∑ o ∈ (outerSet x C B).filter (Kept x C F s E), (Qo x C o).ZA A ∧
    ∀ o ∈ outerSet x C B, 0 ≤ (Qo x C o).ZA A

variable (x C) in
/-- A bit length of a local value: the fields of `tab:enc-fields-F` in their widths (the stored
node as its node word). -/
def lvBits : (δ : Cell x) → LV x C δ → ℕ
  | .inl v, z =>
    let p := (z : VVal (C := C) v).1.1
    let c := z.1.2
    dB x C + 2 + ((p.own.code.map fun cd => cd.1.bits (wν x)).getD 0) + 2 * dB x C +
      ((c.copy.map fun w => w.toL.length).getD 0) + c.rcd.toL.length + 1 +
      (nodeWord x v c.S c.recs).length + (wν x + Nat.clog 2 (Kmax x + 2)) +
      Nat.clog 2 (D x C * Be x + 2)
  | .inr (.inl _), _ => 0
  | .inr (.inr _), _ => 2

/-- **enc:payload-fixed** (payload per cell, fixed graph). Tier **M**. For every outer index, the
local values of every cell and the payload of every link have at most `W_F = O(ℓ³)` bits; in every
locally valid term a cell sends at most one link of each kind (*edge*, *outcome*, assembly with all
`k` together) and receives at most `3` *edge*, `max{B,2}²` *outcome` and `4^{ℓ_0}` assembly links. -/
def EncPayloadFixedM : Prop :=
  ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ x : RedInput, PFHyp B C x →
    (∀ δ (z : LV x C δ), (lvBits x C δ z : ℝ) ≤ c * ((ellR x : ℝ) ^ 3 + 1)) ∧
    (∀ (ψ : Link x) (z : LV x C (snd x ψ)),
      ((((pay x C ψ z).map List.length).getD 0 : ℕ) : ℝ) ≤ c * ((ellR x : ℝ) ^ 3 + 1)) ∧
    ∀ X ∈ candSet x C, ∀ t : (Lsys x C X).Term, (Lsys x C X).Valid t → ∀ δ : Cell x,
      (∀ κ : Fin 3, (Finset.univ.filter fun ψ : Link x => snd x ψ = δ ∧ kindOf (ty x ψ) = κ ∧
        ((Lsys x C X).pay ψ (t ((Lsys x C X).snd ψ))).isSome).card ≤ 1) ∧
      (Finset.univ.filter fun ψ : Link x => rcv x ψ = δ ∧ kindOf (ty x ψ) = 0).card ≤ 3 ∧
      (Finset.univ.filter fun ψ : Link x => rcv x ψ = δ ∧ kindOf (ty x ψ) = 1).card ≤
        max B 2 ^ 2 ∧
      (Finset.univ.filter fun ψ : Link x => rcv x ψ = δ ∧ kindOf (ty x ψ) = 2 ∧
        ((Lsys x C X).pay ψ (t ((Lsys x C X).snd ψ))).isSome).card ≤ 4 ^ ℓ0 x

/-- **enc:parameters-fixed** (parameters, fixed graph). Tier **M**. Every kept `𝒬_o`, read over
`ℤ/2^Kℤ`, is an instance as in lem:network with `s = O((Nλ² + λμ')/log(2λ))` variables, scopes of
`d ≤ N^{3/4} W_F ℓ^{O(1)}` variables, `p = (n0 + μ')^{O(1)}` constraints, the variables `y_u` and the
scopes as in (F2) (every `y_u` in exactly one scope, every other variable in exactly two); and the
outer indices take `O(N/ℓ + N^{1/2} λ log(N + μ'))` bits (their number is at most `2` to that). The
entry exponent `β` (time) is part of the T statement `EncReductionFixedT` (batch 5). -/
def EncParametersFixedM : Prop :=
  ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ x : RedInput, PFHyp B C x →
    (∀ (F : ℕ) (s : Bool) (E : ℕ), ∀ o ∈ outerSet x C B, Kept x C F s E o →
      (Qo x C o).nY = k x ∧ (Qo x C o).TwoScopes ∧
      ((Qo x C o).nX : ℝ) ≤ c * (((x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ') /
        Real.logb 2 (2 * (x.lamR : ℝ)) + 1) ∧
      (∀ cc ∈ (Qo x C o).cons, (cc.scope.card : ℝ) ≤
        c * ((x.Nfix : ℝ) + 1) ^ ((3 : ℝ) / 4) * ((ellR x : ℝ) + 1) ^ c) ∧
      ((Qo x C o).cons.length : ℝ) ≤ c * ((x.I0.n0 : ℝ) + x.μ' + 1) ^ c) ∧
    ((outerSet x C B).card : ℝ) ≤ (2 : ℝ) ^ (c * ((x.Nfix : ℝ) / ellR x +
      Real.sqrt x.Nfix * x.lamR * Real.logb 2 ((x.Nfix : ℝ) + x.μ' + 2) + 1))

end PF

/-! ## §4 The explicit reduction of Part F and `enc:reduction-fixed` -/

namespace RedF

open PF

/-! ### Descriptions -/

/-- The Elias gamma code of `q + 1` (self-delimiting). -/
def gamma (q : ℕ) : Word :=
  List.replicate (Nat.size (q + 1) - 1) false ++ natBits (Nat.size (q + 1)) (q + 1)

/-- A list of numbers as a word: its length, then its entries, each in `gamma`. -/
def listCode (l : List ℕ) : Word := gamma l.length ++ l.flatMap gamma

/-- An integer as a number (`0, -1, 1, -2, … ↦ 0, 1, 2, 3, …`). -/
def zig (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

/-- A rational as two numbers. -/
def serQ (q : ℚ) : List ℕ := [zig q.num, q.den]

/-- The data of an input as numbers: `n0`, the domains, the comparisons, every further constraint
as its scope and its table on the box of its scope, `U` and `μ'`. -/
def serX (x : RedInput) : List ℕ :=
  [x.I0.n0] ++ List.ofFn x.I0.lo ++ List.ofFn x.I0.hi ++ [x.I0.m0] ++
  x.I0.cmp.flatMap (fun c => [(c.x : ℕ), (c.x' : ℕ), if c.strict then 1 else 0]) ++ [x.I0.r] ++
  x.I0.further.flatMap (fun c => [c.scope.card] ++ (c.scope.sort (· ≤ ·)).map Fin.val ++
    (scopeBox c.scope x.I0.lo x.I0.hi).toList.flatMap fun a => serQ (c.f a)) ++
  [x.U.card] ++ (x.U.sort (· ≤ ·)).map Fin.val ++ [x.μ']

/-- A status as a number. -/
def stNum : Expo.Status → ℕ
  | .none => 0
  | .bit false => 1
  | .bit true => 2
  | .conflict => 3

/-- A candidate as numbers: hosts with masses and flags, cut edges, compressed edges, and the
statuses of the terminals at the digits `1, …, D`. -/
def serCand {nn : ℕ} (D : ℕ) (X : Expo.Cand nn) : List ℕ :=
  [X.hosts.card] ++ (X.hosts.sort (· ≤ ·)).flatMap (fun h : Fin nn =>
    [(h : ℕ), X.hmass h, if X.exposed h then 1 else 0]) ++
  [X.cuts.card] ++ X.cuts.toList.flatMap (fun e =>
    [(ofLex e.prio).1, (ofLex e.prio).2, e.u, e.v, e.hu, e.hv]) ++
  [X.comps.card] ++ X.comps.toList.flatMap (fun e =>
    [(e.host : ℕ), e.u, e.v, (ofLex e.label).1, (ofLex e.label).2]) ++
  (X.terms.sort (· ≤ ·)).flatMap fun t : Fin nn => (List.range' 1 D).map fun j => stNum (X.status t j)

/-- Outer data as numbers: the subtotals per block and coordinate, then count and length per
channel (in a fixed order of the channels). -/
def serOuter (x : RedInput) (C : ℕ) (X : Expo.Cand (nV x)) (o : (Lsys x C X).OuterData) : List ℕ :=
  (List.finRange (J x)).flatMap (fun g => (List.finRange 4).map fun i : Fin 4 => zig (o.sub g i)) ++
  (Finset.univ : Finset (Lsys x C X).Chan).toList.flatMap fun γ => [o.cnt γ, o.len γ]

/-- The descriptions output by the reduction: the instance of *Small `N`*, `𝒬_∅` (with `k`
variables `y_u`), and `𝒬_o` (by the input and the outer index). -/
inductive Desc (C : ℕ) where
  | small (x : RedInput)
  | empty (k : ℕ)
  | inst (x : RedInput) (o : OuterIdx x C)

/-- **The description word** of a description. -/
def codeD {C : ℕ} : Desc C → Word
  | .small x => gamma 0 ++ listCode (serX x)
  | .empty k => gamma 1 ++ gamma k
  | .inst x o => gamma 2 ++ listCode (serX x) ++ listCode (serCand (D x C) o.1) ++
      listCode (serOuter x C o.1 o.2)

/-- The descriptions that the reduction outputs: canonical inputs, outer indices. -/
def DescOK (B C : ℕ) : Desc C → Prop
  | .small x => x.I0.Canonical
  | .empty _ => True
  | .inst x o => x.I0.Canonical ∧ o ∈ outerSet x C B

/-- **The instance of *Small `N`***: the variables `y_u` and one constraint on all of them whose
value at `a ∈ {0,1}^U` is the number of assignments `φ` of `𝓘_0` with `φ|_U = a` and all constraints
equal to `1`. -/
def smallInst (x : RedInput) : YInst where
  nX := x.U.card
  nY := x.U.card
  y := id
  cons := [⟨Finset.univ, fun b => ((x.I0.assignments.filter fun a =>
    x.restrictU a = (fun i => b ⟨i, Finset.mem_univ _⟩) ∧ x.I0.weight a = 1).card : ℤ)⟩]

/-- The instance of a description. -/
def build {C : ℕ} : Desc C → YInst
  | .small x => smallInst x
  | .empty k => NF.qEmpty k
  | .inst x o => Qo x C o

/-- **The decoder** of the reduction: the instance of the description (among those the reduction
outputs) with the given word; `𝒬_∅` with no variable for other words. -/
def decF (B C : ℕ) (w : Word) : YInst :=
  if h : ∃ d : Desc C, DescOK B C d ∧ codeD d = w then build h.choose else NF.qEmpty 0

/-! ### The reduction -/

/-- The canonical version of an input (`OrderInst.canon`; same domains, comparisons, tables on the
boxes, `U` and `μ'`). -/
def canonX (x : RedInput) : RedInput := ⟨x.I0.canon, x.U, x.μ'⟩

/-- `K` of *Small `N`*: `μ' + ⌈N_* log₂(N_*^C + 2)⌉`. -/
def Ksmall (C Nstar : ℕ) (x : RedInput) : ℕ :=
  x.μ' + ⌈(Nstar : ℝ) * Real.logb 2 ((Nstar : ℝ) ^ C + 2)⌉₊

/-- The pairs of class `F`: for every case `(σ, E)`, `σ = ±1`, `0 ≤ E ≤ E_1`, and every outer index
`o` (in a fixed order), `(𝒬_o, σ 2^{-E})` if `o` is kept and `(𝒬_∅, 0)` otherwise. -/
def pairsF (B C : ℕ) (x : RedInput) (F : ℕ) : List (Word × ℚ) :=
  [false, true].flatMap fun s => (List.range (E1 x C + 1)).flatMap fun E =>
    (outerSet x C B).toList.map fun o =>
      if Kept x C F s E o then (codeD (Desc.inst x o), sgn s / 2 ^ E)
      else (codeD (C := C) (Desc.empty (k x)), 0)

/-- **The explicit reduction of Part F** (proof of `enc:reduction-fixed`), for `B`, `C` and the
constant `N_*`, on the canonical version `x'` of the input: if `n0 = 0` and `μ' = 0` (then
`A = 0` and `Z_A(𝓘_0) = 0`), `K = 1` and no class (see the file header); if `N < N_*`, one class `F = 0` with the
one pair of *Small `N`* (coefficient `1`, `K = μ' + ⌈N_* log₂(N_*^C+2)⌉`); otherwise, if the normal
form is not defined or a domain is empty, `K` of F.2 and no class; otherwise `K` of F.2 and the
classes `F = 0, …, D|V(Γ)|` with the pairs `pairsF`. -/
def redF (B C Nstar : ℕ) (x : RedInput) : FixedOut :=
  let x' := canonX x
  if x.I0.n0 = 0 ∧ x.μ' = 0 then ⟨1, []⟩
  else if x.Nfix < Nstar then ⟨Ksmall C Nstar x, [(0, [(codeD (C := C) (Desc.small x'), 1)])]⟩
  else if ¬ NF.Defined x' ∨ ∃ v, x'.I0.hi v < x'.I0.lo v then ⟨Kf x' C, []⟩
  else ⟨Kf x' C, (List.range (D x' C * nV x' + 1)).map fun F => (F, pairsF B C x' F)⟩

/-- **The classes of the proof of `enc:reduction-fixed`**: `F(𝔣, T) ≤ D |V(Γ)|` (every `T_{>j}` has at
most `|V(Γ)|` components), so `S_F = 0` for larger `F`. Tier **M**. -/
def ProofClassesM : Prop :=
  ∀ (x : RedInput) (C : ℕ) (𝔣 : Fields x C) (T : Finset (Fin (M1 x))), Fcount 𝔣 T ≤ D x C * nV x

/-- **`enc:reduction-fixed` for the explicit reduction of Part F** (proof of `enc:reduction-fixed`).
Tier **R**. For fixed `B, C ≥ 1` there is `N_0` such that for every `N_* ≥ N_0` the reduction
`redF B C N_*` with the decoder `decF B C` has the properties of `enc:reduction-fixed`
(`Batch5.Enc.FixedSpec`): the identity `enc:eq-fixed`, `0 ≤ Z(𝒬^A) < 2^K`, dyadic coefficients,
(F1), (F2). The paper's `N_*` is "a constant depending only on `B` and `C`"; the statement says
that every large enough choice works. -/
def EncReductionFixedExplicit : Prop :=
  ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ N0 : ℕ, ∀ Nstar : ℕ, N0 ≤ Nstar →
    FixedSpec B C (decF B C) (redF B C Nstar)

end RedF

end

end PaperII.Batch7
