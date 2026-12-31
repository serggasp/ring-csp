/-
Paper II (`../paper/main.tex`, Appendix A, Part G, lines 7638-7889 and 8426-8657 of the
working tree of 2026-12-29): draft statements of batch 8, part c: the instance data of Part G read
off a reduction input, the copy graph of a record (`enc:def-copy`), the record identity, locality
and sizes, final terms and the rounding identity.

Statements only. Tier **M** throughout. Nothing here depends on `TandonHyp`.

| Label | Statements | Tier |
|---|---|---|
| (wiring) | `G.keyData`, `G.testsD`, `G.params` (definitions) | – |
| enc:def-copy | `G.CopyData`, `G.copyData`, `G.CopyData.Fields`, `.frame`, `.PinCons`, `.Fcount`, `.Tstar`, `.STC`, `G.varpiG`, `G.aUG`, `G.Vpot` (definitions) | – |
| enc:record-identity | `G.RecordIdentityM` | M |
| enc:locality | `G.LocalityM` | M |
| enc:def-terms (final part) | `G.FinalTerm`, `.Cond`, `.Valid`, `.case`, `G.Nfin` (definitions) | – |
| enc:final-sum | `G.FinalSumM` | M |

Part F objects (`Batch7.PF`): `G.testsD`, `G.RelG`, `G.relOfG` are abbreviations of
`Batch7.PF.tests`, `Batch7.PF.Rel`, `Batch7.PF.relOf`. The copy graph is rebuilt for a general list
of items with masses and intervals (`G.CopyData`, following `Batch7.PF` construction for
construction: vertex and edge numbering, `pred`, `ends`, fields, weights, priorities, pins, Kruskal
tree), since the objects of `Batch7.PF` are indexed by the reduction input and describe the copy
graph of the items of `𝓘_1`, whereas Part G needs the copy graph of the items of a record.

Modelling choices.
1. *Items.* The items of `Γ(𝔟,𝔯)` are the test pairs (in the order of `NF.testPairs`), then the
   retained arcs of `𝔯` in increasing order of their identifiers `(i, ρ, y, k)` (lexicographic,
   rules ordered own, list, guard, thr). As in `Batch7.PF`, the ports of a task come in increasing
   order of their vertex numbers, so the copy path of a task is: the anchor, the permanent ports,
   the hosted ports in the order of their identifiers.
2. *Masses.* `Expo.Frame` masses: `1` on anchors and permanent ports, `4^i` on the ports of a
   retained arc of level `i`.
3. *Vertex names.* The vertex names of `w_ν^G` bits are the indices in a fixed order of
   `V^pot(𝔟)` (`G.Vpot`, an explicit `Finset`); the naming of the tree tests is any naming
   (`IsNamingG`) of that width, as in `Batch7.PF.IsNaming`.
4. `A` has values in `ℕ` (as in `RedInput.ZA`).
-/
import PaperII.Spec.Batch8b
import PaperII.Spec.Batch7

namespace PaperII.Batch8

namespace G

open Finset RingCSPSpec PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

/-! ## The instance data of Part G for a reduction input -/

section Wiring

variable (x : RedInput) (C : ℕ)

/-- The destinations of the test pairs: a constraint of `𝓘_1` that is not a comparison (by index
in `(NF.I1 x).further`), or an element of `U` (by index). -/
abbrev DestG := Fin (NF.I1 x).further.length ⊕ Fin x.U.card

/-- The test pairs with their destinations, in the order of `NF.testPairs`: `Batch7.PF.tests`. -/
abbrev testsD : List (Fin (NF.nT x) × Fin (NF.nT x) × DestG x) := Batch7.PF.tests x

/-- **The key data of Part G** for `𝓘_1`: `n = 2n0 + 1` tasks, `D_val`, `D_ι`, the tie rank
`NF.tieRank`, the domains of `𝓘_1`, the arcs of the comparisons of `𝓘_1`, and the test pairs. -/
def keyData : KeyData where
  n := NF.nT x
  Dval := NF.Dval x C
  Dι := NF.Diota x
  ι := NF.tieRank x
  lo := NF.lo1 x
  hi := NF.hi1 x
  arcs := ((NF.cmp1 x).map fun c => (c.x, c.x')).toFinset
  tests := (testsD x).map fun t => (t.1, t.2.1)

/-- `N = n0 + r` and the parameters of Part G: `GParams.std ℓ(N) N`. -/
def params : GParams := GParams.std (ell (x.Ngen)) (x.Ngen)

end Wiring

/-! ## enc:def-copy: the copy graph for general items -/

/-- The data of a copy graph: `n` tasks, digits `D` with `D_val`, the tie rank, the intervals
`[α_v, ω_v]` (natural numbers), the items (pairs of tasks), the number `nPerm` of permanent
items (which come first) and the masses of the items' ports. -/
structure CopyData where
  /-- Tasks. -/
  n : ℕ
  /-- `D`. -/
  D : ℕ
  /-- `D_val`. -/
  Dval : ℕ
  /-- The tie rank. -/
  ι : Fin n → ℕ
  /-- `α_v`. -/
  α : Fin n → ℕ
  /-- `ω_v`. -/
  ω : Fin n → ℕ
  /-- The items. -/
  items : List (Fin n × Fin n)
  /-- The number of permanent items (test pairs). -/
  nPerm : ℕ
  /-- The mass of the ports of an item. -/
  mass : ℕ → ℕ

/-- The three relations `<`, `=`, `>`: `Batch7.PF.Rel`. -/
abbrev RelG := Batch7.PF.Rel

/-- The relation of two integers: `Batch7.PF.relOf`. -/
abbrev relOfG (p q : ℤ) : RelG := Batch7.PF.relOf p q

namespace CopyData

variable (G : CopyData)

/-- The number of items. -/
abbrev nI : ℕ := G.items.length

/-- `|V(Γ)| = n + 2 nI`: the anchor of `v` is `v`, the ports of item `i` are `n + 2i`, `n + 2i + 1`. -/
abbrev nV : ℕ := G.n + 2 * G.nI

/-- `|E(Γ)| = 3 nI + n - 1`: copy edges `p < 2 nI`, item edges `2 nI + i`, dummy edges `3 nI + v`. -/
abbrev M1 : ℕ := 3 * G.nI + (G.n - 1)

lemma nV_eq : G.nV = G.n + 2 * G.nI := rfl

lemma M1_eq : G.M1 = 3 * G.nI + (G.n - 1) := rfl

/-- The task of a vertex. -/
def task (y : Fin G.nV) : Fin G.n :=
  if h : (y : ℕ) < G.n then ⟨y, h⟩
  else
    let i : Fin G.nI := ⟨(y - G.n) / 2, by have := y.2; have := G.nV_eq; omega⟩
    if (y - G.n) % 2 = 0 then (G.items.get i).1 else (G.items.get i).2

/-- The anchor `v°`. -/
def anchor (v : Fin G.n) : Fin G.nV := ⟨v, by have := v.2; have := G.nV_eq; omega⟩

/-- The port of item `i` at its first (`false`) or second (`true`) end. -/
def port (i : Fin G.nI) (s : Bool) : Fin G.nV :=
  ⟨G.n + 2 * i + (if s then 1 else 0), by have := i.2; have := G.nV_eq; split <;> omega⟩

/-- The predecessor of a port on the copy path of its task. -/
def pred (y : Fin G.nV) : Fin G.nV :=
  let s := univ.filter fun y' : Fin G.nV => G.n ≤ y' ∧ y' < y ∧ G.task y' = G.task y
  if h : s.Nonempty then s.max' h else G.anchor (G.task y)

/-- The ends of an edge (the first is the designated end of item and dummy edges). -/
def ends (e : Fin G.M1) : Fin G.nV × Fin G.nV :=
  if h : (e : ℕ) < 2 * G.nI then
    (G.pred ⟨G.n + e, by have := G.nV_eq; omega⟩, ⟨G.n + e, by have := G.nV_eq; omega⟩)
  else if h' : (e : ℕ) < 3 * G.nI then
    (G.port ⟨e - 2 * G.nI, by omega⟩ false, G.port ⟨e - 2 * G.nI, by omega⟩ true)
  else
    (⟨e - 3 * G.nI, by have := e.2; have := G.nV_eq; have := G.M1_eq; omega⟩,
      ⟨e - 3 * G.nI + 1, by have := e.2; have := G.nV_eq; have := G.M1_eq; omega⟩)

/-- Copy edges. -/
def IsCopy (e : Fin G.M1) : Prop := (e : ℕ) < 2 * G.nI

/-- The graph of an edge set. -/
def gr (T : Finset (Fin G.M1)) : SimpleGraph (Fin G.nV) :=
  SimpleGraph.fromRel fun u v => ∃ e ∈ T, G.ends e = (u, v)

/-- The copy edges. -/
def copyEdges : Finset (Fin G.M1) := univ.filter G.IsCopy

/-- The edge with given ends. -/
def eid (z : Sym2 (Fin G.nV)) : Option (Fin G.M1) :=
  if h : ∃ e, s((G.ends e).1, (G.ends e).2) = z then some h.choose else none

/-- Digit `j ∈ [D]` (from the most significant). -/
def dig (q j : ℕ) : Bool := NF.digit G.D q j

/-- The first digit in which two numbers differ. -/
def firstDiff (q q' : ℕ) : Option ℕ :=
  (List.range' 1 G.D).find? fun j => G.dig q j != G.dig q' j

/-- Fields: a digit `j_ε` (`Fin D`, digit `j + 1`) and a bit `b_ε` per item, two bound records per
task. -/
structure Fields where
  /-- `j_ε`. -/
  j : Fin G.nI → Fin G.D
  /-- `b_ε`. -/
  b : Fin G.nI → Bool
  /-- `bd^-`. -/
  bdm : Fin G.n → Option (Fin G.D)
  /-- `bd^+`. -/
  bdp : Fin G.n → Option (Fin G.D)

instance : Fintype G.Fields :=
  Fintype.ofEquiv ((Fin G.nI → Fin G.D) × (Fin G.nI → Bool) ×
      (Fin G.n → Option (Fin G.D)) × (Fin G.n → Option (Fin G.D)))
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun f => (f.j, f.b, f.bdm, f.bdp)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {G} (𝔣 : G.Fields)

/-- Allowed bound records. -/
def Fields.Allowed : Prop :=
  ∀ v, (∀ j, 𝔣.bdm v = some j → G.dig (G.α v) (j + 1) = false) ∧
    (∀ j, 𝔣.bdp v = some j → G.dig (G.ω v) (j + 1) = true)

/-- The direction checks: `b_ε = 0` for every non-permanent item (retained arc). -/
def Fields.Dir : Prop := ∀ i : Fin G.nI, G.nPerm ≤ (i : ℕ) → 𝔣.b i = false

/-- Weights: `D + 1` on copy edges, `j_ε` on item edges, `0` on dummy edges. -/
def weight (e : Fin G.M1) : ℕ :=
  if (e : ℕ) < 2 * G.nI then G.D + 1
  else if h' : (e : ℕ) < 3 * G.nI then
    (𝔣.j ⟨e - 2 * G.nI, by omega⟩ : ℕ) + 1 else 0

/-- Priority as a number (weight, then index). -/
def prioN (e : Fin G.M1) : ℕ := weight 𝔣 e * G.M1 + e

/-- Pins (as `Batch7.PF.pins`, with the intervals of `G`). -/
def pins (y : Fin G.nV) : Finset (ℕ × Bool) :=
  if h : (y : ℕ) < G.n then
    let v : Fin G.n := ⟨y, h⟩
    let lim : Option (Fin G.D) → ℕ := fun o => o.elim (G.D + 1) fun j => j + 1
    ((Icc 1 G.D).filter (· < lim (𝔣.bdm v))).image (fun i => (i, G.dig (G.α v) i)) ∪
    ((𝔣.bdm v).elim ∅ fun j => {((j : ℕ) + 1, true)}) ∪
    ((Icc 1 G.D).filter (· < lim (𝔣.bdp v))).image (fun i => (i, G.dig (G.ω v) i)) ∪
    ((𝔣.bdp v).elim ∅ fun j => {((j : ℕ) + 1, false)}) ∪
    ((Icc (G.Dval + 1) G.D).image fun i => (i, G.dig (G.ι v) i))
  else
    let i : Fin G.nI := ⟨(y - G.n) / 2, by have := y.2; have := G.nV_eq; omega⟩
    {((𝔣.j i : ℕ) + 1, if (y - G.n) % 2 = 0 then 𝔣.b i else !𝔣.b i)}

/-- The frame: masses (`1` on anchors, the item's mass on its ports), priorities, pins. -/
def frame : Expo.Frame G.nV where
  mass y := if (y : ℕ) < G.n then 1 else G.mass ((y - G.n) / 2)
  prio z := ((G.eid z).map fun e => toLex (weight 𝔣 e, (e : ℕ))).getD (toLex (0, 0))
  pins := pins 𝔣

/-- `a` (keys `k : Fin n → ℕ`) extends `𝔣`. -/
def Extends (k : Fin G.n → ℕ) : Prop :=
  (∀ i : Fin G.nI, G.firstDiff (k (G.items.get i).1) (k (G.items.get i).2) = some ((𝔣.j i : ℕ) + 1) ∧
      G.dig (k (G.items.get i).1) ((𝔣.j i : ℕ) + 1) = 𝔣.b i) ∧
  ∀ v, G.α v ≤ k v ∧ k v ≤ G.ω v ∧
    G.firstDiff (G.α v) (k v) = (𝔣.bdm v).map (fun j => (j : ℕ) + 1) ∧
    G.firstDiff (G.ω v) (k v) = (𝔣.bdp v).map (fun j => (j : ℕ) + 1)

/-- The relation of an item. -/
def oc (i : Fin G.nI) : RelG :=
  if G.Dval < (𝔣.j i : ℕ) + 1 then .eq else if 𝔣.b i = false then .lt else .gt

variable (G) in
/-- Spanning trees containing the copy edges. -/
def STC : Finset (Finset (Fin G.M1)) :=
  univ.filter fun T => G.copyEdges ⊆ T ∧ (G.gr T).IsTree ∧ T.card + 1 = G.nV

/-- `T_{>j}`. -/
def gt (T : Finset (Fin G.M1)) (j : ℕ) : Finset (Fin G.M1) := T.filter fun e => j < weight 𝔣 e

variable (G) in
/-- Components of an edge set. -/
def comps (S : Finset (Fin G.M1)) : Finset (Finset (Fin G.nV)) :=
  univ.image (Expo.gcomp (G.gr S))

/-- Pin-consistency. -/
def PinCons (T : Finset (Fin G.M1)) : Prop :=
  ∀ j ∈ Icc 1 G.D, ∀ X ∈ G.comps (gt 𝔣 T j), Expo.status (frame 𝔣) X j ≠ Expo.Status.conflict

/-- `F(𝔣, T)`. -/
def Fcount (T : Finset (Fin G.M1)) : ℕ :=
  ∑ j ∈ Icc 1 G.D, ((G.comps (gt 𝔣 T j)).filter fun X =>
    Expo.status (frame 𝔣) X j = Expo.Status.none).card

/-- The Kruskal tree `T*`. -/
def Tstar : Finset (Fin G.M1) :=
  (((List.finRange G.M1).mergeSort fun e e' => decide (prioN 𝔣 e' ≤ prioN 𝔣 e))).foldl
    (fun kept e => if (G.gr kept).Reachable (G.ends e).1 (G.ends e).2 then kept else insert e kept) ∅

/-- `T^{>e}`. -/
def above (T : Finset (Fin G.M1)) (e : Fin G.M1) : Finset (Fin G.M1) :=
  T.filter fun e' => prioN 𝔣 e < prioN 𝔣 e'

end CopyData

section Copy

variable (x : RedInput) (C : ℕ)


/-- The order of identifiers of retained arcs (level, rule, issuer, local position). -/
def ruleIdx : Rule → ℕ
  | .own => 0
  | .list => 1
  | .guard => 2
  | .thr => 3

/-- `e` comes before `e'` in the lexicographic order of identifiers (level, rule, issuer, index), or equals it; nested `toLex` makes every coordinate lexicographic, so the order is total. -/
def ridLe {n : ℕ} (e e' : RArc n) : Bool :=
  decide (toLex (e.lvl, toLex (ruleIdx e.rule, toLex ((e.issuer : ℕ), e.k))) ≤
    toLex (e'.lvl, toLex (ruleIdx e'.rule, toLex ((e'.issuer : ℕ), e'.k))))

/-- The retained arcs of `𝔯` in the order of their identifiers. -/
def retList (b : ExtBranch (keyData x C)) (r : ORec (keyData x C) (params x)) : List (RArc (keyData x C).n) :=
  (retained (P := params x) b r).toList.mergeSort ridLe

/-- **The copy graph data of `Γ(𝔟,𝔯)`** (`enc:def-copy`): the test pairs, then the retained arcs
`tail → head` in the order of identifiers; intervals `[α^𝔟_v, ω^𝔟_v]`; masses `1` for the ports
of test pairs and `4^i` for those of a retained arc of level `i`. -/
def copyData (b : ExtBranch (keyData x C)) (r : ORec (keyData x C) (params x)) : CopyData where
  n := (keyData x C).n
  D := (keyData x C).D
  Dval := (keyData x C).Dval
  ι := (keyData x C).ι
  α v := (αb (params x) b v).toNat
  ω v := (ωb (params x) b v).toNat
  items := (keyData x C).tests ++ (retList x C b r).map fun e => (e.tail, e.head)
  nPerm := (keyData x C).r'
  mass i := if i < (keyData x C).r' then 1 else
    (((retList x C b r)[i - (keyData x C).r']?).map fun e => 4 ^ e.lvl).getD 1

/-- `ϖ(𝔣)` of `Γ(𝔟,𝔯)`: the product over the constraints `c` of `𝓘_1` that are not comparisons of
`f_c` at a value tuple realising the relations of the test pairs of `c` (`0` if none), as in
`Batch7.PF.varpi`; the test pair `t` is the item `t`. -/
def varpiG (b : ExtBranch (keyData x C)) (r : ORec (keyData x C) (params x)) (𝔣 : (copyData x C b r).Fields) : ℚ :=
  ∏ c : Fin (NF.I1 x).further.length,
    let cc := (NF.I1 x).further.get c
    let ts := (List.finRange (testsD x).length).filter fun t => ((testsD x).get t).2.2 = Sum.inl c
    if h : ∃ bb ∈ scopeBox cc.scope (NF.lo1 x) (NF.hi1 x), ∀ t ∈ ts,
        ∀ (h1 : ((testsD x).get t).1 ∈ cc.scope) (h2 : ((testsD x).get t).2.1 ∈ cc.scope),
          ∀ (ht : (t : ℕ) < (copyData x C b r).nI),
            relOfG (bb ⟨_, h1⟩) (bb ⟨_, h2⟩) = CopyData.oc 𝔣 ⟨t, ht⟩
    then cc.f h.choose else 0

/-- `a_U(𝔣)`: `1` at the `i`-th element of `U` exactly if the test pair `(⊥, u_i)` (the item
`r' - |U| + i`) has the relation `<`. -/
def aUG (b : ExtBranch (keyData x C)) (r : ORec (keyData x C) (params x)) (𝔣 : (copyData x C b r).Fields) : Fin x.U.card → Bool :=
  fun i => if h : (keyData x C).r' - x.U.card + (i : ℕ) < (copyData x C b r).nI then
    decide (CopyData.oc 𝔣 ⟨_, h⟩ = .lt) else false

/-- The potential vertices `V^pot(𝔟)`, as codes: anchors `(0, v)`, permanent ports
`(1, 2t + s)`, potential hosted ports `(2, (i, ρ, y, k, x))` with `i < h`, `k ∈ [t_i]` (`k = 1` for
own and thr) and `x ∈ Ball_{2·4^i}(y)` in the graph underlying `G_0^𝔟`. -/
def Vpot (b : ExtBranch (keyData x C)) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  ((range (keyData x C).n).image fun v => (0, v, 0, 0, 0, 0)) ∪
  ((range (2 * (keyData x C).r')).image fun p => (1, p, 0, 0, 0, 0)) ∪
  ((range (params x).h).biUnion fun i => (range 4).biUnion fun ρ => (univ : Finset (Fin (keyData x C).n)).biUnion
    fun y => ((Icc 1 (if ρ = 0 ∨ ρ = 3 then 1 else (params x).t i)) ×ˢ
      (univ.filter fun z : Fin (keyData x C).n => (undir (G0 (params x) b)).edist y z ≤ 2 * 4 ^ i)).image
      fun kz => (2, i, ρ, (y : ℕ), kz.1, (kz.2 : ℕ)))

end Copy

/-! ## enc:record-identity -/

/-- **enc:record-identity.** Tier **M**.

Paper: "For every `A : {0,1}^U → ℤ`, `Z_A(𝓘_0) = Σ_𝔟 Σ_{𝔯 ∈ 𝓡_𝔟, z(𝔯)=0} Σ_𝔣 Σ_T 1[T = T*]
1[(𝔣,T) pin-consistent] 2^{F(𝔣,T)} ϖ(𝔣) A(a_U(𝔣))`, over exterior branches `𝔟`, fields `𝔣` of
`Γ(𝔟,𝔯)` passing the direction checks, and spanning trees `T` of `Γ(𝔟,𝔯)` containing the copy
edges."

Formal: for reduction inputs with `RedInput.Hyp B C` and `NF.Defined x` (Part G runs on the
normal form, which exists then; otherwise `Z_A = 0` by `EncKeysM`), the parameters `params x`, and
fields that are allowed (`Fields.Allowed`, the fields of the paper). Deviations: `A` has values in
`ℕ`. The paper's parameter paragraph says the identity holds for all parameters; it is stated
for the parameters `params x` that the reduction uses. -/
def RecordIdentityM : Prop :=
  ∀ (x : RedInput) (B C : ℕ), x.Hyp B C → NF.Defined x → ∀ A : (Fin x.U.card → Bool) → ℕ,
    x.ZA A = ∑ b ∈ extBranches (keyData x C) (params x),
      ∑ r ∈ (recs (P := params x) b).filter (fun r => zcount b r = 0),
        ∑ 𝔣 ∈ (univ : Finset (copyData x C b r).Fields).filter (fun 𝔣 => 𝔣.Allowed ∧ 𝔣.Dir),
          ∑ T ∈ CopyData.STC (copyData x C b r),
            (if T = CopyData.Tstar 𝔣 then 1 else 0) * (if CopyData.PinCons 𝔣 T then 1 else 0) *
              (2 : ℚ) ^ CopyData.Fcount 𝔣 T * varpiG x C b r 𝔣 * (A (aUG x C b r 𝔣) : ℚ)

/-! ## enc:locality -/

/-- **enc:locality** (the sizes (ii), (iii) and the ball bound of (i)). Tier **M**.

Paper: "(i) `|Ball_R(u)| ≤ (2Δ_s+1)^R`, so `col_i` takes values below `2^{w_i-1}` and
`w_i = O(4^iλ)`; `col_i` is injective on every `Ball_{16·4^i}(u)`, and on such a ball the order of
colours is `≺_i`. [...] (ii) every `𝔯 ∈ 𝓡_𝔟` has at most `m_ret = O(n)` retained arcs and total
mass of hosted ports at most `m_host = O(n)`; so `Γ(𝔟,𝔯)` has at most `V_max` vertices, at most
`M_tr` edges and total mass at most `m_tot`, all `O(N)`; and `|V^pot(𝔟)| ≤ V^pot_max ≤ N2^{O(λ³)}`,
so `w_ν^G = O(ℓ)`. (iii) `Σ_{i<h}(i+1)²4^i t_i n/P_i = O(n)`. [...] an order record of `𝓡_𝔟` is
written in `Σ e_i⌊n/P_i⌋ = O(nλ)` bits, and [...] `|𝓡_𝔟|(2D)^{m_ret+r'}(D+1)^{2n}3^{V_max} ≤
2^{H_rec}`."

Formal: the exact inequalities for every `KeyData` with `Good`, parameters with `Pos` and exterior
branch, with the copy graph of the reduction input (`copyData`, for which `KeyData` is
`keyData x C`); the colour claims of (i) are in `Batch8a` (`greedyCols`, `col`, `wcol`) and enter
here as injectivity of `col_i` on balls and agreement of the colour order with `≺_i`. The orders
`O(·)` for the standard parameters under the scale hypotheses. The phrase "the comparisons made by
the checks are comparisons of colours" is a statement about the check program, used in
`CheckProgM`; it is omitted here. -/
def LocalityM : Prop :=
  (∀ (K : KeyData) (P : GParams), K.Good → P.Pos → ∀ b ∈ extBranches K P,
    (∀ (R : ℕ) (u : Fin K.n), (ball P b R u).card ≤ (2 * P.Δs + 1) ^ R) ∧
    (∀ (i : ℕ) (u : Fin K.n), Set.InjOn (col P b i) (ball P b (16 * 4 ^ i) u) ∧
      ∀ v ∈ ball P b (16 * 4 ^ i) u, ∀ w ∈ ball P b (16 * 4 ^ i) u,
        (col P b i v < col P b i w ↔ ordT P b i v < ordT P b i w)) ∧
    (∀ i u, col P b i u < 2 ^ (wcol P i - 1)) ∧
    ∀ r ∈ recs (P := P) b,
      (retained (P := P) b r).card ≤ mRet K P ∧
      (∑ e ∈ retained (P := P) b r, 2 * 4 ^ e.lvl) ≤ mHost K P) ∧
  (∀ (x : RedInput) (C : ℕ), (keyData x C).Good →
    ∀ b ∈ extBranches (keyData x C) (params x), ∀ r ∈ recs (P := params x) b,
      (copyData x C b r).nV ≤ Vmax (keyData x C) (params x) ∧
      (copyData x C b r).M1 ≤ Mtr (keyData x C) (params x) ∧
      (Vpot x C b).card ≤ VpotMax (keyData x C) (params x) ∧
      (recs (P := params x) b).card * (2 * (keyData x C).D) ^ (mRet (keyData x C) (params x) +
        (keyData x C).r') * ((keyData x C).D + 1) ^ (2 * (keyData x C).n) *
        3 ^ Vmax (keyData x C) (params x) ≤ 2 ^ Hrec (keyData x C) (params x)) ∧
  ∀ cK : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ (K : KeyData) (N : ℕ), K.Good → 1 ≤ N →
    (K.n : ℝ) ≤ 2 * N + 1 → (K.r' : ℝ) ≤ cK * N → (K.D : ℝ) ≤ cK * ell N →
    let P := GParams.std (ell N) N
    (∀ i, (wcol P i : ℝ) ≤ c * 4 ^ i * lam N) ∧
    (mRet K P : ℝ) ≤ c * N ∧ (mHost K P : ℝ) ≤ c * N ∧ (Vmax K P : ℝ) ≤ c * N ∧
    (Mtr K P : ℝ) ≤ c * N ∧ (mTot K P : ℝ) ≤ c * N ∧
    (VpotMax K P : ℝ) ≤ N * 2 ^ (c * (lam N : ℝ) ^ 3) ∧ (wNu K P : ℝ) ≤ c * ell N ∧
    (∑ i ∈ range P.h, ((i + 1) ^ 2 * 4 ^ i * P.t i * K.n : ℕ) / (P.Pp i : ℝ)) ≤ c * K.n ∧
    ((∑ i ∈ range P.h, eRec P i * nP K P i : ℕ) : ℝ) ≤ c * K.n * lam N ∧
    (Hrec K P : ℝ) ≤ c * N * lam N

/-! ## enc:def-terms (final terms) and enc:final-sum -/

section Final

variable (x : RedInput) (C : ℕ)


/-- A naming of width `w` for `Γ(𝔟,𝔯)` (as `Batch7.PF.IsNaming`): `ν_{T,e}(y)` depends only on
the component of `y` in `T^{>e}` and separates components. -/
def IsNamingG (b : ExtBranch (keyData x C)) (r : ORec (keyData x C) (params x)) {w : ℕ}
    (ν : (copyData x C b r).Fields → Finset (Fin (copyData x C b r).M1) → Fin (copyData x C b r).M1 →
      Fin (copyData x C b r).nV → Fin w → Bool) : Prop :=
  ∀ 𝔣, ∀ T ∈ CopyData.STC (copyData x C b r), ∀ e y y',
    ν 𝔣 T e y = ν 𝔣 T e y' ↔ ((copyData x C b r).gr (CopyData.above 𝔣 T e)).Reachable y y'

-- elaborating this structure needs more than the default number of heartbeats
set_option maxHeartbeats 2000000 in
/-- A **final term** for `(𝔟, F)` (`enc:def-terms`), before its conditions: a record, fields, a
tree, a mark set, sets `Y_k` (one per row of `𝒮_𝔟`), a code for the tree test of every non-tree
edge, and the data at every requested position. -/
structure FinalTerm (b : ExtBranch (keyData x C)) where
  /-- `𝔯`. -/
  r : ORec (keyData x C) (params x)
  /-- `𝔣`. -/
  f : (copyData x C b r).Fields
  /-- `T`. -/
  T : Finset (Fin (copyData x C b r).M1)
  /-- The mark set. -/
  M : Finset (Fin (keyData x C).n × Fin (keyData x C).n)
  /-- The selected sets. -/
  Y : Fin (rowsOf (P := params x) b).length → Finset (Fin (keyData x C).n × Fin (keyData x C).n)
  /-- The tree codes (for the non-tree edges). -/
  tc : (e : Fin (copyData x C b r).M1) → e ∉ T → Codes.Code
  /-- The data at the requested positions. -/
  req : (p : Fin (keyData x C).n × Fin (keyData x C).n) → p ∈ M ∪ univ.biUnion Y → ReqData

variable {x C}

/-- The requested positions. -/
def FinalTerm.Req {b : ExtBranch (keyData x C)} (τ : FinalTerm x C b) : Finset (Fin (keyData x C).n × Fin (keyData x C).n) :=
  τ.M ∪ univ.biUnion τ.Y

/-- The prefix tests at a requested position with their codes. -/
def FinalTerm.tests {b : ExtBranch (keyData x C)} (τ : FinalTerm x C b) (p) (h : p ∈ τ.Req) :
    List ((Opnd × Opnd × ℕ) × Codes.Code) :=
  match replay (params x) (keyData x C) (checkProg (params x)) (τ.req p h).tr with
  | some (obs, _) => (prefTests obs).zip (τ.req p h).codes
  | none => []

/-- The conditions of a final term for `(𝔟, F)` with the caps of the numbers `nm`
(`nums c_tr 𝔟 μ'`) and the flags of `enc:def-assembly` (`F(𝔣,T) = F`): `𝔯 ∈ 𝓡_𝔟`; `𝔣` allowed,
passing the direction checks; `T` a spanning tree containing the copy edges, pin-consistent, with
`F(𝔣,T) = F`; `|𝓜| < k_*`, `𝓜 ⊆ G_0^𝔟`; `Y_k ⊆ ς_k`; valid tree codes of width `w_ν^G`; at every
requested position a transcript locally consistent with `𝔯` and valid prefix codes; (K1) total
tree grade `≤ R_tr`; (K2) `Σ|Y_k| ≤ Y_max`; (K3) total prefix grade `≤ R_pf`. -/
def FinalTerm.Cond {b : ExtBranch (keyData x C)} (nm : Nums) (F : ℕ) (τ : FinalTerm x C b) : Prop :=
  τ.r ∈ recs (P := params x) b ∧ τ.f.Allowed ∧ τ.f.Dir ∧ τ.T ∈ CopyData.STC (copyData x C b τ.r) ∧
  CopyData.PinCons τ.f τ.T ∧ CopyData.Fcount τ.f τ.T = F ∧
  τ.M.card < (params x).kstar ∧ τ.M ⊆ G0 (params x) b ∧ (∀ k, τ.Y k ⊆ (rowsOf (P := params x) b).get k) ∧
  (∀ e h, (τ.tc e h).Valid (wNu (keyData x C) (params x))) ∧
  (∀ p (h : p ∈ τ.Req), ∃ obs bits, replay (params x) (keyData x C) (checkProg (params x)) (τ.req p h).tr = some (obs, bits) ∧
    LocCons b τ.r p obs ∧ (τ.req p h).codes.length = (prefTests obs).length ∧
    ∀ j : Fin (prefTests obs).length, ∀ κ, (τ.req p h).codes[j.1]? = some κ →
      κ.Valid ((prefTests obs).get j).2.2) ∧
  ∑ e ∈ univ.filter (fun e => e ∉ τ.T), (if h : e ∉ τ.T then (τ.tc e h).ρ else 0) ≤ nm.Rtr ∧
  ∑ k, (τ.Y k).card ≤ nm.Ymax ∧
  ∑ p ∈ τ.Req.attach, ((τ.req p.1 p.2).codes.map Codes.Code.ρ).sum ≤ nm.Rpf

variable (x C) in
/-- **The naming** `ν_{T,e}(y)` used by Part G: the number of the least vertex of the component of
`y` in `T^{>e}`, written in `w` bits (most significant first). It is a naming of width `w` when
`2^w > |V(Γ)|` (`enc:def-kruskal`). -/
def nuG (b : ExtBranch (keyData x C)) (r : ORec (keyData x C) (params x)) (w : ℕ) (𝔣 : (copyData x C b r).Fields)
    (T : Finset (Fin (copyData x C b r).M1)) (e : Fin (copyData x C b r).M1)
    (y : Fin (copyData x C b r).nV) : Fin w → Bool :=
  let comp := Expo.gcomp ((copyData x C b r).gr (CopyData.above 𝔣 T e)) y
  let m : ℕ := if h : comp.Nonempty then (comp.min' h : ℕ) else 0
  fun j => (natBits w m).getD j false

/-- A final term is **valid** if `ϖ(𝔣) = 1` and every evaluation check holds: the tree code of a
non-tree edge `e = yy'` checks `ν_{T,e}(y)` and `ν_{T,e}(y')` (width `w_ν^G`), and every prefix code
checks its test (`codeChecks`). -/
def FinalTerm.Valid {b : ExtBranch (keyData x C)} (τ : FinalTerm x C b) : Prop :=
  varpiG x C b τ.r τ.f = 1 ∧
  (∀ e (h : e ∉ τ.T),
    (τ.tc e h).check (wNu (keyData x C) (params x)) (nuG x C b τ.r (wNu (keyData x C) (params x)) τ.f τ.T e ((copyData x C b τ.r).ends e).1) ∧
    (τ.tc e h).check (wNu (keyData x C) (params x)) (nuG x C b τ.r (wNu (keyData x C) (params x)) τ.f τ.T e ((copyData x C b τ.r).ends e).2)) ∧
  ∀ p (h : p ∈ τ.Req), ∀ el ∈ τ.tests p h, codeChecks b τ.r p el.1 el.2

/-- The **case** `(σ, E)` of a final term: signs and exponents of the mark set (`(-1)^{|𝓜|}`), the
parity coefficients (`(-1)^{|Y_k|}2^{(|Y_k|-1)_+}`), the tree codes and the prefix codes. -/
def FinalTerm.case {b : ExtBranch (keyData x C)} (τ : FinalTerm x C b) : ℤ × ℤ :=
  let sgnM : ℤ := (-1) ^ τ.M.card
  let sgnY : ℤ := ∏ k, (-1) ^ (τ.Y k).card
  let sgnT : ℤ := ∏ e ∈ (univ.filter fun e => e ∉ τ.T).attach,
    if h : e.1 ∉ τ.T then (if (τ.tc e.1 h).plus then 1 else -1) else 1
  let sgnC : ℤ := ∏ p ∈ τ.Req.attach,
    ((τ.tests p.1 p.2).map fun e => if e.2.plus then (1 : ℤ) else -1).prod
  let exT : ℤ := ∑ e ∈ (univ.filter fun e => e ∉ τ.T).attach,
    if h : e.1 ∉ τ.T then (codeExpo (wNu (keyData x C) (params x)) (τ.tc e.1 h) : ℤ) else 0
  let exC : ℤ := ∑ p ∈ τ.Req.attach, ((τ.tests p.1 p.2).map fun e => codeExpo e.1.2.2 e.2).sum
  (sgnM * sgnY * sgnT * sgnC, exT + exC - ∑ k, (((τ.Y k).card - 1 : ℕ) : ℤ))

/-- The unsigned count `N_{σ,E}(A) = Σ ϖ_A(𝔣)` over the valid final terms of case `(σ, E)`. -/
def Nfin (b : ExtBranch (keyData x C)) (nm : Nums) (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ) (σE : ℤ × ℤ) : ℕ :=
  ∑ᶠ τ ∈ {τ : FinalTerm x C b | τ.Cond nm F ∧ τ.Valid ∧ τ.case = σE}, A (aUG x C b τ.r τ.f)

variable (x C) in
/-- `S_{𝔟,F}(A)`. -/
def Ssum (b : ExtBranch (keyData x C)) (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ) : ℚ :=
  ∑ r ∈ (recs (P := params x) b).filter (fun r => zcount b r = 0),
    ∑ 𝔣 ∈ (univ : Finset (copyData x C b r).Fields).filter (fun 𝔣 => 𝔣.Allowed ∧ 𝔣.Dir),
      ∑ T ∈ CopyData.STC (copyData x C b r),
        (if T = CopyData.Tstar 𝔣 then 1 else 0) * (if CopyData.PinCons 𝔣 T then 1 else 0) *
          (if CopyData.Fcount 𝔣 T = F then 1 else 0) * varpiG x C b r 𝔣 * (A (aUG x C b r 𝔣) : ℚ)

end Final

/-- **enc:final-sum.** Tier **M**.

Paper: "For every `𝔟`, `F` and `A : {0,1}^U → {0,…,2^{μ'}-1}`, `S_{𝔟,F}(A) =
⌊Σ_{(σ,E)} σ2^{-E}N_{σ,E}(A)⌉ mod 2^{H'_𝔟+1}`, and the sum inside differs by at most `1/8` from an
integer congruent to `S_{𝔟,F}(A)` modulo `2^{H'_𝔟+1}`. Every case has `-Y_max ≤ E ≤ E_G`, and
`0 ≤ N_{σ,E}(A) < 2^{K_G}`, with `E_G` and `K_G` [...] both `O(Nλ²+λμ')`; a final term has at most
`q_max = O(Nλ+μ')` requested positions, tree codes of at most `2R_tr + M_tr(3λ_ν^G+1) = O(Nλ+μ')`
bits, and transcripts and prefix codes of `O(Nλ²+λμ')` bits in all; a single tree code has at most
`6w_ν^G = O(ℓ)` bits and a single prefix code at most `6max{w_h,D} = O(λ³+ℓ)`."

Formal: for reduction inputs with `Hyp B C` and `NF.Defined x`, every constant `c_tr` meeting the
transcript bound at `keyData x C`, `params x` (`TrBound`), every exterior branch, `F` and `A` with
values below `2^{μ'}`, with the numbers `nm = nums c_tr 𝔟 μ'`: (i) rounding identity and `1/8`;
(ii) every valid final term has its case in the box `σ = ±1`, `-Y_max ≤ E ≤ E_G`, at most
`q_max` requested positions, tree codes of at most `2R_tr + M_tr(3λ_ν^G+1)` bits in all, transcripts
and prefix codes of at most `q_max c_tr λ + 2R_pf + 3q_max c_tr λ + M_pf` bits in all, single tree
codes of at most `6w_ν^G` bits and single prefix codes of at most `6·`(width) bits; (iii)
`N_{σ,E}(A) < 2^{K_G}`; (iv) the orders, for every `B, C ≥ 1` a constant `c` with
`E_G, K_G ≤ c(Nλ²+λμ'+1)`, `q_max ≤ c(Nλ+μ'+1)`, `w_ν^G ≤ c ℓ` and prefix test widths
`≤ c(λ³+ℓ)`.

Deviations. The `O(·)` of the bit totals are given by the explicit expressions of the proof
(whose orders follow from (iv)). -/
def FinalSumM : Prop :=
  (∀ (x : RedInput) (B C : ℕ), x.Hyp B C → NF.Defined x → 1 ≤ x.Ngen → ∀ ctr : ℕ,
    TrBound (keyData x C) (params x) ctr →
    ∀ b ∈ extBranches (keyData x C) (params x), ∀ (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ),
      (∀ φ, A φ < 2 ^ x.μ') →
      let nm := nums (P := params x) ctr b x.μ'
      let cases : Finset (ℤ × ℤ) := ({1, -1} : Finset ℤ) ×ˢ Icc (-(nm.Ymax : ℤ)) nm.EG
      let tot : ℚ := ∑ σE ∈ cases, (σE.1 : ℚ) * (2 : ℚ) ^ (-σE.2) * (Nfin b nm F A σE : ℚ)
      let H := nm.H'
      ((∃ m : ℤ, |tot - (Ssum x C b F A + 2 ^ (H + 1) * m)| ≤ 1 / 8) ∧
        ((round tot % 2 ^ (H + 1) : ℤ) : ℚ) = Ssum x C b F A) ∧
      (∀ τ : FinalTerm x C b, τ.Cond nm F → τ.Valid →
        τ.case ∈ cases ∧ τ.Req.card ≤ nm.qmax ∧
        (∑ e ∈ (univ.filter fun e => e ∉ τ.T).attach,
          if h : e.1 ∉ τ.T then (τ.tc e.1 h).bits (wNu (keyData x C) (params x)) else 0) ≤
          2 * nm.Rtr + Mtr (keyData x C) (params x) * (3 * lamNu (keyData x C) (params x) + 1) ∧
        (∑ p ∈ τ.Req.attach, ((τ.tests p.1 p.2).map fun e => e.2.bits e.1.2.2).sum) ≤
          2 * nm.Rpf + 3 * nm.qmax * ctr * (params x).lam + nm.Mpf ∧
        (∀ e (h : e ∉ τ.T), (τ.tc e h).bits (wNu (keyData x C) (params x)) ≤
          6 * wNu (keyData x C) (params x)) ∧
        ∀ p h, ∀ e ∈ τ.tests p h, e.2.bits e.1.2.2 ≤ 6 * e.1.2.2) ∧
      ∀ σE, Nfin b nm F A σE < 2 ^ nm.KG) ∧
  ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ (x : RedInput), x.Hyp B C → NF.Defined x →
    ∀ ctr : ℕ, TrBound (keyData x C) (params x) ctr → ∀ b ∈ extBranches (keyData x C) (params x),
      let nm := nums (P := params x) ctr b x.μ'
      let N := x.Ngen
      (nm.EG : ℝ) ≤ c * (ctr + 1) * (N * lam N ^ 2 + lam N * x.μ' + 1) ∧
      (nm.KG : ℝ) ≤ c * (ctr + 1) * (N * lam N ^ 2 + lam N * x.μ' + 1) ∧
      (nm.qmax : ℝ) ≤ c * (N * lam N + x.μ' + 1) ∧
      (wNu (keyData x C) (params x) : ℝ) ≤ c * ell N

end

end G

end PaperII.Batch8
