/-
Paper II (`../paper/main.tex`, Appendix A, Part G, lines 7638-7700 and 8963-9125 of the
working tree of 2026-12-29): draft statements of batch 8, part f: the potential vertices
`V^pot(𝔟)` as a vertex universe, the naming of Part G, the Part F vertex machinery (records,
node words, views, the checks (C1), (C2), (C5)-(C7)) rebuilt over the potential vertices, so that
the graph `Γ(𝔟,𝔯)` is a parameter read from the records and not a fixed vertex set.

Statements only. Tier **M**. Nothing here depends on `TandonHyp`.

| Label | Statements | Tier |
|---|---|---|
| enc:def-copy (vertex names) | `G.potList`, `G.PV`, `G.potKeyOf`, `G.pnum`, `G.nuPot` (definitions); `G.PotEmbedM` | M |
| enc:def-terms (naming) | `G.FinalTerm.ValidNu`, `G.NfinNu`; `G.NamingPotM`, `G.FinalSumNuM` | M |
| enc:assembly (containment) | part of `G.PotEmbedM` | M |
| local system, vertex part | `G.RecDG`, `G.recWordG`, `G.nodeWordG`, `G.viewG`, `G.VChecks12G`, `G.VChecks567G` (definitions) | – |

Why this file exists. The Part F local system (`Batch7.PF.Lsys`) is indexed by the reduction input
and the fixed vertex set `Fin (nV x)`; the Part G graph `Γ(𝔟,𝔯)` depends on the record `𝔯`, which
is part of a term. Batch 6 and Batch 7 are frozen, so the vertex machinery of Part F is rebuilt
here over the universe `V^pot(𝔟)` (`G.PV`, depending on `𝔟` only), with the graph read from the
records (presence slots and relative names), as the paper's paragraph *The local system of the
general route* describes. Definitions follow `Batch7.PF` construction for construction; the
differences are listed below.

Modelling choices and deviations.
1. *Vertex order.* `V^pot(𝔟)` is listed in the lexicographic order of the keys `[0, v, …]`
   (anchors), `[1, p, …]` (permanent ports), `[2, i, ρ, y, k, s, x]` (potential hosted ports;
   `s = 1` exactly at the head end of the arc). This is "a fixed order of `V^pot(𝔟)`" of
   `enc:def-copy`; it is chosen so that the vertex numbering of `Γ(𝔟,𝔯)` in `copyData` (anchors,
   permanent ports, hosted ports in the order of identifiers, tail before head) is increasing
   (`PotEmbedM`), so "least vertex" and the orientation `u < v` of cut and compressed records mean
   the same in both numberings.
2. *Naming.* `nuPot` is the paper's naming `ν_{T,e} = ν_θ` (`enc:exposure` (v)), written as the
   index in `V^pot(𝔟)` in `w_ν^G` bits. `Batch8c` uses a different naming (`nuG`, least vertex
   number of the component) in `FinalTerm.Valid`; the rounding identity holds for every naming
   (`enc:def-copy` refers to `enc:def-kruskal` to `enc:record-fixed` "with the naming of width
   `w_ν^G`"), and `FinalSumNuM` states it in that form; the bijection uses `NfinNu nuPot`.
3. *Priorities.* The local frame ranks an edge by the potential vertex that represents it (the
   second end of a copy edge, the tail port of an item edge, the left anchor of a dummy edge);
   among edges of equal weight this is the order of the edge numbers of `copyData`
   (`PotEmbedM` gives the monotonicity), so all comparisons of priorities agree.
4. *Records* write, for every present edge slot, a presence bit and the name of the neighbour
   relative to the vertex (its mass class and its index among the neighbours of that mass class
   in `Γ^pot(𝔟)`), then the Part F entry; so records have `O(λ)` bits besides codes and names,
   and a name of a vertex of mass `4^i` has `O(4^i λ)` bits (`enc:assembly`). The paper writes the
   names in the node words; writing them in the records changes the sizes only by the factor `3`
   (a vertex has at most three neighbours). Node words are the depth-first words of Part F over
   the graph given by the records.
5. *Masses.* `S_v` ranges over sets of total mass at most `B_e`, connected in `Γ^pot(𝔟)`; pointers
   range over the pairs of `potPairs` (Batch 8d); (A3) and (A4) use masses; `ℓ_0 = 1`.
-/
import PaperII.Spec.Batch8e

namespace PaperII.Batch8

namespace G

open Finset RingCSPSpec PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

/-! ## Potential vertices as a vertex universe -/

section Pot

variable (x : RedInput) (C : ℕ)

lemma nT_pos : 0 < (keyData x C).n := by
  show 0 < NF.nT x
  unfold NF.nT
  omega

lemma DG_pos' : 0 < (keyData x C).D := by
  show 0 < NF.Dval x C + NF.Diota x
  unfold NF.Diota
  have : 0 < Nat.clog 2 (2 * x.I0.n0 + 2) := Nat.clog_pos (by norm_num) (by omega)
  omega

/-- The side key of a potential hosted port `(i, ρ, y, k, z)`: `1` exactly if `z` is the head end of
the arc (own: `own_i(y) → y`, issuer the head; list: `y → v`, issuer the tail; guard:
`own_i(v) → y`, issuer the head; thr: `y → thr_i(y)`, issuer the tail). -/
def hostSide (ρ y z : ℕ) : ℕ :=
  if ρ = 0 ∨ ρ = 2 then (if z = y then 1 else 0) else (if z = y then 0 else 1)

/-- The key of a potential vertex code (of `G.Vpot`): `[0, v, 0, …]`, `[1, p, 0, …]`,
`[2, i, ρ, y, k, s, z]`. -/
def potKey (c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : List ℕ :=
  if c.1 = 2 then [2, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, hostSide c.2.2.1 c.2.2.2.1 c.2.2.2.2.2,
    c.2.2.2.2.2]
  else [c.1, c.2.1, 0, 0, 0, 0, 0]

/-- The code of a key. -/
def keyCode (k : List ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (k.getD 0 0, k.getD 1 0, k.getD 2 0, k.getD 3 0, k.getD 4 0, k.getD 6 0)

/-- **`V^pot(𝔟)` in its fixed order**: the keys of the potential vertices, increasing in the
lexicographic order of lists. -/
def potList (b : ExtBranch (keyData x C)) : List (List ℕ) :=
  ((Vpot x C b).image potKey).sort (· ≤ ·)

/-- `|V^pot(𝔟)|`. -/
@[irreducible] def nPV (b : ExtBranch (keyData x C)) : ℕ := (potList x C b).length

/-- The potential vertices, by their index in the fixed order. -/
abbrev PV (b : ExtBranch (keyData x C)) := Fin (nPV x C b)

variable {x C}

/-- The key of a potential vertex. -/
def pkey {b : ExtBranch (keyData x C)} (z : PV x C b) : List ℕ := (potList x C b).getD z []

/-- The code (`G.Vpot` format) of a potential vertex. -/
def pcode {b : ExtBranch (keyData x C)} (z : PV x C b) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := keyCode (pkey z)

/-- The kind: `0` anchor, `1` permanent port, `2` potential hosted port. -/
def pKind {b : ExtBranch (keyData x C)} (z : PV x C b) : ℕ := (pkey z).getD 0 0

/-- The second entry of the key: the task of an anchor, the index `p` of a permanent port, the
level of a hosted port. -/
def pA {b : ExtBranch (keyData x C)} (z : PV x C b) : ℕ := (pkey z).getD 1 0

/-- The mass of a potential vertex (`potMass`). -/
def pMass {b : ExtBranch (keyData x C)} (z : PV x C b) : ℕ := potMass (pcode z)

/-- The mass class: the level of a hosted port, `0` for anchors and permanent ports (mass
`4^class`). -/
def pCls {b : ExtBranch (keyData x C)} (z : PV x C b) : ℕ := if pKind z = 2 then pA z else 0

/-- The task of a potential vertex. -/
def pTask {b : ExtBranch (keyData x C)} (z : PV x C b) : Fin (keyData x C).n :=
  if h : potTask x C (pcode z) < (keyData x C).n then ⟨_, h⟩ else ⟨0, nT_pos x C⟩

/-- The head side (pin bit `1 - b_ε`): an odd permanent port, or a hosted port with side key `1`. -/
def headSide {b : ExtBranch (keyData x C)} (z : PV x C b) : Bool :=
  (pKind z = 1 ∧ pA z % 2 = 1) ∨ (pKind z = 2 ∧ (pkey z).getD 5 0 = 1)

/-- The issuer of a hosted port is its own task (the issuer's port). -/
def IsIssuerPort {b : ExtBranch (keyData x C)} (z : PV x C b) : Prop :=
  pKind z = 2 ∧ (pkey z).getD 3 0 = (pkey z).getD 6 0

/-- The index of a key in the fixed order (`nPV` if absent). -/
def pnum (b : ExtBranch (keyData x C)) (k : List ℕ) : ℕ := (potList x C b).idxOf k

/-- The potential vertex of a key, if it is one. -/
def pidx (b : ExtBranch (keyData x C)) (k : List ℕ) : Option (PV x C b) :=
  if h : pnum b k < nPV x C b then some ⟨_, h⟩ else none

/-- **The graph `Γ^pot(𝔟)`** on the potential vertices (`potAdj`, symmetrised). -/
def potGr (b : ExtBranch (keyData x C)) : SimpleGraph (PV x C b) :=
  SimpleGraph.fromRel fun z w => potAdj x C b (pcode z) (pcode w) ∨ potAdj x C b (pcode w) (pcode z)

/-- The potential vertex of a vertex of `Γ(𝔟,𝔯)` (`copyData`), as a key: the anchor `[0, v, …]`;
the permanent port `[1, 2t + s, …]`; the port at the tail (`s = 0`) or head (`s = 1`) of the
retained arc with identifier `(i, ρ, y, k)`: `[2, i, ρ, y, k, s, end]`. -/
def potKeyOf (b : ExtBranch (keyData x C)) (r : ORec (keyData x C) (params x))
    (y : Fin (copyData x C b r).nV) : List ℕ :=
  if (y : ℕ) < (keyData x C).n then [0, y, 0, 0, 0, 0, 0]
  else
    let i := ((y : ℕ) - (keyData x C).n) / 2
    let s := ((y : ℕ) - (keyData x C).n) % 2
    if i < (keyData x C).r' then [1, 2 * i + s, 0, 0, 0, 0, 0]
    else match (retList x C b r)[i - (keyData x C).r']? with
      | some e => [2, e.lvl, ruleIdx e.rule, e.issuer, e.k, s,
          if s = 0 then (e.tail : ℕ) else e.head]
      | none => []

end Pot

/-! ## The naming of Part G and the rounding identity for every naming -/

section Naming

variable (x : RedInput) (C : ℕ)

/-- A naming of width `w_ν^G` for the copy graphs of `𝔟` (one per record). -/
abbrev NamingG (b : ExtBranch (keyData x C)) :=
  (r : ORec (keyData x C) (params x)) → (copyData x C b r).Fields →
    Finset (Fin (copyData x C b r).M1) → Fin (copyData x C b r).M1 → Fin (copyData x C b r).nV →
    Fin (wNu (keyData x C) (params x)) → Bool

/-- **The naming `ν_{T,e}` of Part G** (`enc:def-copy`, `enc:exposure` (v)): `ν_θ(y)` for the
priority `θ` of `e`, computed on `Γ(𝔟,𝔯)` with its frame and `B_e`, written as the index of that
vertex in `V^pot(𝔟)` in `w_ν^G` bits (most significant first). -/
def nuPot (b : ExtBranch (keyData x C)) : NamingG x C b := fun r 𝔣 T e y j =>
  (natBits (wNu (keyData x C) (params x))
    (pnum b (potKeyOf b r (Expo.nu (CopyData.frame 𝔣) ((copyData x C b r).gr T) (params x).Be
      (.prio (toLex (CopyData.weight 𝔣 e, (e : ℕ)))) y)))).getD j false

variable {x C}

/-- A final term is **valid for the naming `ν`**: as `FinalTerm.Valid`, with the tree codes checked
on the names `ν_{T,e}`. -/
def FinalTerm.ValidNu {b : ExtBranch (keyData x C)} (ν : NamingG x C b) (τ : FinalTerm x C b) :
    Prop :=
  varpiG x C b τ.r τ.f = 1 ∧
  (∀ e (h : e ∉ τ.T),
    (τ.tc e h).check (wNu (keyData x C) (params x)) (ν τ.r τ.f τ.T e ((copyData x C b τ.r).ends e).1) ∧
    (τ.tc e h).check (wNu (keyData x C) (params x)) (ν τ.r τ.f τ.T e ((copyData x C b τ.r).ends e).2)) ∧
  ∀ p (h : p ∈ τ.Req), ∀ el ∈ τ.tests p h, codeChecks b τ.r p el.1 el.2

/-- `N_{σ,E}(A)` for the naming `ν`. -/
def NfinNu (b : ExtBranch (keyData x C)) (ν : NamingG x C b) (nm : Nums) (F : ℕ)
    (A : (Fin x.U.card → Bool) → ℕ) (σE : ℤ × ℤ) : ℕ :=
  ∑ᶠ τ ∈ {τ : FinalTerm x C b | τ.Cond nm F ∧ τ.ValidNu ν ∧ τ.case = σE}, A (aUG x C b τ.r τ.f)

end Naming

/-- **The naming of Part G is a naming.** Tier **M**.

Paper (`enc:def-copy` with `enc:def-kruskal` and `enc:exposure` (v)): `ν_{T,e}(y)` depends only on
the component of `y` in `T^{>e}` and separates the components.

Formal: for reduction inputs with `Hyp B C` and `NF.Defined x`, every exterior branch and every
`𝔯 ∈ 𝓡_𝔟`, `nuPot` satisfies `IsNamingG` (spanning trees containing the copy edges). -/
def NamingPotM : Prop :=
  ∀ (x : RedInput) (B C : ℕ), x.Hyp B C → NF.Defined x →
    ∀ b ∈ extBranches (keyData x C) (params x), ∀ r ∈ recs (P := params x) b,
      IsNamingG x C b r (nuPot x C b r)

/-- **enc:final-sum for every naming** (parts (i) and (iii)). Tier **M**.

Paper: `enc:final-sum` for the naming of width `w_ν^G` (`enc:def-copy` makes `enc:def-kruskal` to
`enc:record-fixed`, hence the rounding identity, hold "with the naming of width `w_ν^G`").

Formal: as (i) and (iii) of `FinalSumM`, with `NfinNu ν` for every family `ν` of namings
(`IsNamingG` at every `𝔯 ∈ 𝓡_𝔟`). Parts (ii) and (iv) of `FinalSumM` do not depend on the naming. -/
def FinalSumNuM : Prop :=
  ∀ (x : RedInput) (B C : ℕ), x.Hyp B C → NF.Defined x → 1 ≤ x.Ngen → ∀ ctr : ℕ,
    TrBound (keyData x C) (params x) ctr →
    ∀ b ∈ extBranches (keyData x C) (params x), ∀ ν : NamingG x C b,
      (∀ r ∈ recs (P := params x) b, IsNamingG x C b r (ν r)) →
      ∀ (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ), (∀ φ, A φ < 2 ^ x.μ') →
        let nm := nums (P := params x) ctr b x.μ'
        let cases : Finset (ℤ × ℤ) := ({1, -1} : Finset ℤ) ×ˢ Icc (-(nm.Ymax : ℤ)) nm.EG
        let tot : ℚ := ∑ σE ∈ cases, (σE.1 : ℚ) * (2 : ℚ) ^ (-σE.2) * (NfinNu b ν nm F A σE : ℚ)
        ((∃ m : ℤ, |tot - (Ssum x C b F A + 2 ^ (nm.H' + 1) * m)| ≤ 1 / 8) ∧
          ((round tot % 2 ^ (nm.H' + 1) : ℤ) : ℚ) = Ssum x C b F A) ∧
        ∀ σE, NfinNu b ν nm F A σE < 2 ^ nm.KG

/-- **The embedding of `Γ(𝔟,𝔯)` into `V^pot(𝔟)`** (`enc:def-copy`, and the containment claim of
`enc:assembly`). Tier **M**.

Paper: "the port at `x` of the retained arc with identifier `(i,ρ,y,k)` is the potential hosted port
`(i,ρ,y,k,x)` [...] So `V(Γ(𝔟,𝔯)) ⊆ V^pot(𝔟)` for every `𝔯 ∈ 𝓡_𝔟`" and "`Γ^pot(𝔟)` [...] contains
`Γ(𝔟,𝔯)` for every `𝔯 ∈ 𝓡_𝔟`".

Formal: for reduction inputs with `Hyp B C` and `NF.Defined x`, every exterior branch and
`𝔯 ∈ 𝓡_𝔟`: every vertex of `Γ(𝔟,𝔯)` has a potential vertex (`pidx` defined), the map is strictly
increasing (modelling choice 1 of the header, which makes it injective), keeps masses and tasks,
and maps the edges of `Γ(𝔟,𝔯)` to edges of `Γ^pot(𝔟)`; the potential vertex of a hosted port of a
retained arc is its issuer's port exactly at the issuer's end. -/
def PotEmbedM : Prop :=
  ∀ (x : RedInput) (B C : ℕ), x.Hyp B C → NF.Defined x →
    ∀ b ∈ extBranches (keyData x C) (params x), ∀ r ∈ recs (P := params x) b,
      let G := copyData x C b r
      (∀ y : Fin G.nV, ∃ z, pidx b (potKeyOf b r y) = some z ∧
        pMass z = (CopyData.frame (G := G) ⟨fun _ => ⟨0, DG_pos' x C⟩, fun _ => false,
          fun _ => none, fun _ => none⟩).mass y ∧ pTask z = G.task y) ∧
      (∀ y y' : Fin G.nV, y < y' → pnum b (potKeyOf b r y) < pnum b (potKeyOf b r y')) ∧
      ∀ e : Fin G.M1, ∀ z z', pidx b (potKeyOf b r (G.ends e).1) = some z →
        pidx b (potKeyOf b r (G.ends e).2) = some z' → (potGr b).Adj z z'

/-! ## Relative names, ball indices and generic codes -/

section Names

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The neighbours of `z` in `Γ^pot(𝔟)` of mass class `c`, in the fixed order. -/
def nbrCls (z : PV x C b) (c : ℕ) : List (PV x C b) :=
  (univ.filter fun w => (potGr b).Adj z w ∧ pCls w = c).sort (· ≤ ·)

/-- **The name of `w` relative to `z`**: the mass class of `w` (Elias gamma) and the index of `w`
among the neighbours of `z` of that class, in `⌈log₂ (their number)⌉` bits (empty when `w` is the
only one). -/
def relName (z w : PV x C b) : List Bool :=
  Batch7.RedF.gamma (pCls w) ++
    natBits (Nat.clog 2 (nbrCls z (pCls w)).length) ((nbrCls z (pCls w)).idxOf w)

variable (b) in
/-- The largest relative name of a vertex of mass class `c`. -/
def nameMax (c : ℕ) : ℕ :=
  (univ : Finset (PV x C b × PV x C b)).sup fun zw =>
    if pCls zw.2 = c then (relName zw.1 zw.2).length else 0

variable (b) in
/-- The largest relative name. -/
def nameMaxAll : ℕ := (univ : Finset (PV x C b × PV x C b)).sup fun zw => (relName zw.1 zw.2).length

variable (b) in
/-- The index of a task in `Ball_R(u)` (in the order of `Fin n`). -/
def bIdx (R : ℕ) (u v : Fin (keyData x C).n) : ℕ := ((ball (params x) b R u).sort (· ≤ ·)).idxOf v

variable (b) in
/-- The width of an index in `Ball_R(u)` or null: `⌈log₂(|Ball_R(u)| + 1)⌉`. -/
def bW (R : ℕ) (u : Fin (keyData x C).n) : ℕ := Nat.clog 2 ((ball (params x) b R u).card + 1)

variable (b) in
/-- A task or null, written relative to `u` as `0` (null) or `1 +` its index in `Ball_R(u)`. -/
def tCode (R : ℕ) (u : Fin (keyData x C).n) (o : Option (Fin (keyData x C).n)) : List Bool :=
  natBits (bW b R u) (o.elim 0 fun v => bIdx b R u v + 1)

end Names

/-! ## Edge slots, fields and records over the potential vertices -/

section Vertex

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The edge slots of a vertex: copy edges to the previous and to the next vertex of the copy path,
the item edge, the dummy edges to the anchors `v - 1` and `v + 1`. -/
inductive ESlot where
  | prevC
  | nextC
  | item
  | dumL
  | dumR
  deriving DecidableEq

instance : Fintype ESlot := ⟨{.prevC, .nextC, .item, .dumL, .dumR}, fun s => by cases s <;> simp⟩

/-- The kind of an edge slot: `0` copy, `1` item, `2` dummy. -/
def ESlot.kind : ESlot → ℕ
  | .prevC => 0
  | .nextC => 0
  | .item => 1
  | .dumL => 2
  | .dumR => 2

/-- The slot at the other end of an edge (`prevC ↔ nextC`, `dumL ↔ dumR`). -/
def ESlot.dual : ESlot → ESlot
  | .prevC => .nextC
  | .nextC => .prevC
  | .item => .item
  | .dumL => .dumR
  | .dumR => .dumL

variable (b) in
/-- The edge slots of a potential vertex, in their fixed order: for an anchor `v`, the next copy
edge and the dummy edges that exist (`v > 0`, `v + 1 < n`); for a port, previous and next copy
edges and the item edge. -/
def slotsOf (z : PV x C b) : List ESlot :=
  if pKind z = 0 then
    [.nextC] ++ (if 0 < pA z then [.dumL] else []) ++
      (if pA z + 1 < (keyData x C).n then [.dumR] else [])
  else [.prevC, .nextC, .item]

/-- The slot of the edge of which `z` is the designated end (fields held at `z`): the item edge
of an even permanent port or of an issuer's port; the dummy edge `{v, v+1}` at the anchor `v`. -/
def desSlot (z : PV x C b) : Option ESlot :=
  if (pKind z = 1 ∧ pA z % 2 = 0) ∨ IsIssuerPort z then some .item
  else if pKind z = 0 ∧ pA z + 1 < (keyData x C).n then some .dumR else none

/-- The slot of the item or dummy edge of which `z` is the other end (fields copied from the
*edge* link). -/
def incSlot (z : PV x C b) : Option ESlot :=
  if (pKind z = 1 ∧ pA z % 2 = 1) ∨ (pKind z = 2 ∧ ¬ IsIssuerPort z) then some .item
  else if pKind z = 0 ∧ 0 < pA z then some .dumL else none

/-- Codes of width `w`. -/
abbrev CodeW (w : ℕ) := {c : Codes.Code // c ∈ Batch7.PF.codeSet w}

variable (x C) in
/-- `w_ν^G`. -/
@[irreducible] def wN : ℕ := wNu (keyData x C) (params x)

variable (x C) in
/-- `D` of Part G. -/
@[irreducible] def DG : ℕ := (keyData x C).D

lemma DG_pos (x : RedInput) (C : ℕ) : 0 < DG x C := by unfold DG; exact DG_pos' x C

variable (x C) in
/-- The fields of an item or dummy edge (as `Batch7.PF.EInfo`, codes of width `w_ν^G`): digit,
bit, membership in `T`, and the code if not in `T`. -/
structure EI where
  /-- `j_ε` (digit `j + 1`). -/
  j : Fin (DG x C)
  /-- `b_ε`. -/
  b : Bool
  /-- Membership in `T`. -/
  mb : Bool
  /-- The code. -/
  code : Option (CodeW (wN x C))

instance : Fintype (EI x C) :=
  Fintype.ofEquiv (Fin (DG x C) × Bool × Bool × Option (CodeW (wN x C)))
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun e => (e.j, e.b, e.mb, e.code)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable (x C) in
/-- The default fields. -/
def EI.dflt : EI x C := ⟨⟨0, DG_pos x C⟩, false, true, none⟩

/-- Well-formed fields of an edge of slot `s`: a code exactly if not in `T`; digit `0` and bit
`false` for a dummy edge. -/
def EI.WF (s : ESlot) (ei : EI x C) : Prop :=
  (ei.code.isSome ↔ ei.mb = false) ∧ (s.kind = 2 → (ei.j : ℕ) = 0 ∧ ei.b = false)

variable (x C) in
/-- `⌈log₂(D + 1)⌉`. -/
def dBG : ℕ := Nat.clog 2 (DG x C + 1)

/-- The code part of a payload or record entry. -/
def codePartG (ei : EI x C) : List Bool :=
  if ei.mb then [] else (ei.code.map fun c => Batch7.PF.codeWord (wN x C) c.1).getD []

/-- **The payload of an *edge* link** of an edge of slot kind `s`: `(j, b, mb, c)` for an item edge,
`(mb, c)` for a dummy edge (as `Batch7.PF.payWord`). -/
def payWordG (s : ESlot) (ei : EI x C) : List Bool :=
  if s.kind = 1 then natBits (dBG x C) ((ei.j : ℕ) + 1) ++ [ei.b, ei.mb] ++ codePartG ei
  else ei.mb :: codePartG ei

/-- The fields decoded from an edge payload. -/
def decPayG (s : ESlot) (w : List Bool) : Option (EI x C) :=
  if h : ∃ ei : EI x C, ei.WF s ∧ payWordG s ei = w then some h.choose else none

/-- The pin bit of an item edge at the port `z`: `b_ε` at the tail, `1 - b_ε` at the head. -/
def pinBit (z : PV x C b) (ei : EI x C) : Bool := if headSide z then !ei.b else ei.b

variable (b) in
/-- The data of a record of `z`: the fields of the designated edge, the copied fields of the
incoming edge, the bound records, and the neighbour at every slot (none: slot absent). -/
structure RecDG (z : PV x C b) where
  /-- Fields of the designated edge. -/
  own : EI x C
  /-- Copied fields of the incoming edge. -/
  inc : Option (EI x C)
  /-- `bd^-`. -/
  bdm : Option (Fin (DG x C))
  /-- `bd^+`. -/
  bdp : Option (Fin (DG x C))
  /-- The neighbours at the slots. -/
  nb : ESlot → Option (PV x C b)

/-- Well-formed record data at `z`; a listed neighbour is a neighbour of `z` in `Γ^pot(𝔟)`, as a
record lists the edges of `Γ ⊆ Γ^pot(𝔟)` at `z` (paragraph *The local system of the general
route*), so that its relative name is its index among the neighbours of `z` of its class. -/
def RecDG.WF {z : PV x C b} (d : RecDG b z) : Prop :=
  (match desSlot z with | some s => d.own.WF s | none => d.own = EI.dflt x C) ∧
  (match incSlot z with
    | some s => ∃ ei, d.inc = some ei ∧ ei.WF s
    | none => d.inc = none) ∧
  (pKind z ≠ 0 → d.bdm = none ∧ d.bdp = none) ∧
  (∀ s, s ∉ slotsOf b z → d.nb s = none) ∧
  ∀ s y, d.nb s = some y → (potGr b).Adj z y

/-- The fields of the edge at slot `s` in record data (own if `z` is its designated end, the copy
if it is the other end). -/
def RecDG.fieldsAt {z : PV x C b} (d : RecDG b z) (s : ESlot) : Option (EI x C) :=
  if desSlot z = some s then some d.own else if incSlot z = some s then d.inc else none

/-- A bound record as a number. -/
def bdNumG (o : Option (Fin (DG x C))) : ℕ := o.elim 0 fun j => (j : ℕ) + 1

/-- The entry of the edge at slot `s` in a record (Part F entry): nothing for a copy edge;
membership, for an item edge the digit and the pin bit at `z`, and a flag and the code if not
in `T`. -/
def entryG (z : PV x C b) (s : ESlot) (ei : Option (EI x C)) : List Bool :=
  if s.kind = 0 then []
  else match ei with
    | none => []
    | some ei => ei.mb :: ((if s.kind = 1 then natBits (dBG x C) ((ei.j : ℕ) + 1) ++ [pinBit z ei]
        else []) ++ (if ei.mb then [] else true :: codePartG ei))

/-- **The record `rec_z`** (paragraph *The local system of the general route*): for every slot of
`z` in its fixed order, a presence bit and, if present, the name of the neighbour relative to `z`
and the entry of the edge; then, at an anchor, the two bound records. -/
def recWordG (z : PV x C b) (d : RecDG b z) : List Bool :=
  ((slotsOf b z).flatMap fun s => match d.nb s with
    | none => [false]
    | some w => true :: (relName z w ++ entryG z s (d.fieldsAt s))) ++
  (if pKind z = 0 then natBits (dBG x C) (bdNumG d.bdm) ++ natBits (dBG x C) (bdNumG d.bdp) else [])

/-- The record data written by a word at `z`. -/
def decRecG (z : PV x C b) (w : List Bool) : Option (RecDG b z) :=
  if h : ∃ d : RecDG b z, d.WF ∧ recWordG z d = w then some h.choose else none

/-- The neighbours listed in a record word (none if it is no record). -/
def nbrsW (z : PV x C b) (w : List Bool) : List (PV x C b) :=
  match decRecG z w with
  | some d => (slotsOf b z).filterMap d.nb
  | none => []

variable (b) in
/-- The depth-first search writing a node word over the graph given by the records (with fuel). -/
def dfsG (S : Finset (PV x C b)) (r : PV x C b → List Bool) :
    ℕ → Finset (PV x C b) → PV x C b → List Bool × Finset (PV x C b)
  | 0, vis, _ => ([], vis)
  | fuel + 1, vis, z =>
    (nbrsW z (r z)).foldl (fun acc y =>
      if y ∈ S ∧ y ∉ acc.2 then
        (acc.1 ++ true :: (dfsG S r fuel acc.2 y).1, (dfsG S r fuel acc.2 y).2)
      else (acc.1 ++ [false], acc.2)) (r z, insert z vis)

variable (b) in
/-- **The node word `E_v(S, (r_y)_y)`**: a depth-first search from `v` over the edges listed in
the records; at a visited vertex `y` write `r_y`, then for every listed neighbour `z` write `1` and
continue at `z` if `z ∈ S` is not yet visited, and `0` otherwise. -/
def nodeWordG (v : PV x C b) (S : Finset (PV x C b)) (r : PV x C b → List Bool) : List Bool :=
  (dfsG b S r (nPV x C b + 1) ∅ v).1

/-- A node word of sender `w` decoded: the set and the records. Every vertex of `S` must be
reachable from `w` through `S` along neighbours listed in the records (`nbrsW`), the edges the DFS
of `nodeWordG` follows.

The reading is unique (argued, not proved in Lean): records are self-delimiting, so the word is
read from the front as `r_w`, then one bit per listed neighbour of `w`, a `1` being followed by the
word of the next visited vertex; this reconstructs the DFS, its visited set and its records. The
DFS visits exactly the vertices reachable from `w` through `S` along listed neighbours (its fuel
`nPV + 1` exceeds the depth), which is all of `S` by the condition, and `r = []` off `S`. Without
the condition a vertex listed by no record of `S` could be added to `S` with any record without
changing the word (as for `Batch7.PF.decNode`, `Proofs/Enc7DecNodeAmbig.lean`). Deviation: the
paper lets `S` range over sets connected in `Γ^pot(𝔟)`; here `S` must be connected along
record-listed neighbours, which for genuine records are the present edges of `Γ(𝔟,𝔯)` (a subgraph
of `Γ^pot`). This is the condition under which the paper's claim that `E_v` is injective holds;
genuine nodes satisfy it via their `T`-edges.

Change (2026-12-29, needs two new reviews): the reachability condition was added. -/
def decNodeG (w : PV x C b) (p : List Bool) :
    Option (Finset (PV x C b) × (PV x C b → List Bool)) :=
  if h : ∃ S : Finset (PV x C b), ∃ r : PV x C b → List Bool, w ∈ S ∧
      (∀ y ∈ S, Relation.ReflTransGen (fun a c => c ∈ S ∧ c ∈ nbrsW a (r a)) w y) ∧
      (∀ y ∈ S, (decRecG y (r y)).isSome) ∧ (∀ y ∉ S, r y = []) ∧ nodeWordG b w S r = p
  then some (h.choose, h.choose_spec.choose) else none

/-! ### The view of a set of records: graph, tree, frame, codes -/

/-- A half-edge read from the record of `a`: neighbour `c` at slot `s`. -/
def halfE (dd : (y : PV x C b) → Option (RecDG b y)) (a c : PV x C b) (s : ESlot) : Prop :=
  ∃ d, dd a = some d ∧ s ∈ slotsOf b a ∧ d.nb s = some c

/-- The fields of the edge at slot `s` of `a` (none for a copy edge). -/
def fieldsR (dd : (y : PV x C b) → Option (RecDG b y)) (a : PV x C b) (s : ESlot) : Option (EI x C) :=
  (dd a).bind fun d => d.fieldsAt s

/-- The representative of the edge at slot `s` of `a` with neighbour `c` (its rank): the second end
of a copy edge (`a` for `prevC`, `c` for `nextC`), the tail port of an item edge, the left anchor
of a dummy edge. -/
def repE (a c : PV x C b) (s : ESlot) : PV x C b :=
  match s with
  | .prevC => a
  | .nextC => c
  | .item => if headSide a then c else a
  | .dumL => c
  | .dumR => a

variable (x C) in
/-- The view of a set `S` of vertices with record data `dd`: the edges with an end in `S` (read
from that end), their membership in `T`, priorities `(weight, rank)`, pins at the vertices of
`S`, masses, and codes. -/
structure ViewG (b : ExtBranch (keyData x C)) where
  /-- The graph of the listed edges (an end in `S`). -/
  gr : SimpleGraph (PV x C b)
  /-- The edges of `T` among them. -/
  grT : SimpleGraph (PV x C b)
  /-- The local frame (masses, priorities, pins). -/
  fr : Expo.Frame (nPV x C b)
  /-- The code of a listed edge outside `T`. -/
  code : PV x C b → PV x C b → Option (CodeW (wN x C))

/-- The pins of an anchor `v` with bound records `bdm`, `bdp` (as `CopyData.pins`, with the
intervals `[α^𝔟_v, ω^𝔟_v]` and the tie rank). -/
def anchorPins (v : Fin (keyData x C).n) (bdm bdp : Option (Fin (DG x C))) : Finset (ℕ × Bool) :=
  let D := DG x C
  let dg : ℕ → ℕ → Bool := fun q j => NF.digit D q j
  let α := (αb (params x) b v).toNat
  let ω := (ωb (params x) b v).toNat
  let lim : Option (Fin D) → ℕ := fun o => o.elim (D + 1) fun j => j + 1
  ((Icc 1 D).filter (· < lim bdm)).image (fun i => (i, dg α i)) ∪
    (bdm.elim ∅ fun j => {((j : ℕ) + 1, true)}) ∪
    ((Icc 1 D).filter (· < lim bdp)).image (fun i => (i, dg ω i)) ∪
    (bdp.elim ∅ fun j => {((j : ℕ) + 1, false)}) ∪
    ((Icc ((keyData x C).Dval + 1) D).image fun i => (i, dg ((keyData x C).ι v) i))

/-- **The view** of `S` with record words `r` (`none` if some `r_y`, `y ∈ S`, is no record): an edge
`{a, c}` is listed if `a ∈ S` lists `c` (or `c ∈ S` lists `a`); its fields are read at an end in
`S`; copy edges are in `T`, item and dummy edges with membership `1`; the weight is `D + 1`, `j + 1`,
`0`, the rank the number of the representative; pins of anchors from their bound records, of ports
from the digit and pin bit of their item edge. -/
def viewG (S : Finset (PV x C b)) (r : PV x C b → List Bool) : Option (ViewG x C b) :=
  if ∀ y ∈ S, (decRecG y (r y)).isSome then
    let dd : (y : PV x C b) → Option (RecDG b y) := fun y => if y ∈ S then decRecG y (r y) else none
    let lst : PV x C b → PV x C b → ESlot → Prop := fun a c s => halfE dd a c s
    let fld : PV x C b → PV x C b → Option (ESlot × EI x C) := fun a c =>
      if h : ∃ s, lst a c s ∧ s.kind ≠ 0 ∧ (fieldsR dd a s).isSome then
        (fieldsR dd a h.choose).map fun ei => (h.choose, ei)
      else if h' : ∃ s, lst c a s ∧ s.kind ≠ 0 ∧ (fieldsR dd c s).isSome then
        (fieldsR dd c h'.choose).map fun ei => (h'.choose.dual, ei)
      else none
    let isCopy : PV x C b → PV x C b → Prop := fun a c =>
      (∃ s, lst a c s ∧ s.kind = 0) ∨ (∃ s, lst c a s ∧ s.kind = 0)
    let adj : PV x C b → PV x C b → Prop := fun a c => ∃ s, lst a c s ∨ lst c a s
    let inT : PV x C b → PV x C b → Prop := fun a c =>
      isCopy a c ∨ ∃ q, fld a c = some q ∧ q.2.mb = true
    let wt : PV x C b → PV x C b → ℕ := fun a c =>
      if isCopy a c then DG x C + 1
      else match fld a c with
        | some (s, ei) => if s.kind = 1 then (ei.j : ℕ) + 1 else 0
        | none => 0
    let rk : PV x C b → PV x C b → ℕ := fun a c =>
      if h : ∃ s, lst a c s then (repE a c h.choose : ℕ)
      else if h' : ∃ s, lst c a s then (repE c a h'.choose : ℕ) else 0
    some
      { gr := SimpleGraph.fromRel adj
        grT := SimpleGraph.fromRel fun a c => adj a c ∧ inT a c
        fr :=
          { mass := pMass
            prio := fun e => Sym2.lift ⟨fun a c => toLex (min (wt a c) (wt c a),
              min (rk a c) (rk c a)), fun a c => by simp only [min_comm (wt a c), min_comm (rk a c)]⟩ e
            pins := fun y =>
              match dd y with
              | some d => if pKind y = 0 then anchorPins (b := b) (pTask y) d.bdm d.bdp
                else ((d.fieldsAt .item).map fun ei => {((ei.j : ℕ) + 1, pinBit y ei)}).getD ∅
              | none => ∅ }
        code := fun a c => (fld a c).bind fun q => if q.2.mb then none else q.2.code }
  else none


/-! ### Local values of a vertex -/

/-- A name of a potential vertex: its index in `w_ν^G` bits (most significant first), as in
`nuPot`. -/
def pName (z : PV x C b) : Fin (wN x C) → Bool := fun j => (natBits (wN x C) (z : ℕ)).getD j false

variable (x) in
/-- `⌊log₂ B_e⌋`. -/
abbrev KmaxG : ℕ := Nat.log 2 (params x).Be

variable (x C) in
/-- A bound on the length of a code of width `w_ν^G`. -/
@[irreducible] def codeMaxG : ℕ := Nat.clog 2 (wN x C + 1) + 1 + 2 * (wN x C + Codes.lamW (wN x C))

variable (x C) in
/-- `r_max^G`: a bound on the length of a record (three slots with a presence bit, a name and an
entry with a code; two bound records). -/
@[irreducible] def rmaxG (b : ExtBranch (keyData x C)) : ℕ :=
  3 * (2 + nameMaxAll b + dBG x C + 3 + codeMaxG x C) + 2 * dBG x C

variable (x C) in
/-- A bound on the length of an *edge* payload. -/
@[irreducible] def WcG : ℕ := dBG x C + 3 + codeMaxG x C

variable (x C) in
/-- The primary fields at a vertex: the fields of its designated edge and its bound records. -/
structure PrimG where
  /-- Fields of the designated edge. -/
  own : EI x C
  /-- `bd^-`. -/
  bdm : Option (Fin (DG x C))
  /-- `bd^+`. -/
  bdp : Option (Fin (DG x C))

instance : Fintype (PrimG x C) :=
  Fintype.ofEquiv (EI x C × Option (Fin (DG x C)) × Option (Fin (DG x C)))
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun e => (e.own, e.bdm, e.bdp)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable (b) in
/-- The computed fields at a vertex (`tab:enc-fields-F` over `V^pot(𝔟)`): the copy of the incoming
*edge* payload, the record, the active bit, the stored node (a set with a word per vertex), the
pointer and the local free count. -/
structure CompG where
  /-- Copy of the incoming *edge* payload. -/
  copy : Option (Batch7.PF.BW (WcG x C))
  /-- The record. -/
  rcd : Batch7.PF.BW (rmaxG x C b)
  /-- `a_v`. -/
  act : Bool
  /-- The stored set. -/
  S : Finset (PV x C b)
  /-- The stored records. -/
  srec : PV x C b → Batch7.PF.BW (rmaxG x C b)
  /-- `ptr_v`. -/
  ptr : Option (PV x C b × Fin (KmaxG x + 1))
  /-- `F_v`. -/
  Fv : Fin (DG x C * (params x).Be + 1)

instance : Fintype (CompG b) :=
  Fintype.ofEquiv (Option (Batch7.PF.BW (WcG x C)) × Batch7.PF.BW (rmaxG x C b) × Bool ×
      Finset (PV x C b) × (PV x C b → Batch7.PF.BW (rmaxG x C b)) ×
      Option (PV x C b × Fin (KmaxG x + 1)) × Fin (DG x C * (params x).Be + 1))
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
      invFun := fun c => (c.copy, c.rcd, c.act, c.S, c.srec, c.ptr, c.Fv)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `out_v`. -/
def CompG.out (z : PV x C b) (c : CompG b) : Finset (PV x C b) := if c.act then c.S else {z}

/-- The words of the stored records. -/
def CompG.recs (c : CompG b) : PV x C b → List Bool := fun y => (c.srec y).toL

/-- The mass of a set of potential vertices. -/
def massG (S : Finset (PV x C b)) : ℕ := ∑ y ∈ S, pMass y

/-- The primary fields are of the format of `z`. -/
def PrimShapeG (z : PV x C b) (p : PrimG x C) : Prop :=
  (match desSlot z with | some s => p.own.WF s | none => p.own = EI.dflt x C) ∧
    (pKind z ≠ 0 → p.bdm = none ∧ p.bdp = none)

/-- The domains of the computed fields at `z`: a copy only if `z` receives an *edge* link;
`S_z ∋ z` of total mass at most `B_e`, connected in `Γ^pot(𝔟)`, with `|S_z| ≥ 2` if `a_z = 1` and
empty stored words outside `S_z`; `ptr_z` none or `(p, k)` with `p ≠ z`, `1 ≤ k ≤ ⌊log₂ B_e⌋` and
`(z, p)` counted by `pot_k` (`potPairs`), and `m(out_z) < 2^k` (the mass of the out-set, the
analogue of `|out_v| < 2^k` of Part F; `main.tex` Part G local system). -/
def CompShapeG (z : PV x C b) (c : CompG b) : Prop :=
  (incSlot z = none → c.copy = none) ∧
  z ∈ c.S ∧ massG c.S ≤ (params x).Be ∧
  (∀ a ∈ c.S, ∀ a' ∈ c.S, (Expo.restr (potGr b) c.S).Reachable a a') ∧
  (c.act = true → 2 ≤ c.S.card) ∧ (∀ w ∉ c.S, c.srec w = Batch7.PF.BW.nil _) ∧
  ∀ p kk, c.ptr = some (p, kk) → p ≠ z ∧ 1 ≤ (kk : ℕ) ∧ (pcode z, pcode p) ∈ potPairs x C b kk ∧
    massG (c.out z) < 2 ^ (kk : ℕ)

variable (b) in
/-- The local values of a present vertex. -/
abbrev VValG (z : PV x C b) := {pc : PrimG x C × CompG b // PrimShapeG z pc.1 ∧ CompShapeG z pc.2}

/-! ### Generic local computations of (C7) -/

/-- The terminals at a host `h` of a candidate. -/
def termsAtN {m : ℕ} (X : Expo.Cand m) (h : Fin m) : Finset (Fin m) :=
  (X.cuts.filter fun e => e.hu = h).image Expo.CutRec.u ∪
    (X.cuts.filter fun e => e.hv = h).image Expo.CutRec.v

/-- The compressed tree of `P` in `G` with terminals `Tm`, hosted by `h` (as
`Batch7.PF.compTreeLoc`, on any vertex set `Fin m`). -/
def compTreeLocN {m : ℕ} (Fr : Expo.Frame m) (G : SimpleGraph (Fin m)) (P Tm : Finset (Fin m))
    (h : Fin m) : Finset (Expo.CompRec m) :=
  let st := P.filter fun v => ∃ t ∈ Tm, ∃ t' ∈ Tm, ∃ p : (Expo.restr G P).Walk t t',
    p.IsPath ∧ v ∈ p.support
  let cv := Tm ∪ st.filter fun v => (st.filter (G.Adj v)).card = 3
  ((cv ×ˢ cv).filter fun uv => uv.1 < uv.2 ∧
      ∃ p : (Expo.restr G P).Walk uv.1 uv.2, p.IsPath ∧ 0 < p.length ∧
      ∀ z ∈ p.support, z ≠ uv.1 → z ≠ uv.2 → z ∉ cv).image fun uv =>
    ⟨h, uv.1, uv.2, if hp : ∃ p : (Expo.restr G P).Walk uv.1 uv.2, p.IsPath ∧ 0 < p.length then
      ((hp.choose.edges.map Fr.prio).min?).getD (toLex (0, 0)) else toLex (0, 0)⟩

/-- `F_loc` of `P` with terminals `Tm` (as `Batch7.PF.FlocLoc`). -/
def FlocLocN {m : ℕ} (D : ℕ) (Fr : Expo.Frame m) (G : SimpleGraph (Fin m)) (P Tm : Finset (Fin m)) :
    ℕ :=
  ∑ j ∈ Finset.Icc 1 D, ((P.image (Expo.comp (Expo.Tgt Fr G j) P)).filter fun Y =>
    Y ∩ Tm = ∅ ∧ Expo.status Fr Y j = .none).card

/-- The name `ν_θ(y)` computed locally (as `Batch7.PF.nuLoc`). -/
def nuLocN {m : ℕ} (X : Expo.Cand m) (Fr : Expo.Frame m) (G : SimpleGraph (Fin m))
    (P Tm : Finset (Fin m)) (θ : Expo.Cutoff) (y : Fin m) : Fin m :=
  let Y := Expo.comp (Expo.above Fr G θ) P y
  if hY : (Y ∩ Tm).Nonempty then
    let t := (Y ∩ Tm).min' hY
    if ht : (Expo.gcomp (Expo.labAbove X.ExtEdge θ) t ∩ X.terms).Nonempty then
      (Expo.gcomp (Expo.labAbove X.ExtEdge θ) t ∩ X.terms).min' ht else t
  else if hY' : Y.Nonempty then Y.min' hY' else y

/-! ### The checks (C1), (C2), (C5)-(C7) at a present vertex -/

variable (b) in
/-- **(C1), (C2) at a present vertex `z`**: direction check `b_ε = 0` at the issuer's port of a
retained arc, a code exactly if the edge is not in `T`; bound records allowed by `α^𝔟_v`,
`ω^𝔟_v` at an anchor. -/
structure VChecks12G (z : PV x C b) (p : PrimG x C) : Prop where
  /-- (C1). -/
  c1 : ∀ s, desSlot z = some s → (pKind z = 2 → p.own.b = false) ∧
    (p.own.code.isSome ↔ p.own.mb = false)
  /-- (C2). -/
  c2 : pKind z = 0 →
    (∀ j, p.bdm = some j →
      NF.digit (DG x C) (αb (params x) b (pTask z)).toNat ((j : ℕ) + 1) = false) ∧
    (∀ j, p.bdp = some j →
      NF.digit (DG x C) (ωb (params x) b (pTask z)).toNat ((j : ℕ) + 1) = true)

variable (b) in
/-- **The checks (C5)-(C7) at a present vertex `z`** (as `Batch7.PF.VChecks567`, over `V^pot(𝔟)`,
with masses and `ℓ_0 = 1`): `nb` are the neighbours at the slots of `z` (computed by the cell from
its present slots and received links), `rcE` the payload received on the *edge* link of the
incoming edge, `rcA` the payloads received on *assembly* links (sender, type, payload), and `X` the
candidate (over `V^pot(𝔟)`). -/
structure VChecks567G (X : Expo.Cand (nPV x C b)) (z : PV x C b) (p : PrimG x C) (c : CompG b)
    (nb : ESlot → Option (PV x C b)) (rcE : Option (List Bool))
    (rcA : Finset (PV x C b × ℕ × List Bool)) : Prop where
  /-- (C5) copy. -/
  c5copy : incSlot z ≠ none → c.copy.map Batch7.PF.BW.toL = rcE
  /-- (C5) record. -/
  c5rec : ∃ inc : Option (EI x C),
    (match incSlot z with
      | some s => ∃ w ei, c.copy.map Batch7.PF.BW.toL = some w ∧ decPayG s w = some ei ∧
          inc = some ei
      | none => inc = none) ∧
    c.rcd.toL = recWordG z ⟨p.own, inc, p.bdm, p.bdp, nb⟩
  /-- (C5) (A1). -/
  a1 : (z ∈ X.hosts → c.ptr = none ∧ (X.exposed z = true ∨ X.hmass z = 1 → c.act = false)) ∧
    (z ∉ X.hosts → c.ptr ≠ none)
  /-- (C5) (A2). -/
  a2 : c.act = false → c.S = {z} ∧ rcA = ∅
  /-- (C5): an inactive vertex stores its own record. -/
  c5node : c.act = false → (c.srec z).toL = c.rcd.toL
  /-- (C5): `F_z = 0` off the hosts. -/
  c5F : z ∉ X.hosts → (c.Fv : ℕ) = 0
  /-- (C6) with (A3) (masses, `ℓ_0 = 1`). -/
  c6 : c.act = true → ∃ dec : PV x C b × ℕ × List Bool → Finset (PV x C b) × (PV x C b → List Bool),
    (∀ q ∈ rcA, decNodeG q.1 q.2.2 = some (dec q)) ∧
    (c.srec z).toL = c.rcd.toL ∧
    (∀ q ∈ rcA, ∀ y ∈ (dec q).1, (c.srec y).toL = (dec q).2 y) ∧
    (∀ q ∈ rcA, ∀ q' ∈ rcA, q.1 ≠ q'.1 → Disjoint (dec q).1 (dec q').1) ∧
    (∀ q ∈ rcA, z ∉ (dec q).1) ∧
    c.S = insert z (rcA.biUnion fun q => (dec q).1) ∧
    ∃ vw, viewG c.S c.recs = some vw ∧
      Asm.IsTreeOn (Expo.restr vw.grT c.S) c.S ∧ Expo.IsLC vw.fr (Expo.restr vw.grT c.S) c.S z ∧
      Asm.Fr vw.fr (Expo.restr vw.grT c.S) 1 c.S = ↑(insert {z} (rcA.image fun q => (dec q).1)) ∧
      ∀ q ∈ rcA, 2 ^ q.2.1 ≤ massG c.S ∧ massG c.S < 2 ^ (q.2.1 + 1)
  /-- (C7a), (C7b) at a host. -/
  c7 : z ∈ X.hosts → ∃ vw, viewG (c.out z) c.recs = some vw ∧
    let P := c.out z
    let G := Expo.restr vw.grT P
    let Fr := vw.fr
    let Tm := termsAtN X z
    massG P = X.hmass z ∧ (X.exposed z = true → P = {z}) ∧
    (∀ a ∈ P, ∀ a' ∈ P, G.Reachable a a') ∧
    (∀ a a' : PV x C b, (vw.grT.Adj a a' ∧ a ∈ P ∧ a' ∉ P) ↔
        ∃ cr ∈ X.cuts, (cr.u = a ∧ cr.v = a' ∧ cr.hu = z) ∨ (cr.u = a' ∧ cr.v = a ∧ cr.hv = z)) ∧
    (∀ a a' : PV x C b, ∀ cr ∈ X.cuts, vw.grT.Adj a a' → a ∈ P → a' ∉ P →
      ((cr.u = a ∧ cr.v = a' ∧ cr.hu = z) ∨ (cr.u = a' ∧ cr.v = a ∧ cr.hv = z)) →
      cr.prio = Fr.prio s(a, a')) ∧
    compTreeLocN Fr G P Tm z = X.comps.filter (fun cr => cr.host = z) ∧
    (∀ t ∈ Tm, ∀ j ∈ Finset.Icc 1 (DG x C),
      Expo.status Fr (Expo.comp (Expo.Tgt Fr G j) P t) j = X.status t j) ∧
    (∀ j ∈ Finset.Icc 1 (DG x C), ∀ y ∈ P, Expo.comp (Expo.Tgt Fr G j) P y ∩ Tm = ∅ →
      Expo.status Fr (Expo.comp (Expo.Tgt Fr G j) P y) j ≠ .conflict) ∧
    (c.Fv : ℕ) = FlocLocN (DG x C) Fr G P Tm ∧
    ∀ y ∈ P, ∀ w, vw.gr.Adj y w → ¬ vw.grT.Adj y w → ∀ cd, vw.code y w = some cd →
      cd.1.check (wN x C) (pName (nuLocN X Fr G P Tm (.prio (Fr.prio s(y, w))) y))

end Vertex

end

end G

end PaperII.Batch8
