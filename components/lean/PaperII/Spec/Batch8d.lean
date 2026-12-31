/-
Paper II (`../paper/main.tex`, Appendix A, Part G, lines 8724-8990 of the working tree
of 2026-12-29): draft statements of batch 8, part d: the parts of G.3 that do not involve the local
system `𝓛_{𝔟,F,𝔛}`: the prepared arrays (`enc:paths` (i)) and the potential graph of the weighted
assembly with its count of potential pairs (`enc:assembly`, second part).

Statements only. Tier **M**. Nothing here depends on `TandonHyp`.

| Label | Statements | Tier |
|---|---|---|
| enc:paths (i) | `G.Arrays`, `G.ArrayChecks`, `G.PathsM` | M |
| enc:assembly (potential pairs) | `G.potAdj`, `G.potPairs`, `G.AssemblyPotM` | M |

Not stated in batch 8 (they need the local system of Part F, `tab:enc-fields-F` and
`tab:enc-checks-F`, which the Part F batch has not yet formalised): `enc:def-blocks`, the routing
lists and (L5) of `enc:paths` (ii)-(iii), the first claim of `enc:assembly`, the local system
`𝓛_{𝔟,F,𝔛}` and the trial system, `enc:payload`, `enc:bijection`, `enc:parameters`, and the final
statement `EncReductionExplicit`.

Modelling choices.
1. *Arrays.* First segments are indexed by `Fin h̄` (index `k` is level `k + 1`), second segments
   by `Fin (h - h̄)` (index `k` is level `h̄ + 1 + k`); a second segment is `Option` (absent or
   present) at every task. Entries are `Option (Fin n)` (`none` is null); "an index in
   `Ball_{4^j}(v)`" is the distance clause of the conclusion rather than a restriction of the domain.
2. *Steps.* The step of side `hd` at level `j` from `x` is `own_j(x)`, that of side `tl` is `x` if
   `sel_j(x) = 1` and `thr_j(x)` otherwise; a missing field (a task outside `V_j(𝔯)`, (D7)) gives
   null, as in `G.hdFrom`, `G.tlFrom`.
3. *Potential vertices* are the codes of `G.Vpot` (Batch 8c); masses `1` for anchors and permanent
   ports and `4^i` for potential hosted ports of level `i`.
-/
import PaperII.Spec.Batch8c

namespace PaperII.Batch8

namespace G

open Finset RingCSPSpec PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

/-! ## enc:paths (i) -/

section Paths

variable {K : KeyData} {P : GParams}

/-- The step of side `s` at level `j` from `x` (`G.hdFrom`, `G.tlFrom`). -/
def pstep (r : ORec K P) (s : Side) (j : ℕ) (x : Fin K.n) : Option (Fin K.n) :=
  if h : j < P.h then
    if x ∈ Vr r j then
      match s with
      | .hd => (r ⟨j, h⟩ x).own
      | .tl => if (r ⟨j, h⟩ x).sel = true then some x else (r ⟨j, h⟩ x).thr
    else none
  else none

variable (K P) in
/-- The array fields: first segments at every task and (possibly absent) second segments. -/
structure Arrays where
  /-- `a^s_{k+1}(v)`. -/
  first : Side → Fin P.hbar → Fin K.n → Option (Fin K.n)
  /-- `(b^s_{h̄+1+k}(v))`, or absent. -/
  second : Fin K.n → Option (Side → Fin (P.h - P.hbar) → Option (Fin K.n))

/-- The array checks (L1)-(L4) of `enc:paths` at `𝔯`. -/
def ArrayChecks (r : ORec K P) (A : Arrays K P) : Prop :=
  -- (L1)
  (∀ s v (h0 : 0 < P.hbar), A.first s ⟨0, h0⟩ v = pstep r s 0 v) ∧
  (∀ v g, A.second v = some g → ∀ s (h0 : 0 < P.h - P.hbar), g s ⟨0, h0⟩ = pstep r s P.hbar v) ∧
  -- (L2)
  (∀ s v (k : ℕ) (hk : k + 1 < P.hbar), A.first s ⟨k, by omega⟩ v = none →
    A.first s ⟨k + 1, hk⟩ v = none) ∧
  (∀ v g, A.second v = some g → ∀ s (k : ℕ) (hk : k + 1 < P.h - P.hbar),
    g s ⟨k, by omega⟩ = none → g s ⟨k + 1, hk⟩ = none) ∧
  -- (L3)
  (∀ s v (k : ℕ) (hk : k + 1 < P.hbar) x, A.first s ⟨k, by omega⟩ v = some x →
    A.first s ⟨k + 1, hk⟩ v = pstep r s (k + 1) x) ∧
  (∀ v g, A.second v = some g → ∀ s (k : ℕ) (hk : k + 1 < P.h - P.hbar) x,
    g s ⟨k, by omega⟩ = some x → g s ⟨k + 1, hk⟩ = pstep r s (P.hbar + 1 + k) x) ∧
  -- (L4)
  ∀ v, (A.second v).isSome ↔ v ∈ Vr r P.hbar

/-- The path of side `s` started at level `j0` from `v` (`G.hdFrom` or `G.tlFrom`). -/
def pathFrom (r : ORec K P) (s : Side) (j0 : ℕ) (v : Fin K.n) (k : ℕ) : Option (Fin K.n) :=
  match s with
  | .hd => hdFrom r j0 v k
  | .tl => tlFrom r j0 v k

end Paths

/-- **enc:paths (i).** Tier **M**.

Paper: "For every `𝔯 ∈ 𝓡_𝔟`, exactly one value of the array fields passes (L1)-(L4), namely
`a^hd_j(v) = hd_j(v)`, `a^tl_j(v) = tl_j(v)`, and `b^hd_j(v)`, `b^tl_j(v)` the entries of level `j`
of the head and tail paths started at level `h̄` from `v`; it does not depend on transcripts, codes
or requests. For every `v` and `j > h̄`, `hd_j(v) = b^hd_j(hd_h̄(v))` and `tl_j(v) = b^tl_j(tl_h̄(v))`
if `hd_h̄(v)`, respectively `tl_h̄(v)`, is not null, and then it lies in `V_h̄(𝔯)`. Every non-null
entry of level `j` lies at distance less than `4^j` from the task of its segment start."

Formal: for every `KeyData` with `Good`, parameters with `Pos`, exterior branch and `𝔯 ∈ 𝓡_𝔟`.
"Does not depend on transcripts, codes or requests" holds by construction (the checks read only
`𝔯`). "Lies in `V_h̄(𝔯)`" is stated for `h̄ ≥ 1` (for `h̄ = 0` the entry is `v ∈ V_0 = V`).
Distances are extended distances in the graph underlying `G_0^𝔟`. -/
def PathsM : Prop :=
  ∀ (K : KeyData) (P : GParams), K.Good → P.Pos → ∀ b ∈ extBranches K P, ∀ r ∈ recs (P := P) b,
    (∃! A : Arrays K P, ArrayChecks r A) ∧
    (∀ A : Arrays K P, ArrayChecks r A →
      (∀ s (k : Fin P.hbar) v, A.first s k v = pathFrom r s 0 v (k + 1)) ∧
      (∀ v g, A.second v = some g → ∀ s (k : Fin (P.h - P.hbar)),
        g s k = pathFrom r s P.hbar v (k + 1))) ∧
    (∀ s v w (j : ℕ), P.hbar < j → j ≤ P.h → pathFrom r s 0 v P.hbar = some w →
      pathFrom r s 0 v j = pathFrom r s P.hbar w (j - P.hbar) ∧ w ∈ Vr r P.hbar) ∧
    (∀ s v (j : ℕ) x, 1 ≤ j → pathFrom r s 0 v j = some x →
      (undir (G0 P b)).edist v x < 4 ^ j) ∧
    ∀ s v (j : ℕ) x, 1 ≤ j → pathFrom r s P.hbar v j = some x →
      (undir (G0 P b)).edist v x < 4 ^ (P.hbar + j)

/-! ## enc:assembly: the potential graph and its pairs -/

section Pot

variable (x : RedInput) (C : ℕ)

/-- The mass of a potential vertex (`G.Vpot` codes): `4^i` for a potential hosted port of level
`i`, else `1`. -/
def potMass (y : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := if y.1 = 2 then 4 ^ y.2.1 else 1

/-- The task of a potential vertex: the anchor's task, the permanent port's end, the hosted port's
task. -/
def potTask (y : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  if y.1 = 0 then y.2.1
  else if y.1 = 1 then
    ((((keyData x C).tests[y.2.1 / 2]?).map fun t => if y.2.1 % 2 = 0 then (t.1 : ℕ) else t.2)).getD 0
  else y.2.2.2.2.2

/-- The fixed path of a task `v`: its anchor, then its permanent ports in increasing order. -/
def fixedPath (v : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (0, v, 0, 0, 0, 0) ::
    ((List.range (2 * (keyData x C).r')).filter fun p => potTask x C (1, p, 0, 0, 0, 0) = v).map
      fun p => (1, p, 0, 0, 0, 0)

/-- **The adjacency of `Γ^pot(𝔟)`** (`enc:assembly`): for every task `v`, the copy edges of its
fixed path, an edge from the last vertex of that path to every potential hosted port of `v`, and an
edge between every two potential hosted ports of `v`; the item edges of the test pairs; an edge
from every potential hosted port `(i,ρ,y,k,x)` with `x ≠ y` to `(i,ρ,y,k,y)`; and the dummy edges
between the anchors `v`, `v+1`. -/
def potAdj (b : ExtBranch (keyData x C)) (y z : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  y ∈ Vpot x C b ∧ z ∈ Vpot x C b ∧ y ≠ z ∧
  ((∃ v, ∃ k, (fixedPath x C v)[k]? = some y ∧ (fixedPath x C v)[k + 1]? = some z) ∨
   (∃ v, (fixedPath x C v).getLast? = some y ∧ z.1 = 2 ∧ potTask x C z = v) ∨
   (y.1 = 2 ∧ z.1 = 2 ∧ potTask x C y = potTask x C z) ∨
   (y.1 = 1 ∧ z.1 = 1 ∧ y.2.1 / 2 = z.2.1 / 2) ∨
   (y.1 = 2 ∧ z.1 = 2 ∧ y.2.2.2.2.2 ≠ y.2.2.2.1 ∧
      z = (2, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.1)) ∨
   (y.1 = 0 ∧ z.1 = 0 ∧ z.2.1 = y.2.1 + 1))

/-- The symmetric potential graph on the vertex codes. -/
def potGraph (b : ExtBranch (keyData x C)) : SimpleGraph (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  SimpleGraph.fromRel (potAdj x C b)

/-- The pairs `(v, p)` of potential vertices with `m(v) < 2^k` joined by a walk of `Γ^pot(𝔟)`
whose vertices have total mass less than `2^{k+1}`. -/
def potPairs (b : ExtBranch (keyData x C)) (k : ℕ) :
    Set ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :=
  {q | q.1 ∈ Vpot x C b ∧ q.2 ∈ Vpot x C b ∧ potMass q.1 < 2 ^ k ∧
    ∃ w : (potGraph x C b).Walk q.1 q.2, (w.support.map potMass).sum < 2 ^ (k + 1)}

end Pot

/-- **enc:assembly** (potential pairs). Tier **M**.

Paper: "For every `k`, the number of pairs `(v,p)` of potential vertices with `m(v) < 2^k` that are
joined by a path of total mass less than `2^{k+1}` in the graph `Γ^pot(𝔟)` [...] is at most
`pot_k = (n+2r')2^{c_a 2^k λ}` for a constant `c_a` [...]. The graph `Γ^pot(𝔟)` [...] is computed
from `𝔟` and contains `Γ(𝔟,𝔯)` for every `𝔯 ∈ 𝓡_𝔟`."

Formal: a constant `c_a` (for every `B`, `C`) such that for reduction inputs with `Hyp B C` and
`NF.Defined x`, the parameters `params x`, every exterior branch and `k`, the set `potPairs` has at
most `(n+2r') 2^{c_a 2^k λ}` elements (`Set.ncard`, with finiteness).
Deviations: "path" is a walk (a walk of total mass `< 2^{k+1}` contains a path between its ends of
no larger mass, so the pairs are the same). The containment of `Γ(𝔟,𝔯)` in `Γ^pot(𝔟)` is not
stated (it needs the identification of the vertices of `copyData` with potential vertices, which
the local system of G.3 would fix). -/
def AssemblyPotM : Prop :=
  ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ ca : ℕ, ∀ x : RedInput, x.Hyp B C → NF.Defined x →
    ∀ b ∈ extBranches (keyData x C) (params x), ∀ k : ℕ,
      (potPairs x C b k).Finite ∧
      (potPairs x C b k).ncard ≤
        ((keyData x C).n + 2 * (keyData x C).r') * 2 ^ (ca * 2 ^ k * (params x).lam)

end

end G

end PaperII.Batch8
