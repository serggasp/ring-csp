module

public import RingCSP.SpecHamSparse

@[expose] public section

namespace RingCSPSpecHamSparse.ZDigraph

open Classical

noncomputable section

variable (G : ZDigraph)

/-- The number of arcs. -/
def m : ℕ := G.arcs.length

/-- Tail, head and cost of the arc with index `j` (junk `0` beyond the end). -/
def tl (j : ℕ) : ℕ := (G.arcs.getD j (0, 0, 0)).1
def hd (j : ℕ) : ℕ := (G.arcs.getD j (0, 0, 0)).2.1
def cst (j : ℕ) : ℤ := (G.arcs.getD j (0, 0, 0)).2.2

/-- Tails and heads of a set of arc indices. -/
def tails (N : Finset ℕ) : Finset ℕ := N.image G.tl
def heads (N : Finset ℕ) : Finset ℕ := N.image G.hd

/-- A connector set of size `r`. -/
def IsConn (r : ℕ) (N : Finset ℕ) : Prop :=
  N.card = r ∧ (∀ j ∈ N, j < G.m) ∧ Set.InjOn G.tl N ∧ Set.InjOn G.hd N

/-- The head of the arc of `N` leaving `x` (junk `0` if there is none). -/
def headOf (N : Finset ℕ) (x : ℕ) : ℕ :=
  if h : ∃ j ∈ N, G.tl j = x then G.hd h.choose else 0

/-- A routing for `(X, Y)`. -/
def IsRouting (X Y : Finset ℕ) (ρ : ℕ → ℕ) : Prop :=
  Set.BijOn ρ Y X ∧ ∀ u ∈ X ∩ Y, ρ u = u

/-- `N` completes `ρ`: `ρ ∘ headOf N` has one orbit on the tails of `N`. -/
def Completes (N : Finset ℕ) (ρ : ℕ → ℕ) : Prop :=
  ∀ x ∈ G.tails N, ∀ x' ∈ G.tails N, ∃ k : ℕ, (fun v => ρ (G.headOf N v))^[k] x = x'

/-- The cost of a set of arc indices. -/
def cost (N : Finset ℕ) : ℤ := ∑ j ∈ N, G.cst j

/-- The heads listed in increasing order of the tails. -/
def headList (N : Finset ℕ) : List ℕ := ((G.tails N).sort (· ≤ ·)).map (G.headOf N)

/-- `N'` precedes `N` in the weighted lexicographic order. -/
def Prec (N' N : Finset ℕ) : Prop :=
  G.cost N' < G.cost N ∨ (G.cost N' = G.cost N ∧ List.Lex (· < ·) (G.headList N') (G.headList N))

/-- `N'` is a connector set for the same `(X, Y)` as `N`. -/
def SameEnds (r : ℕ) (N' N : Finset ℕ) : Prop :=
  G.IsConn r N' ∧ G.tails N' = G.tails N ∧ G.heads N' = G.heads N

/-- Membership in ALSX's family `F`. -/
def InF (r : ℕ) (N : Finset ℕ) : Prop :=
  G.IsConn r N ∧ ∃ ρ, IsRouting (G.tails N) (G.heads N) ρ ∧ G.Completes N ρ ∧
    ∀ N', G.SameEnds r N' N → G.Prec N' N → ¬ G.Completes N' ρ

/-- The family `F`. -/
def Fam (r : ℕ) : Finset (Finset ℕ) := ((Finset.range G.m).powersetCard r).filter (G.InF r)

/-- `F_Z`: the members of `F` that contain `Z`. -/
def FamZ (r : ℕ) (Z : Finset ℕ) : Finset (Finset ℕ) := (G.Fam r).filter (Z ⊆ ·)

/-- The arc `j` belongs to `H_Z`. -/
def InH (r : ℕ) (Z : Finset ℕ) (j : ℕ) : Prop :=
  (G.FamZ r Z).card ≤ alsxD G.n r * (G.FamZ r (insert j Z)).card

/-- The mask of `H_Z`. -/
def maskZ (r : ℕ) (Z : Finset ℕ) : List Bool :=
  (List.range G.m).map fun j => decide (G.InH r Z j)

/-- The index of `Z` (`|Z| < r`): base `n²` digits, the elements of `Z` in increasing order, then
`n² − 1` (no arc index, as `m ≤ n² − n`), least significant digit first. -/
def encZ (r : ℕ) (Z : Finset ℕ) : ℕ :=
  ((Z.sort (· ≤ ·) ++ List.replicate (r - Z.card) (G.n * G.n - 1)).zipIdx.map
    fun p => p.1 * (G.n * G.n) ^ p.2).sum

/-- The sets `Z` that the algorithm visits. -/
def IsZ (r : ℕ) (Z : Finset ℕ) : Prop := Z.card < r ∧ ∀ j ∈ Z, j < G.m

/-- The `i`-th entry of the list. -/
def entry (r i : ℕ) : Option (List Bool) :=
  if h : ∃ Z, G.IsZ r Z ∧ G.encZ r Z = i ∧ (G.FamZ r Z).Nonempty then
    some (G.maskZ r h.choose) else none

/-- The arc indices of a Hamiltonian cycle `s`. -/
def hamArcs (s : Fin G.n → Fin G.n) : Finset ℕ :=
  (Finset.range G.m).filter fun j => ∃ h : G.tl j < G.n, (s ⟨G.tl j, h⟩ : ℕ) = G.hd j

/-- The weighted lexicographic order on Hamiltonian cycles. -/
def HamPrec (s' s : Fin G.n → Fin G.n) : Prop :=
  G.hamCost s' < G.hamCost s ∨ (G.hamCost s' = G.hamCost s ∧
    List.Lex (· < ·) (List.ofFn fun v => (s' v : ℕ)) (List.ofFn fun v => (s v : ℕ)))

/-- `s` is the canonical (first) Hamiltonian cycle. -/
def IsCanon (s : Fin G.n → Fin G.n) : Prop := G.IsHam s ∧ ∀ s', G.IsHam s' → ¬ G.HamPrec s' s

end

end RingCSPSpecHamSparse.ZDigraph
