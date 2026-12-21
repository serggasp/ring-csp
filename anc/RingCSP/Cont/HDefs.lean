module

public import RingCSP.SpecCont
public import RingCSP.Cont.KDefs
public import RingCSP.Cont.WDefs

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

/-! ## Arcs -/

/-- The arc with index `i` as `(tail, head)`. -/
def arcAt (G : Digraph) (i : ℕ) : ℕ × ℕ :=
  ((G.arcs.getD i (0, 0, 0)).1, (G.arcs.getD i (0, 0, 0)).2.1)

/-- The weight of the arc with index `i`. -/
def arcC (G : Digraph) (i : ℕ) : ℕ := (G.arcs.getD i (0, 0, 0)).2.2

/-- The tails of a set of arcs. -/
def tailsOf (G : Digraph) (S : Finset ℕ) : Finset ℕ := S.image fun i => (arcAt G i).1

/-- The heads of a set of arcs. -/
def headsOf (G : Digraph) (S : Finset ℕ) : Finset ℕ := S.image fun i => (arcAt G i).2

/-- The vertices of a set of arcs. -/
def vertsOf (G : Digraph) (S : Finset ℕ) : Finset ℕ := tailsOf G S ∪ headsOf G S

/-- The sub-digraph with the arcs whose index lies in `A` (same vertices and weight bound). -/
def restrictG (G : Digraph) (A : Finset ℕ) : Digraph :=
  ⟨G.n, G.W, ((List.range G.arcs.length).filter fun i => decide (i ∈ A)).map
    fun i => G.arcs.getD i (0, 0, 0)⟩

/-! ## Linkages -/

/-- A linkage: arcs of `G`, out- and in-degrees `≤ 1`, no directed cycle. -/
def IsLinkage (G : Digraph) (S : Finset ℕ) : Prop :=
  S ⊆ range G.arcs.length ∧
    (∀ i ∈ S, ∀ j ∈ S, (arcAt G i).1 = (arcAt G j).1 → i = j) ∧
    (∀ i ∈ S, ∀ j ∈ S, (arcAt G i).2 = (arcAt G j).2 → i = j) ∧
    ∀ T ∈ S.powerset, T.Nonempty → ¬ headsOf G T ⊆ tailsOf G T

instance (G : Digraph) (S : Finset ℕ) : Decidable (IsLinkage G S) := by
  unfold IsLinkage; infer_instance

/-- First vertices `X` of the paths. -/
def lkX (G : Digraph) (S : Finset ℕ) : Finset ℕ := tailsOf G S \ headsOf G S

/-- Internal vertices `I` of the paths. -/
def lkI (G : Digraph) (S : Finset ℕ) : Finset ℕ := tailsOf G S ∩ headsOf G S

/-- Last vertices `Y` of the paths. -/
def lkY (G : Digraph) (S : Finset ℕ) : Finset ℕ := headsOf G S \ tailsOf G S

/-- `M` (pairs `(y, x)`) is a perfect matching between `Y` and `X`. -/
def IsPM (X Y : Finset ℕ) (M : Finset (ℕ × ℕ)) : Prop :=
  M ⊆ Y ×ˢ X ∧ (∀ y ∈ Y, (M.filter fun p => p.1 = y).card = 1) ∧
    ∀ x ∈ X, (M.filter fun p => p.2 = x).card = 1

instance (X Y : Finset ℕ) (M : Finset (ℕ × ℕ)) : Decidable (IsPM X Y M) := by
  unfold IsPM; infer_instance

/-- The successor map of `S ∪ M`: along the arc of `S` leaving `v` if any, else along the pair of
`M` leaving `v` (0 if neither exists; only used on the vertices of `S`). -/
def lkSucc (G : Digraph) (S : Finset ℕ) (M : Finset (ℕ × ℕ)) (v : ℕ) : ℕ :=
  if (S.filter fun i => (arcAt G i).1 = v).Nonempty then
    (S.filter fun i => (arcAt G i).1 = v).sup fun i => (arcAt G i).2
  else (M.filter fun p => p.1 = v).sup Prod.snd

/-- `S ∪ M` is a single cycle: the successor map has one orbit on the vertices of `S`. -/
def Compat (G : Digraph) (S : Finset ℕ) (M : Finset (ℕ × ℕ)) : Prop :=
  ∀ v ∈ vertsOf G S, ∀ w ∈ vertsOf G S, ∃ j ≤ (vertsOf G S).card, (lkSucc G S M)^[j] v = w

instance (G : Digraph) (S : Finset ℕ) (M : Finset (ℕ × ℕ)) : Decidable (Compat G S M) := by
  unfold Compat; infer_instance

/-- A class `(X, I, Y, M)`. -/
abbrev HClass : Type := Finset ℕ × Finset ℕ × Finset ℕ × Finset (ℕ × ℕ)

/-- `S` is an `(X, Y)`-linkage through `I` compatible with the perfect matching `M`
(`S ∈ 𝓛(X, I, Y, M)`). -/
def LinkElig (G : Digraph) (k : HClass) (S : Finset ℕ) : Prop :=
  IsLinkage G S ∧ lkX G S = k.1 ∧ lkI G S = k.2.1 ∧ lkY G S = k.2.2.1 ∧
    IsPM k.1 k.2.2.1 k.2.2.2 ∧ Compat G S k.2.2.2

instance (G : Digraph) (k : HClass) (S : Finset ℕ) : Decidable (LinkElig G k S) := by
  unfold LinkElig; infer_instance

/-- The tie-breaking arc weights `wt'_i = m 2^m c_i + 2^m − 2^{m−1−i}`. -/
def hWt (G : Digraph) : ℕ → ℕ :=
  lexWt (G.arcs.length * 2 ^ G.arcs.length) G.arcs.length (arcC G)

/-- KKN's family `𝒮`: the empty set and the canonical linkages `K(X, I, Y, M)`. -/
noncomputable def memH (G : Digraph) (S : Finset ℕ) : Bool := by
  classical
  exact decide (S = ∅ ∨ ∃ k : HClass, IsCanon (LinkElig G) (hWt G) k S)

/-- The perfect matchings tried by the oracle: the sorted `Y` zipped with each permutation of
the sorted `X`. -/
def pmList (X Y : Finset ℕ) : List (Finset (ℕ × ℕ)) :=
  (X.sort (· ≤ ·)).permutations.map fun xs => ((Y.sort (· ≤ ·)).zip xs).toFinset

/-- The membership oracle of `clm:ham-member`: `S = ∅`, or `S` is a linkage and for some
listed matching `M` compatible with `S`, no linkage `S'` of `|S|` arcs in the same class is
lighter. -/
def memHOracle (G : Digraph) (S : Finset ℕ) : Bool :=
  decide (S = ∅) ||
    (decide (IsLinkage G S) &&
      (pmList (lkX G S) (lkY G S)).any fun M =>
        decide (LinkElig G (lkX G S, lkI G S, lkY G S, M) S) &&
          decide (∀ S' ∈ (range G.arcs.length).powersetCard S.card,
            LinkElig G (lkX G S, lkI G S, lkY G S, M) S' → setWt (hWt G) S ≤ setWt (hWt G) S'))

/-! ## Parameters and containers -/

/-- `L = ⌊log₂ (n + 4)⌋` (`≥ 2`). -/
def hLog (n : ℕ) : ℕ := Nat.log 2 (n + 4)

/-- `ℓ = ⌊n / L²⌋ + 1`. -/
def hEll (n : ℕ) : ℕ := n / hLog n ^ 2 + 1

/-- `d = 72 (⌊n/ℓ⌋ + 1)²`. -/
def hD (n : ℕ) : ℕ := 72 * (n / hEll n + 1) ^ 2

/-- The containers of the Hamiltonian family of `G` (ground set: the arc indices). -/
noncomputable def hConts (G : Digraph) : Finset (Finset ℕ) :=
  containers G.arcs.length (hEll G.n) (hD G.n) (memH G)

/-! ## Cycles as arc sets -/

/-- A directed cycle as a set of arcs: nonempty, degrees `≤ 1`, every head is a tail and no
proper nonempty subset is closed (one cycle). -/
def IsCycleArcs (G : Digraph) (A : Finset ℕ) : Prop :=
  A ⊆ range G.arcs.length ∧ A.Nonempty ∧
    (∀ i ∈ A, ∀ j ∈ A, (arcAt G i).1 = (arcAt G j).1 → i = j) ∧
    (∀ i ∈ A, ∀ j ∈ A, (arcAt G i).2 = (arcAt G j).2 → i = j) ∧
    headsOf G A = tailsOf G A ∧
    ∀ T ∈ A.powerset, T.Nonempty → headsOf G T ⊆ tailsOf G T → T = A

/-- The vertex set of a cycle. -/
def cycVerts (G : Digraph) (A : Finset ℕ) : Finset ℕ := tailsOf G A

end RingCSP.Cont
