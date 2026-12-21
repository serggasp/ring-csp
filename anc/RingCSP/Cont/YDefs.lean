module

public import RingCSP.Cont.SCDefs
public import RingCSP.Cont.HDefs

@[expose] public section

namespace RingCSP.Cont.Y

open Finset RingCSPSpecCont RingCSP.Cont

/-- The three problems. -/
inductive YMode where
  | long
  | pc
  | orient
deriving DecidableEq

/-- The largest of two optional numbers. -/
def optMax : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (max a b)

variable (I : VDigraph)

/-- `Σ_v vw(v)`. -/
def vwSum : ℕ := I.vw.sum

/-- `u_j` (`1 ≤ j ≤ n − 1`): the `j`-th vertex `≠ r`, in increasing order. -/
def yOther (r j : ℕ) : ℕ := if j ≤ r then j - 1 else j

/-- The weight bound of `D_r`. -/
def yW : ℕ := (vwSum I + 1) * (I.G.W + 1)

/-- The weight in `D_r` of an arc of `G` of weight `w`. -/
def yArcWt (mode : YMode) (w : ℕ) : ℕ :=
  match mode with
  | .long => 0
  | .pc => w
  | .orient => (vwSum I + 1) * w

/-- The weight of the detour `a_{j−1} → u⁻` into `u`. -/
def yDetWt (mode : YMode) (u : ℕ) : ℕ :=
  match mode with
  | .long => 1
  | _ => I.vw.getD u 0

/-- The digraph `D_r` for the arc set `A` (`ab`: all bypasses, for a depot). -/
def yD (mode : YMode) (r : ℕ) (ab : Bool) (A : Finset ℕ) : Digraph where
  n := 3 * I.G.n
  W := yW I
  arcs :=
    (((List.range I.G.n).filter (· ≠ r)).map fun u => (2 * u, 2 * u + 1, 0)) ++
    (((List.range I.G.arcs.length).filter (· ∈ A)).map fun i =>
      let a := I.G.arcs.getD i (0, 0, 0)
      (2 * a.1 + 1, 2 * a.2.1, yArcWt I mode a.2.2)) ++
    [(2 * r, 2 * I.G.n, 0), (2 * I.G.n + (I.G.n - 1), 2 * r + 1, 0)] ++
    ((List.range' 1 (I.G.n - 1)).flatMap fun j =>
      let u := yOther r j
      [(2 * I.G.n + (j - 1), 2 * u, yDetWt I mode u), (2 * u + 1, 2 * I.G.n + j, 0)] ++
        (if ab || decide (r < u) then [(2 * I.G.n + (j - 1), 2 * I.G.n + j, 0)] else []))

/-- The cycle `c` uses only arcs of `G` with indices in `A`. -/
def ArcsIn (A : Finset ℕ) (c : List ℕ) : Prop :=
  ∀ i < c.length, ∃ j ∈ A, j < I.G.arcs.length ∧
    arcAt I.G j = (c.getD i 0, c.getD ((i + 1) % c.length) 0)

/-- `I` without its depot. -/
def noDep : VDigraph := { I with dep := 0 }

/-- The weight in `D_r` of the Hamiltonian cycle of a cycle `c` of `G`. -/
def yModeWt (mode : YMode) (c : List ℕ) : ℕ :=
  match mode with
  | .long => I.G.n - c.length
  | .pc => I.pcCost c
  | .orient => (vwSum I + 1) * I.cycWt c + (vwSum I - I.prize c)

/-- The candidate answer of one `D_r` from its weight counts `cs` (index = weight). -/
def yComb (mode : YMode) (b : ℕ) (cs : List ℕ) : Option ℕ :=
  match mode with
  | .pc => (List.range cs.length).find? fun e => cs.getD e 0 ≠ 0
  | .long => ((List.range cs.length).find? fun e => cs.getD e 0 ≠ 0).map fun e => I.G.n - e
  | .orient =>
    ((List.range cs.length).filter fun e => cs.getD e 0 ≠ 0 ∧ e / (vwSum I + 1) ≤ b).foldl
      (fun acc e => optMax acc (some (vwSum I - e % (vwSum I + 1)))) none

/-- The roots and the bypass flag: all vertices without a depot, the depot alone with one. -/
def yRoots : List ℕ × Bool :=
  if I.dep = 0 then (List.range I.G.n, false) else ([I.dep - 1], true)

/-- The answer from the listed arc sets `sets` (`b`: the budget, for `orient` only). -/
noncomputable def yAnswer (mode : YMode) (b : ℕ) (sets : List (Finset ℕ)) : Option ℕ :=
  ((yRoots I).1.flatMap fun r => sets.map fun A =>
      yComb I mode b (yD I mode r (yRoots I).2 A).hamCounts).foldl
    (fun acc o => if mode = .pc then optMin acc o else optMax acc o) none

/-- The listed arc sets: `insert i C` for the containers `C` of phase H and the arcs `i`. -/
noncomputable def yListed (G : Digraph) : List (Finset ℕ) :=
  (hConts G).toList.flatMap fun C => (List.range G.arcs.length).map fun i => insert i C

end RingCSP.Cont.Y
