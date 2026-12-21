module

public import RingCSP.Cont.HDefs
public import RingCSP.Cont.SCDefs
public import RingCSP.Cont.EDefs
public import RingCSP.Cont.IODefs
public import RingCSP.Cont.KMDefs

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

/-! ## Padding -/

/-- `δ = max 1 ⌈log₂ (n − 1)⌉`. -/
def tDelta (n : ℕ) : ℕ := max 1 (Nat.clog 2 (n - 1))

/-- The padded number of vertices `2^δ + 1`. -/
def padN (n : ℕ) : ℕ := 2 ^ tDelta n + 1

/-- Vertex `0` replaced by the path `0 → n → … → n'−1` of weight-0 arcs; the out-arcs of `0`
leave from `n' − 1`. -/
def padG (G : Digraph) : Digraph :=
  ⟨padN G.n, G.W,
    (G.arcs.map fun a =>
        (if a.1 = 0 ∧ G.n < padN G.n then padN G.n - 1 else a.1, a.2.1, a.2.2)) ++
      (List.range (padN G.n - G.n)).map fun j => (if j = 0 then 0 else G.n + j - 1, G.n + j, 0)⟩

/-! ## Branching on vertices of large out-degree -/

/-- `Δ = (⌊log₂ n⌋ + 1)^4`. -/
def tDeg (n : ℕ) : ℕ := (Nat.log 2 n + 1) ^ 4

/-- The indices of the out-arcs of `v`. -/
def outIdx (G : Digraph) (v : ℕ) : List ℕ :=
  (List.range G.arcs.length).filter fun i => (arcAt G i).1 = v

/-- The vertices of out-degree `> Δ`. -/
def highV (G : Digraph) : List ℕ :=
  (List.range G.n).filter fun v => tDeg G.n < (outIdx G v).length

/-- All choices of one element in each list. -/
def choiceLists : List (List ℕ) → List (List ℕ)
  | [] => [[]]
  | o :: os => o.flatMap fun i => (choiceLists os).map (i :: ·)

/-- The branches: the arcs leaving low-degree vertices plus one chosen out-arc of each
high-degree vertex. -/
def tBranches (G : Digraph) : List (Finset ℕ) :=
  (choiceLists ((highV G).map (outIdx G))).map fun c =>
    ((range G.arcs.length).filter fun i => (arcAt G i).1 ∉ highV G) ∪ c.toFinset

/-! ## Triples, reachability, groups, domains -/

/-- The triples of positions at level `ℓ`. -/
def tri (δ : ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(0, 2 ^ (δ - 1), 2 ^ δ)]
  | ℓ + 1 => (tri δ ℓ).flatMap fun t =>
      [(t.1, (t.1 + t.2.1) / 2, t.2.1), (t.2.1, (t.2.1 + t.2.2) / 2, t.2.2)]

/-- The out-neighbours of a vertex set. -/
def outNbrs (G : Digraph) (S : Finset ℕ) : Finset ℕ :=
  ((G.arcs.filter fun a => decide (a.1 ∈ S)).map fun a => a.2.1).toFinset

/-- The vertices reachable from `u` within `k` arcs. -/
def reachLe (G : Digraph) (k u : ℕ) : Finset ℕ := (fun S => S ∪ outNbrs G S)^[k] {u}

/-- The number of groups `z` (least `z` with `n ≤ z³`). -/
def tZ (n : ℕ) : ℕ := ((List.range (n + 1)).find? fun z => decide (n ≤ z ^ 3)).getD n

/-- The size of the group `Q_h = {v < n : v % z = h}`. -/
def grpCard (n z h : ℕ) : ℕ := ((range n).filter fun v => v % z = h).card

/-- The domain `D_{ℓ,p,q}` (lexicographic order). -/
def tDom (G : Digraph) (ℓ p q : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range G.n).flatMap fun u => (List.range G.n).flatMap fun v =>
    ((List.range G.n).filter fun w => decide (v % tZ G.n = p ∧ w % tZ G.n = q ∧ u ≠ v ∧ v ≠ w ∧
        v ∈ reachLe G (2 ^ (tDelta G.n - ℓ - 1)) u ∧ w ∈ reachLe G (2 ^ (tDelta G.n - ℓ - 1)) v ∧
        (ℓ = 0 → u = 0 ∧ (w, 0) ∈ G.arcs.map fun a => (a.1, a.2.1)))).map fun w => (u, v, w)

/-! ## Guesses and blocks -/

/-- The index of block `(ℓ, p, q)`. -/
def bIdx (z ℓ p q : ℕ) : ℕ := (ℓ * z + p) * z + q

/-- The guess `r_{ℓ,p,q}`. -/
def rAt (z : ℕ) (r : List ℕ) (ℓ p q : ℕ) : ℕ := r.getD (bIdx z ℓ p q) 0

/-- All lists of length `k` with entries `≤ B`. -/
def allLists : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, B => (List.range (B + 1)).flatMap fun a => (allLists k B).map (a :: ·)

/-- The size conditions `eq:sizcons` on a guess. -/
def GuessOK (n δ z : ℕ) (r : List ℕ) : Prop :=
  ∀ ℓ < δ, (∑ p ∈ range z, ∑ q ∈ range z, rAt z r ℓ p q) = 2 ^ ℓ ∧
    ∀ h < z, (∑ p ∈ range z, ∑ q ∈ range z, if p = h ∨ q = h then rAt z r ℓ p q else 0) ≤
      grpCard n z h

instance (n δ z : ℕ) (r : List ℕ) : Decidable (GuessOK n δ z r) := by
  unfold GuessOK; infer_instance

/-- The guesses. -/
def tGuesses (G : Digraph) : List (List ℕ) :=
  (allLists (tDelta G.n * tZ G.n * tZ G.n) G.n).filter fun r =>
    decide (GuessOK G.n (tDelta G.n) (tZ G.n) r)

/-- The blocks `(ℓ, p, q)` in the order of `bIdx`. -/
def bList (δ z : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range δ).flatMap fun ℓ => (List.range z).flatMap fun p => (List.range z).map fun q =>
    (ℓ, p, q)

/-- The number of codes `C(|D_{ℓ,p,q}|, r_{ℓ,p,q})` of block `b`. -/
def bCodes (G : Digraph) (r : List ℕ) (b : ℕ × ℕ × ℕ) : ℕ :=
  (tDom G b.1 b.2.1 b.2.2).length.choose (rAt (tZ G.n) r b.1 b.2.1 b.2.2)

/-- The number of bits of block `b` (`blkBits`, SC00). -/
def bBits (G : Digraph) (r : List ℕ) (b : ℕ × ℕ × ℕ) : ℕ :=
  blkBits (tDom G b.1 b.2.1 b.2.2).length (rAt (tZ G.n) r b.1 b.2.1 b.2.2)

/-- The offset of block `b` (the bits of the blocks before it). -/
def bOff (G : Digraph) (r : List ℕ) (b : ℕ × ℕ × ℕ) : ℕ :=
  (((bList (tDelta G.n) (tZ G.n)).take (bIdx (tZ G.n) b.1 b.2.1 b.2.2)).map (bBits G r)).sum

/-- The number of Boolean variables `N`. -/
def tNv (G : Digraph) (r : List ℕ) : ℕ := ((bList (tDelta G.n) (tZ G.n)).map (bBits G r)).sum

/-- The value of block `b` under the bit assignment `φ`. -/
def bVal (G : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (b : ℕ × ℕ × ℕ) : ℕ :=
  ofBitsL ((List.range (bBits G r b)).map fun i => φ (bOff G r b + i))

/-- The set of triples encoded by block `b` (`none` if the code is invalid). -/
def bSet (G : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (b : ℕ × ℕ × ℕ) : Option (List (ℕ × ℕ × ℕ)) :=
  if bVal G r φ b < bCodes G r b then
    some ((unrankSub (tDom G b.1 b.2.1 b.2.2).length (rAt (tZ G.n) r b.1 b.2.1 b.2.2)
      (bVal G r φ b)).map fun i => (tDom G b.1 b.2.1 b.2.2).getD i (0, 0, 0))
  else none

/-! ## Constraints -/

/-- The blocks read by the constraint of group `h`. -/
def scBlocks (G : Digraph) (h : ℕ) : List (ℕ × ℕ × ℕ) :=
  (bList (tDelta G.n) (tZ G.n)).filter fun b => decide (b.2.1 = h ∨ b.2.2 = h)

/-- The scope of the constraint of group `h`: the bits of its blocks. -/
def tScope (G : Digraph) (r : List ℕ) (h : ℕ) : List ℕ :=
  (scBlocks G h).flatMap fun b => (List.range (bBits G r b)).map (bOff G r b + ·)

/-- The value of the constraint of group `h` under `φ`: `some a_h` (`t^{a_h}`) or `none` (0). -/
def cval (G : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (h : ℕ) : Option ℕ :=
  let δ := tDelta G.n
  let z := tZ G.n
  let sel : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) := fun ℓ p q => (bSet G r φ (ℓ, p, q)).getD []
  let ylast : ℕ → List (ℕ × ℕ × ℕ) := fun ℓ => (List.range z).flatMap fun p => sel ℓ p h
  let ymid : ℕ → List (ℕ × ℕ × ℕ) := fun ℓ => (List.range z).flatMap fun q => sel ℓ h q
  if (scBlocks G h).all (fun b => (bSet G r φ b).isSome) ∧
      (∀ ℓ ∈ List.range δ, 1 ≤ ℓ → ∀ t ∈ ylast ℓ,
        (∃ s ∈ ymid (ℓ - 1), s.1 = t.1 ∧ s.2.1 = t.2.2) ∨
          ∃ s ∈ ylast (ℓ - 1), s.2.1 = t.1 ∧ s.2.2 = t.2.2) ∧
      (∀ a ∈ List.range G.n, a % z = h →
        (ymid (δ - 1)).countP (fun t => t.2.1 = a) + (ylast (δ - 1)).countP (fun t => t.2.2 = a) =
          if a = 0 then 0 else 1) then
    some (((ylast (δ - 1)).map fun t => G.arcWt t.1 t.2.1 + G.arcWt t.2.1 t.2.2).sum +
      ((ylast 0).map fun t => G.arcWt t.2.2 0).sum)
  else none

/-- The constraint function of group `h` in the engine's format: the values of the scope
variables, in scope order. -/
def tEv (G : Digraph) (r : List ℕ) (h : ℕ) (vals : List ℕ) : Option ℕ :=
  cval G r (fun x => vals.getD ((tScope G r h).idxOf x) 0) h

/-- `φ` satisfies all constraints and has weight `a`. -/
def tSat (G : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (a : ℕ) : Prop :=
  (∀ h < tZ G.n, (cval G r φ h).isSome) ∧
    ∑ h ∈ range (tZ G.n), (cval G r φ h).getD 0 = a

/-- An assignment of the `N` Boolean variables as a function on `ℕ` (0 outside). -/
def bitsFn (N : ℕ) (φ : Fin N → Bool) (x : ℕ) : ℕ := if h : x < N then (φ ⟨x, h⟩).toNat else 0

/-- The number of satisfying assignments of weight `a` (coefficient of `t^a`). -/
noncomputable def tCount (G : Digraph) (r : List ℕ) (a : ℕ) : ℕ := by
  classical
  exact (univ.filter fun φ : Fin (tNv G r) → Bool => tSat G r (bitsFn (tNv G r) φ) a).card

/-! ## Tours -/

/-- The successor function on `ℕ` (0 outside `range n`). -/
def succN (G : Digraph) (s : Fin G.n → Fin G.n) (v : ℕ) : ℕ :=
  if h : v < G.n then (s ⟨v, h⟩ : ℕ) else 0

/-- The `i`-th vertex of the tour from `v₀ = 0`. -/
def tourV (G : Digraph) (s : Fin G.n → Fin G.n) (i : ℕ) : ℕ := (succN G s)^[i] 0

/-- The tour triples of level `ℓ` (`Z_ℓ`). -/
def tourTri (G : Digraph) (s : Fin G.n → Fin G.n) (ℓ : ℕ) : List (ℕ × ℕ × ℕ) :=
  (tri (tDelta G.n) ℓ).map fun t => (tourV G s t.1, tourV G s t.2.1, tourV G s t.2.2)

/-- `Z_{ℓ,p,q}`: the triples of `D_{ℓ,p,q}` that are tour triples, by decreasing index in `D`
(the order of `unrankSub`). -/
def tourZ (G : Digraph) (s : Fin G.n → Fin G.n) (ℓ p q : ℕ) : List (ℕ × ℕ × ℕ) :=
  (((List.range (tDom G ℓ p q).length).reverse.filter fun i =>
      decide ((tDom G ℓ p q).getD i (0, 0, 0) ∈ tourTri G s ℓ)).map
    fun i => (tDom G ℓ p q).getD i (0, 0, 0))

/-- The guess of a tour: the numbers `|Z_{ℓ,p,q}|`. -/
def tourGuess (G : Digraph) (s : Fin G.n → Fin G.n) : List ℕ :=
  (bList (tDelta G.n) (tZ G.n)).map fun b => (tourZ G s b.1 b.2.1 b.2.2).length

/-! ## The instances for the engine (E00) and the pure algorithms -/

/-- The engine's evaluator: the data is `G.nats ++ r`. -/
def tEvE (dat : List ℕ) (k : ℕ) (vals : List ℕ) : Option ℕ :=
  tEv (toDig (parseDigRest dat).1) (parseDigRest dat).2 k vals

/-- The engine instance of `(G, r)`: `N` Boolean variables, one constraint per group, degree
bound `n W`. -/
def tBCsp (G : Digraph) (r : List ℕ) : BCsp :=
  (G.nats ++ r, List.replicate (tNv G r) 2, (List.range (tZ G.n)).map (tScope G r),
    List.replicate (G.n * G.W) ())

/-- The counts by weight of a prepared digraph: the sum over the branches and the guesses of the
generating polynomials. -/
def tspCountP (P : Digraph) : List ℕ :=
  ((tBranches P).flatMap fun A => (tGuesses (restrictG P A)).map fun r =>
      gf tEvE (tBCsp (restrictG P A) r)).foldl vecAdd (List.replicate (P.n * P.W + 1) 0)

/-- The counts of the Hamiltonian cycles of weight `0, …, n W` (pure algorithm of `thm:tsp`,
second statement): pad, then `tspCountP`, then the first `n W + 1` entries. -/
def tspCountL (G : Digraph) : List ℕ := (tspCountP (padG G)).take (G.n * G.W + 1)

/-- The least weight of a Hamiltonian cycle (pure algorithm of `thm:tsp`, first statement): for
every container `C` (listed with the oracle `memHOracle`, `contsSpec` of KM00) and every arc `i`,
the least weight with a nonzero count in `restrictG G (insert i C)`. -/
def tspMinL (G : Digraph) : Option ℕ :=
  ((contsSpec G.arcs.length (hEll G.n) (hD G.n) (memHOracle G)).flatMap fun C =>
      (List.range G.arcs.length).map fun i =>
        firstNZ (tspCountL (restrictG G (insert i C)))).foldl optMin none

end RingCSP.Cont
