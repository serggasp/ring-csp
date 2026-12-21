module

public import RingCSP.WFree.WAppDefs
public import RingCSP.Par.ParDefs
public import RingCSP.SpecTspRand

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

/-! ## Random weights -/

/-- The multiplier `B = 2 n M + 1`. -/
def bMul (n M : ℕ) : ℕ := 2 * n * M + 1

/-- The digraph with the arc weights `B · wt(e_i) + ρ_i` and the weight bound `B W + 2M`. -/
def gW (G : Digraph) (ρ : List ℕ) : Digraph :=
  ⟨G.n, bMul G.n G.arcs.length * G.W + 2 * G.arcs.length,
    (List.range G.arcs.length).map fun i =>
      ((G.arcs.getD i (0, 0, 0)).1, (G.arcs.getD i (0, 0, 0)).2.1,
        bMul G.n G.arcs.length * (G.arcs.getD i (0, 0, 0)).2.2 + ρ.getD i 0)⟩

/-- The random choices as a list. -/
def rhoList {M : ℕ} (ρ : Fin M → Fin (2 * M)) : List ℕ := List.ofFn fun i => (ρ i : ℕ)

/-! ## Coloured cycle covers -/

/-- A colouring of the arcs `(v, s v)` (`κ v`): constant along `s`, `false` at vertex `0`. -/
def ColOK {n : ℕ} (s : Fin n → Fin n) (κ : Fin n → Bool) : Prop :=
  (∀ v, κ (s v) = κ v) ∧ ∀ v : Fin n, (v : ℕ) = 0 → κ v = false

instance {n : ℕ} (s : Fin n → Fin n) (κ : Fin n → Bool) : Decidable (ColOK s κ) := by
  unfold ColOK; infer_instance

/-- A coloured cycle cover of `P`. -/
def ColCover (P : Digraph) (s : Fin P.n → Fin P.n) (κ : Fin P.n → Bool) : Prop :=
  (∀ v : Fin P.n, P.IsArc (v : ℕ) (s v : ℕ)) ∧ Function.Bijective s ∧ ColOK s κ

/-- The number of coloured cycle covers of weight `j`. -/
noncomputable def colCount (P : Digraph) (j : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : (Fin P.n → Fin P.n) × (Fin P.n → Bool) =>
    ColCover P x.1 x.2 ∧ P.hamWt x.1 = j).card

/-! ## The CSP: groups, blocks, guesses -/

/-- The domain of block `(p, q)`: the pairs (arc index, colour) of the arcs from `Q_p` to `Q_q`. -/
def rDom (P : Digraph) (p q : ℕ) : List (ℕ × Bool) :=
  ((List.range P.arcs.length).filter fun i =>
      decide ((arcAt P i).1 % tZ P.n = p ∧ (arcAt P i).2 % tZ P.n = q)).flatMap
    fun i => [(i, false), (i, true)]

/-- The guess `g_{p,q}` (index `p z + q`). -/
def rgAt (z : ℕ) (r : List ℕ) (p q : ℕ) : ℕ := r.getD (p * z + q) 0

/-- The guess conditions: length `z²`, row and column sums `|Q_p|`. -/
def RGuessOK (n z : ℕ) (r : List ℕ) : Prop :=
  r.length = z * z ∧ ∀ p < z, (∑ q ∈ range z, rgAt z r p q) = grpCard n z p ∧
    (∑ q ∈ range z, rgAt z r q p) = grpCard n z p

instance (n z : ℕ) (r : List ℕ) : Decidable (RGuessOK n z r) := by
  unfold RGuessOK; infer_instance

/-- The guard of the engine runs: `n ≤ |arcs|` and an OK guess. -/
def rGood (P : Digraph) (r : List ℕ) : Prop := P.n ≤ P.arcs.length ∧ RGuessOK P.n (tZ P.n) r

instance (P : Digraph) (r : List ℕ) : Decidable (rGood P r) := by
  unfold rGood; infer_instance

/-- The blocks `(p, q)` in the order of their index `p z + q`. -/
def rBList (z : ℕ) : List (ℕ × ℕ) :=
  (List.range z).flatMap fun p => (List.range z).map fun q => (p, q)

/-- The number of bits of block `b`. -/
def rBits (P : Digraph) (r : List ℕ) (b : ℕ × ℕ) : ℕ :=
  blkBits (rDom P b.1 b.2).length (rgAt (tZ P.n) r b.1 b.2)

/-- The first bit of block `b` (the bits of the blocks before it). -/
def rOff (P : Digraph) (r : List ℕ) (b : ℕ × ℕ) : ℕ :=
  (((rBList (tZ P.n)).take (b.1 * tZ P.n + b.2)).map (rBits P r)).sum

/-- The number of Boolean variables. -/
def rNv (P : Digraph) (r : List ℕ) : ℕ := ((rBList (tZ P.n)).map (rBits P r)).sum

/-- The value of block `b` under the bit assignment `φ`. -/
def rBVal (P : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (b : ℕ × ℕ) : ℕ :=
  ofBitsL ((List.range (rBits P r b)).map fun i => φ (rOff P r b + i))

/-- The pairs encoded by block `b` (`none` if the code is invalid). -/
def rBSet (P : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (b : ℕ × ℕ) : Option (List (ℕ × Bool)) :=
  if rBVal P r φ b < Nat.choose (rDom P b.1 b.2).length (rgAt (tZ P.n) r b.1 b.2) then
    some ((unrankSub (rDom P b.1 b.2).length (rgAt (tZ P.n) r b.1 b.2) (rBVal P r φ b)).map
      fun i => (rDom P b.1 b.2).getD i (0, false))
  else none

/-! ## Constraints -/

/-- The blocks read by the constraint of group `h`. -/
def rScBlocks (P : Digraph) (h : ℕ) : List (ℕ × ℕ) :=
  (rBList (tZ P.n)).filter fun b => decide (b.1 = h ∨ b.2 = h)

/-- The scope of the constraint of group `h`: the bits of its blocks. -/
def rScope (P : Digraph) (r : List ℕ) (h : ℕ) : List ℕ :=
  (rScBlocks P h).flatMap fun b => (List.range (rBits P r b)).map (rOff P r b + ·)

/-- The value of the constraint of group `h`: `some` of the weight of the selected arcs with
tail in `Q_h`, or `none` (the value 0). -/
def rCval (P : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (h : ℕ) : Option ℕ :=
  let z := tZ P.n
  let outs := (List.range z).flatMap fun q => (rBSet P r φ (h, q)).getD []
  let ins := (List.range z).flatMap fun p => (rBSet P r φ (p, h)).getD []
  if (rScBlocks P h).all (fun b => (rBSet P r φ b).isSome) ∧
      ∀ a ∈ List.range P.n, a % z = h →
        outs.countP (fun x => (arcAt P x.1).1 = a) = 1 ∧
        ins.countP (fun x => (arcAt P x.1).2 = a) = 1 ∧
        (∀ x ∈ outs, ∀ y ∈ ins, (arcAt P x.1).1 = a → (arcAt P y.1).2 = a → x.2 = y.2) ∧
        (a = 0 → ∀ x ∈ outs, (arcAt P x.1).1 = a → x.2 = false) then
    some ((outs.map fun x => arcC P x.1).sum)
  else none

/-- `φ` satisfies all constraints and has weight `j`. -/
def rSat (P : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (j : ℕ) : Prop :=
  (∀ h < tZ P.n, (rCval P r φ h).isSome) ∧
    ∑ h ∈ range (tZ P.n), (rCval P r φ h).getD 0 = j

/-- The number of satisfying assignments of weight `j`. -/
noncomputable def rSatCount (P : Digraph) (r : List ℕ) (j : ℕ) : ℕ := by
  classical
  exact (univ.filter fun φ : Fin (rNv P r) → Bool => rSat P r (bitsFn (rNv P r) φ) j).card

/-! ## Covers as block selections -/

/-- The pairs of the coloured cover `(s, κ)` in block `b`: `(i, κ v)` for the arc `i = (v, s v)`
of the block. -/
def coverBlock (P : Digraph) (s : Fin P.n → Fin P.n) (κ : Fin P.n → Bool) (b : ℕ × ℕ) :
    Finset (ℕ × Bool) :=
  (rDom P b.1 b.2).toFinset.filter fun x =>
    ∃ v : Fin P.n, arcAt P x.1 = ((v : ℕ), (s v : ℕ)) ∧ x.2 = κ v

/-- `φ` encodes `(s, κ)`: every block is valid and encodes the pairs of `(s, κ)` in it. -/
def RMatch (P : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (s : Fin P.n → Fin P.n) (κ : Fin P.n → Bool) :
    Prop :=
  ∀ b ∈ rBList (tZ P.n), ∃ L, rBSet P r φ b = some L ∧ L.toFinset = coverBlock P s κ b

/-- The guess of a successor function: `g_{p,q}` = the number of `v ∈ Q_p` with `s v ∈ Q_q`. -/
def rOf (P : Digraph) (s : Fin P.n → Fin P.n) : List ℕ :=
  (rBList (tZ P.n)).map fun b =>
    (univ.filter fun v : Fin P.n => (v : ℕ) % tZ P.n = b.1 ∧ (s v : ℕ) % tZ P.n = b.2).card

/-! ## The instance in the engine's format -/

/-- The constraint function of group `h` in the engine's format (scope values in scope order). -/
def rEv (P : Digraph) (r : List ℕ) (h : ℕ) (vals : List ℕ) : Option ℕ :=
  rCval P r (fun x => vals.getD ((rScope P r h).idxOf x) 0) h

/-- The evaluator on the data `P.nats ++ r`. -/
def rEvE (dat : List ℕ) (k : ℕ) (vals : List ℕ) : Option ℕ :=
  rEv (toDig (parseDigRest dat).1) (parseDigRest dat).2 k vals

/-- The guarded evaluator (`none` unless `n ≤ |arcs|`; `n` is binary, so the guard makes it
polynomial in the data). -/
def rEvG (dat : List ℕ) (k : ℕ) (vals : List ℕ) : Option ℕ :=
  if (toDig (parseDigRest dat).1).n ≤ (toDig (parseDigRest dat).1).arcs.length then
    rEvE dat k vals
  else none

/-- The engine instance (no degree bound, as `RingCSP.WFree.tBCspW`). -/
def rBCsp (P : Digraph) (r : List ℕ) : BCsp :=
  (P.nats ++ r, List.replicate (rNv P r) 2, (List.range (tZ P.n)).map (rScope P r), [])

/-- The same instance with the degree bound `n W` (only for the measure: `ptLam_le`). -/
def rBCspD (P : Digraph) (r : List ℕ) : BCsp :=
  (P.nats ++ r, List.replicate (rNv P r) 2, (List.range (tZ P.n)).map (rScope P r),
    List.replicate (P.n * P.W) ())

/-! ## The pure answer -/

/-- The coefficient of `t^j`: the sum over the good guesses of the engine's coefficient. -/
noncomputable def rCoef (P : Digraph) (j : ℕ) : ℕ :=
  (((allLists (tZ P.n * tZ P.n) P.n).filter fun r => decide (rGood P r)).map
    fun r => gfCoef rEvG (rBCsp P r) j).sum

/-- The least `j ≤ n W` with an odd coefficient. -/
noncomputable def firstOddSpec (P : Digraph) : Option ℕ :=
  (List.range (P.n * P.W + 1)).find? fun j => rCoef P j % 2 = 1

/-- The body on a container `K`: the `optMin` fold over the arcs `i`. -/
noncomputable def rBodySpec (G' : Digraph) (K : Finset ℕ) : Option ℕ :=
  (List.range G'.arcs.length).foldl
    (fun acc i => optMin acc (firstOddSpec (restrictG G' (insert i K)))) none

/-- The minimisation over the containers of `G'` (the fold of the machine). -/
noncomputable def rMinSpec (G' : Digraph) : Option ℕ :=
  contFoldSpec G'.arcs.length (hEll G'.n) (hD G'.n) (memH G') (rBodySpec G') optMin none

/-- The answer on `(G, ρ)`: the least degree found, divided by `B`. -/
noncomputable def rAns (G : Digraph) (ρ : List ℕ) : Option ℕ :=
  (rMinSpec (gW G ρ)).map fun j => j / bMul G.n G.arcs.length

/-! ## Isolation -/

/-- The arc indices of the arcs `(v, s v)`. -/
def arcIdxSet (G : Digraph) (s : Fin G.n → Fin G.n) : Finset (Fin G.arcs.length) :=
  univ.filter fun i => ∃ v : Fin G.n, arcAt G i = ((v : ℕ), (s v : ℕ))

/-- The family of the isolation lemma: the arc sets of the Hamiltonian cycles of least weight. -/
noncomputable def hamFamMin (G : Digraph) : Finset (Finset (Fin G.arcs.length)) := by
  classical
  exact (univ.filter fun s : Fin G.n → Fin G.n =>
    G.IsHam s ∧ ∀ s', G.IsHam s' → G.hamWt s ≤ G.hamWt s').image (arcIdxSet G)

/-! ## Measures -/

/-- The measure of the coefficient loop on `P`: the sum over `allLists` of the engine measure
(`max 1`; 1 when the engine does not run). -/
noncomputable def rCountLam (c : ℝ) (P : Digraph) : ℕ :=
  ((allLists (tZ P.n * tZ P.n) P.n).map fun r =>
    if rGood P r then max 1 (engLam c rEvG (rBCspD P r)) else 1).sum

/-- The measure of the minimisation (as `RingCSP.Cont.TM.tMinLam`, no padding). -/
noncomputable def rMinLam (c : ℝ) (G : Digraph) : ℕ :=
  ((dfsList G.arcs.length (hEll G.n) (memH G)).length + 1) *
      (G.arcs.length + hEll G.n + hD G.n + 2) * (G.arcs.length + 2) ^ (2 * hEll G.n + 2) +
    ((contsSpec G.arcs.length (hEll G.n) (hD G.n) (memH G)).map fun K =>
      ((List.range G.arcs.length).map fun i =>
        rCountLam c (restrictG G (insert i K))).sum).sum

end RingCSP.TspRand
