module

public import RingCSP.SpecZamir
public import RingCSP.SpaceLogW.SCWDefs
public import RingCSP.Cont.IODefs
public import RingCSP.Cont.SCMDefs

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-! ### Instances as tuples, and the parser -/

/-- `(n, W, edges)`: the tuple form of `LECInst`. -/
abbrev LECT : Type := ℕ × ℕ × List (ℕ × ℕ × List (ℕ × ℕ))

/-- The instance of a tuple. -/
def toLEC (t : LECT) : LECInst := ⟨t.1, t.2.1, t.2.2⟩

/-- The tuple of an instance. -/
def ofLEC (I : LECInst) : LECT := (I.n, I.W, I.edges)

/-- One pair `(colour, cost)` from the front. -/
def parsePair (r : List ℕ) : (ℕ × ℕ) × List ℕ := ((r.headD 0, (r.drop 1).headD 0), r.drop 2)

/-- One edge `u, v, |L|, L…` from the front. -/
def parseEdge (r : List ℕ) : (ℕ × ℕ × List (ℕ × ℕ)) × List ℕ :=
  let p := loopIO parsePair ((r.drop 2).headD 0) (r.drop 3)
  ((r.headD 0, (r.drop 1).headD 0, p.1), p.2)

/-- The parser of `LECInst.nats = [n, W, m] ++ edges`. -/
def parseLEC (l : List ℕ) : LECT :=
  (l.headD 0, (l.drop 1).headD 0, (loopIO parseEdge ((l.drop 2).headD 0) (l.drop 3)).1)

/-- The decoder of the input word. -/
def decLEC (w : List Bool) : LECT := parseLEC (RingCSP.Group3.decNats w)

/-! ### Primes and hash functions -/

/-- Trial division by the `d < min q bnd` (`bnd` keeps the loop unary-bounded). -/
def isPrimeT (bnd q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range (min q bnd)).all fun d => decide (d < 2) || decide (q % d ≠ 0)

/-- The least prime in `[x, 2x]` (Bertrand; `0` if there is none, i.e. `x = 0`). -/
def primeIn (x : ℕ) : ℕ :=
  ((List.range (2 * x + 1)).filter fun q => decide (x ≤ q) && isPrimeT (2 * x + 1) q).headD 0

/-- The polynomial hash `Σ_{i<L} bit_i(z) a^i mod p` (Horner, reduced at every step). -/
def polyHash (p a z L : ℕ) : ℕ :=
  (List.range L).foldr (fun i acc => (acc * a + (z.testBit i).toNat) % max p 1) 0

/-- The multiplicative hash `((b y) mod p) mod R`. -/
def mulHash (p R b y : ℕ) : ℕ := b * y % max p 1 % max R 1

/-! ### Parameters depending on `m` only -/

/-- `⌊log₂(m+4)⌋`, as a bit length. -/
def zLg (m : ℕ) : ℕ := Nat.size (m + 4) - 1

/-- `s = ⌊⌊log₂(m+4)⌋^{1/4}⌋ + 1` (the number of `k` with `k⁴ ≤ ⌊log₂(m+4)⌋`); `s ≥ 2`. -/
def zSm (m : ℕ) : ℕ := ((List.range (zLg m + 1)).filter fun k => decide (k ^ 4 ≤ zLg m)).length

/-- The number of buckets `B = ⌊2m/s⌋ + 1`. -/
def zBm (m : ℕ) : ℕ := 2 * m / zSm m + 1

/-- The largest exponent `E = size(2m)` (every load `t ≤ 2m` has `size t ≤ E`). -/
def zEm (m : ℕ) : ℕ := Nat.size (2 * m)

/-- The budget `Λ = B + 8m + 16 s m` for `Σ_i 4^{e_i}`. -/
def zLamm (m : ℕ) : ℕ := zBm m + 8 * m + 16 * zSm m * m

/-- The range `max 1 K²` of level 1 (`K = 2m`). -/
def zK2m (m : ℕ) : ℕ := max 1 (4 * m * m)

/-- The bit length of the level-1 values. -/
def zL2m (m : ℕ) : ℕ := Nat.size (zK2m m)

/-- The number of padding elements. -/
def zPad : ℕ := 2 ^ 81

/-- `Π_i q_i²` is at most this for a kept profile (`ZFamSize`). -/
def zFi (m : ℕ) : ℕ := ((zLamm m / zBm m + 1) * (2 * zL2m m + 4)) ^ (2 * zBm m)

/-- The base of the family-size bound: `zFamBase m ^ zBm m = (zEm m + 1)^{zBm m} · zFi m`. -/
def zFamBase (m : ℕ) : ℕ := (zEm m + 1) * ((zLamm m / zBm m + 1) * (2 * zL2m m + 4)) ^ 2

/-! ### Parameters of an instance -/

/-- The number of edges. -/
def zm (t : LECT) : ℕ := t.2.2.length

/-- The cost bound. -/
def zW (t : LECT) : ℕ := t.2.1

/-- Edge `i` (as `LECInst.edge`). -/
def zEdge (t : LECT) (i : ℕ) : ℕ × ℕ × List (ℕ × ℕ) := t.2.2.getD i (0, 0, [])

/-- All vertex–colour codes that occur. -/
def zCodes (t : LECT) : List ℕ :=
  t.2.2.flatMap fun e => e.2.2.flatMap fun p => [Nat.pair e.1 p.1, Nat.pair e.2.1 p.1]

/-- The bit length `L` of the codes. -/
def zL (t : LECT) : ℕ := Nat.size ((zCodes t).foldr max 0)

/-- The level-1 prime `p₁ ∈ [K²(L+1) + 2, 2(K²(L+1) + 2)]`. -/
def zP1 (t : LECT) : ℕ := primeIn (4 * zm t * zm t * (zL t + 1) + 2)

/-- The elements of a colouring: the codes of `(u_i, c_i)`, `(v_i, c_i)`. -/
def zX (t : LECT) (χ : ℕ → ℕ) : Finset ℕ :=
  (Finset.range (zm t)).biUnion fun i =>
    {Nat.pair (zEdge t i).1 ((toLEC t).pick χ i).1, Nat.pair (zEdge t i).2.1 ((toLEC t).pick χ i).1}

/-! ### The hash function of a parameter pair -/

/-- The profile part `es` of an outer list. -/
def zEs (r : List ℕ) : List ℕ := r.drop 3

/-- The block size `4^{min e E}` of a bucket with exponent `e`. -/
def zCell (t : LECT) (e : ℕ) : ℕ := 4 ^ min e (zEm (zm t))

/-- `Σ_i 4^{e_i}` (`= R − K`). -/
def zS4 (t : LECT) (es : List ℕ) : ℕ := (es.map (zCell t)).sum

/-- The range `R = K + Σ_i 4^{e_i}`. -/
def zR (t : LECT) (es : List ℕ) : ℕ := 2 * zm t + zS4 t es

/-- The offset `Σ_{j<i} 4^{e_j}` of bucket `i`. -/
def zOff (t : LECT) (es : List ℕ) (i : ℕ) : ℕ := ((es.take i).map (zCell t)).sum

/-- The prime of a bucket with exponent `e`: `primeIn (4^e L₂ + 2)`. -/
def zQ (t : LECT) (e : ℕ) : ℕ := primeIn (zCell t e * zL2m (zm t) + 2)

/-- Level 1: polynomial hash mod `p₁`, then into `[max 1 K²]`. -/
def zLev1 (t : LECT) (r : List ℕ) (z : ℕ) : ℕ :=
  mulHash (zP1 t) (zK2m (zm t)) (r.getD 1 0) (polyHash (zP1 t) (r.getD 0 0) z (zL t))

/-- The bucket of a level-1 value. -/
def zBucket (t : LECT) (r : List ℕ) (y : ℕ) : ℕ := mulHash (zP1 t) (zBm (zm t)) (r.getD 2 0) y

/-- **The hash** `h_{r,r'}`: the position `K + off_i + w` in bucket `i`'s block. -/
def zHash (t : LECT) (r r' : List ℕ) (z : ℕ) : ℕ :=
  let y := zLev1 t r z
  let i := zBucket t r y
  let e := (zEs r).getD i 0
  let q := zQ t e
  2 * zm t + zOff t (zEs r) i +
    mulHash q (zCell t e) (r'.getD (2 * i + 1) 0) (polyHash q (r'.getD (2 * i) 0) y (zL2m (zm t)))

/-- A profile is kept if `Σ_i 4^{e_i} ≤ Λ`. -/
def zGood (t : LECT) (r : List ℕ) : Bool := decide (zS4 t (zEs r) ≤ zLamm (zm t))

/-- The bounds of the outer lists: `a₁, b₁, b₂ ≤ p₁ − 1`, `B` exponents `≤ E`. -/
def outB (t : LECT) : List ℕ :=
  [zP1 t - 1, zP1 t - 1, zP1 t - 1] ++ List.replicate (zBm (zm t)) (zEm (zm t))

/-- The bounds of the inner lists: `a_i, c_i ≤ q_i − 1`. -/
def inB (t : LECT) (r : List ℕ) : List ℕ := (zEs r).flatMap fun e => [zQ t e - 1, zQ t e - 1]

/-! ### The set cover instance -/

/-- The big weight `Mw = mW + 1`. -/
def zMw (t : LECT) : ℕ := zm t * zW t + 1

/-- The sets `{x_i, h(u,c), h(v,c)}` (weight `Mw + cost`) of the entries with `h(u,c) ≠ h(v,c)`. -/
def zEntrySets (t : LECT) (r r' : List ℕ) : List (List ℕ × ℕ) :=
  (List.range (zm t)).flatMap fun i =>
    (zEdge t i).2.2.filterMap fun p =>
      if zHash t r r' (Nat.pair (zEdge t i).1 p.1) = zHash t r r' (Nat.pair (zEdge t i).2.1 p.1)
      then none
      else some ([zR t (zEs r) + i, zHash t r r' (Nat.pair (zEdge t i).1 p.1),
        zHash t r r' (Nat.pair (zEdge t i).2.1 p.1)], zMw t + p.2)

/-- The sets `{j, y_ℓ}` (weight `Mw`), `j < R`, `ℓ < R − K`. -/
def zPairSets (t : LECT) (r : List ℕ) : List (List ℕ × ℕ) :=
  (List.range (zR t (zEs r))).flatMap fun j =>
    (List.range (zS4 t (zEs r))).map fun l => ([j, zR t (zEs r) + zm t + l], zMw t)

/-- The padding singletons (weight `0`). -/
def zPadSets (t : LECT) (r : List ℕ) : List (List ℕ × ℕ) :=
  (List.range zPad).map fun k => ([zR t (zEs r) + zm t + zS4 t (zEs r) + k], 0)

/-- All sets with their weights. -/
def zAll (t : LECT) (r r' : List ℕ) : List (List ℕ × ℕ) :=
  zEntrySets t r r' ++ zPairSets t r ++ zPadSets t r

/-- The universe size `R + m + (R − K) + 2^81`. -/
def zN (t : LECT) (r : List ℕ) : ℕ := zR t (zEs r) + zm t + zS4 t (zEs r) + zPad

/-- **The instance** of a parameter pair, as a tuple. -/
def zInstT (t : LECT) (r r' : List ℕ) : SCT :=
  (zN t r, zMw t + zW t, (zAll t r r').map Prod.fst, (zAll t r r').map Prod.snd)

/-- The instance of a parameter pair. -/
def zInst (t : LECT) (r r' : List ℕ) : SCInst := toSC (zInstT t r r')

/-! ### Decoding and the answer -/

/-- `base = Mw (m + R − K)`: the weight of the non-cost part of a cover of least size. -/
def zBase (t : LECT) (r : List ℕ) : ℕ := zMw t * (zm t + zS4 t (zEs r))

/-- The candidate of an optimum: `v − base` if `base ≤ v < base + Mw`. -/
def zCand (t : LECT) (r : List ℕ) (o : Option ℕ) : Option ℕ :=
  o.elim none fun v => if zBase t r ≤ v ∧ v < zBase t r + zMw t then some (v - zBase t r) else none

/-- The candidate of a parameter pair (the optimum of `thm:setcover`'s algorithm). -/
def zCandV (t : LECT) (r r' : List ℕ) (n0 : ℕ) : Option ℕ := zCand t r (scAnswer (zInst t r r') n0)

/-- The least candidate over the inner lists. -/
def zInner (t : LECT) (r : List ℕ) (n0 : ℕ) : Option ℕ :=
  (boundedLists (inB t r)).foldl (fun acc r' => optMin acc (zCandV t r r' n0)) none

/-- The least candidate of an outer list (`none` for a profile that is not kept). -/
def zOuter (t : LECT) (r : List ℕ) (n0 : ℕ) : Option ℕ := if zGood t r then zInner t r n0 else none

/-- **The answer**: the least candidate over the family. -/
def zAns (t : LECT) (n0 : ℕ) : Option ℕ :=
  (boundedLists (outB t)).foldl (fun acc r => optMin acc (zOuter t r n0)) none

end RingCSP.Zamir
