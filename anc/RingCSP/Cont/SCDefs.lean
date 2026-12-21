module

public import RingCSP.SpecCont
public import RingCSP.Cont.KDefs
public import RingCSP.Cont.WDefs
public import RingCSP.Cont.KMDefs

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

/-! ## Options -/

/-- The least of two optional numbers (`none` = no value). -/
def optMin : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

/-! ## η: unranking `r`-subsets (combinatorial number system), shared with phase T -/

/-- The `r`-subset of `{0, …, E−1}` with code `c` (for `c < C(E, r)`), as a strictly decreasing
list: its largest element is the largest `a < E` with `C(a, r) ≤ c`, then recursively on
`c − C(a, r)` with `r − 1` elements below `a`. -/
def unrankSub : ℕ → ℕ → ℕ → List ℕ
  | _, 0, _ => []
  | E, r + 1, c =>
    let a := (List.range E).foldl (fun acc a => if Nat.choose a (r + 1) ≤ c then a else acc) 0
    a :: unrankSub a r (c - Nat.choose a (r + 1))

/-- The number of bits of a block encoding an `r`-subset of an `E`-set: `⌈log₂ C(E, r)⌉`. -/
def blkBits (E r : ℕ) : ℕ := Nat.clog 2 (Nat.choose E r)

/-- The number with little-endian binary digits `vs` (entries `≠ 0` count as 1). -/
def ofBitsL : List ℕ → ℕ
  | [] => 0
  | v :: vs => (if v = 0 then 0 else 1) + 2 * ofBitsL vs

/-! ## Boolean CSPs with values `t^a` -/

/-- A Boolean CSP whose constraints take values `none` (0) or `some a` (`t^a`): `nv` variables
of domain `{0, 1}`, scopes as lists of variables, evaluator `ev j vals` (values in scope order). -/
structure SCCsp where
  nv : ℕ
  scopes : List (List ℕ)
  ev : ℕ → List ℕ → Option ℕ

/-- The value `Σ_j a_j` of an assignment (`none` if some constraint is 0). -/
def SCCsp.valueOf (P : SCCsp) (φ : Fin P.nv → Bool) : Option ℕ :=
  (List.range P.scopes.length).foldl (fun acc j =>
    match acc, P.ev j ((P.scopes.getD j []).map fun x =>
        if h : x < P.nv then (φ ⟨x, h⟩).toNat else 0) with
    | some a, some b => some (a + b)
    | _, _ => none) (some 0)

/-- The coefficient of `t^e` of the partition function: the number of assignments of value `e`. -/
def SCCsp.coeff (P : SCCsp) (e : ℕ) : ℕ :=
  (univ.filter fun φ : Fin P.nv → Bool => P.valueOf φ = some e).card

/-! ## Weights and the family of canonical covers -/

namespace SC

variable (I : SCInst)

/-- The tie-breaking weights `wt'_i = m 2^m wt_i + 2^m − 2^{m−1−i}`. -/
def scW : ℕ → ℕ := lexWt (I.m * 2 ^ I.m) I.m I.wtOf

/-- The union of the sets with indices in `S`. -/
def unionOf (S : Finset ℕ) : Finset ℕ := S.biUnion I.setOf

/-- `S ∈ 𝒮`: `S ⊆ {0, …, m−1}` has the least `wt'` among the index sets with its union. -/
def memSC (S : Finset ℕ) : Bool :=
  decide (S ⊆ range I.m ∧ ∀ S' ∈ (range I.m).powerset,
    unionOf I S' = unionOf I S → setWt (scW I) S ≤ setWt (scW I) S')

/-! ## The inclusion–exclusion oracle -/

/-- The coefficient of `y^r t^a` in `∏_{j ∈ js} (1 + y t^{w j})`. -/
def pyCoeff (w : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], r, a => if r = 0 ∧ a = 0 then 1 else 0
  | j :: js, r, a =>
    pyCoeff w js r a + (if 1 ≤ r ∧ w j ≤ a then pyCoeff w js (r - 1) (a - w j) else 0)

/-- Inclusion–exclusion: `Σ_{Z ⊆ Y} (−1)^{|Z|} [y^r t^a] ∏_{j ∈ J, F_j ∩ Z = ∅} (1 + y t^{wt_j})`,
the number of `J' ⊆ J` with `|J'| = r`, `wt(J') = a`, `Y ⊆ ⋃_{j∈J'} F_j` (SC03). -/
def ieCountZ (J Y : Finset ℕ) (r a : ℕ) : ℤ :=
  ∑ Z ∈ Y.powerset, (-1) ^ Z.card *
    (pyCoeff I.wtOf ((J.filter fun j => Disjoint (I.setOf j) Z).sort (· ≤ ·)) r a : ℤ)

/-- The membership oracle (the paper, proof of `thm:setcover`, adapted Claim 4.4). With
`X = ⋃_{i∈S} F_i` and `J = {j < m : F_j ⊆ X}`, `S` is a member iff `S ⊆ range m` and there is
no `S' ⊆ J` with union `X` and (a) `wt(S') < wt(S)`, or (b) `wt(S') = wt(S)`, `|S'| < |S|`, or
(c) `wt(S') = wt(S)`, `|S'| = |S|` and `S' ∩ [0, i] = (S ∩ [0, i)) ∪ {i}` for some `i ∉ S`
(the remaining sets are chosen among `j > i`, cover `X` minus the union of the prescribed ones,
and have the remaining size and weight). -/
def memOracle (S : Finset ℕ) : Bool :=
  let X := unionOf I S
  let J := (range I.m).filter fun j => I.setOf j ⊆ X
  let w := setWt I.wtOf S
  let caseA := ∃ a < w, ∃ r ≤ I.m, 0 < ieCountZ I J X r a
  let caseB := ∃ r < S.card, 0 < ieCountZ I J X r w
  let caseC := ∃ i ∈ J, i ∉ S ∧
    let P := (S.filter (· < i))
    P.card + 1 ≤ S.card ∧ setWt I.wtOf P + I.wtOf i ≤ w ∧
      0 < ieCountZ I (J.filter (i < ·)) (X \ unionOf I (insert i P))
        (S.card - P.card - 1) (w - setWt I.wtOf P - I.wtOf i)
  decide (S ⊆ range I.m ∧ ¬ caseA ∧ ¬ caseB ∧ ¬ caseC)

/-! ## Parameters -/

/-- `ℓ = ⌊n / (⌊√⌊log₂ n⌋⌋ + 1)⌋` (`≤ n/√log₂ n`, KKN's `ℓ` up to a constant). -/
def scL (n : ℕ) : ℕ := n / (Nat.sqrt (Nat.log 2 n) + 1)

/-- `d = (⌊6n/(kℓ)⌋ + 1)^k` (`≥ (6n/(kℓ))^k`, KKN's `d` rounded up). -/
def scD (n k : ℕ) : ℕ := (6 * n / (k * scL n) + 1) ^ k

/-- The largest set size (at least 1): the `k` used by the algorithm. -/
def scK : ℕ := max 1 ((List.range I.m).foldl (fun acc i => max acc (I.setOf i).card) 0)

/-- The containers, in the order of the machine (`contsSpec` of `KMDefs`: DFS over `𝒮_{≤ℓ}`,
`lem:enum`, the members of size `≤ ℓ − 1`). -/
def scConts : List (Finset ℕ) :=
  contsSpec I.m (scL I.n) (scD I.n (scK I)) (memSC I)

/-- The sub-instance of the sets with indices in `C` (in increasing order of index). -/
def subInst (C : Finset ℕ) : SCInst where
  n := I.n
  W := I.W
  sets := (C.sort (· ≤ ·)).map fun i => I.sets.getD i []
  wt := (C.sort (· ≤ ·)).map I.wtOf

/-! ## Semi-matchings -/

/-- A semi-matching: every element `u < n` is matched to a set containing it. -/
def IsSemi (σ : Fin I.n → Fin I.m) : Prop := ∀ u, (u : ℕ) ∈ I.setOf (σ u)

/-- The weight of the sets that occur in a semi-matching. -/
def semiWt (σ : Fin I.n → Fin I.m) : ℕ := I.weight (univ.image fun u => (σ u : ℕ))

/-- The number of parts `z = ⌊√⌊√n⌋⌋ + 1` (`≈ n^{1/4}`). -/
def scZ : ℕ := Nat.sqrt (Nat.sqrt I.n) + 1

/-- The candidate pairs `(i, u)` with `i % z = p`, `u % z = q`, `u ∈ F_i`, in lexicographic
order (block `b = p z + q`). -/
def scPairs (p q : ℕ) : List (ℕ × ℕ) :=
  ((List.range I.m).filter fun i => i % scZ I = p).flatMap fun i =>
    (((I.setOf i).sort (· ≤ ·)).filter fun u => u % scZ I = q).map fun u => (i, u)

/-- `r_{p,q}` of a semi-matching: the number of `u` with `u % z = q` matched into `I_p`. -/
def semiCnt (σ : Fin I.n → Fin I.m) (p q : ℕ) : ℕ :=
  (univ.filter fun u : Fin I.n => (u : ℕ) % scZ I = q ∧ (σ u : ℕ) % scZ I = p).card

/-- The block bits for the guess `r` (a list indexed by `b = p z + q`). -/
def scBits (r : List ℕ) (b : ℕ) : ℕ :=
  blkBits (scPairs I (b / scZ I) (b % scZ I)).length (r.getD b 0)

/-- The first variable of block `b`. -/
def scOff (r : List ℕ) (b : ℕ) : ℕ := ((List.range b).map (scBits I r)).sum

/-- The variables of block `b`. -/
def scBlkVars (r : List ℕ) (b : ℕ) : List ℕ := (List.range (scBits I r b)).map (scOff I r b + ·)

/-- The pairs selected by the values `vs` of block `b` (`none`: invalid code). -/
def scDecode (r : List ℕ) (b : ℕ) (vs : List ℕ) : Option (List (ℕ × ℕ)) :=
  let E := (scPairs I (b / scZ I) (b % scZ I)).length
  let c := ofBitsL vs
  if c < Nat.choose E (r.getD b 0) then
    some ((unrankSub E (r.getD b 0) c).map fun pos => (scPairs I (b / scZ I) (b % scZ I)).getD pos (0, 0))
  else none

/-- Split `vs` into consecutive chunks of the given lengths, decode each with its block. -/
def scDecodeAll (r : List ℕ) (bs : List ℕ) (vs : List ℕ) : Option (List (ℕ × ℕ)) :=
  match bs with
  | [] => some []
  | b :: bs' => do
    let s ← scDecode I r b (vs.take (scBits I r b))
    let t ← scDecodeAll r bs' (vs.drop (scBits I r b))
    pure (s ++ t)

/-- The blocks read by constraint `j`: `C_q` (`j = q < z`) reads blocks `p z + q`, `p < z`;
`C'_p` (`j = z + p`) reads blocks `p z + q`, `q < z`. -/
def scCBlocks (j : ℕ) : List ℕ :=
  if j < scZ I then (List.range (scZ I)).map fun p => p * scZ I + j
  else (List.range (scZ I)).map fun q => (j - scZ I) * scZ I + q

/-- The semi-matching CSP for the guess `r` (KKN Lemma 4.5 with the ring-valued `C'_p`). -/
def scCsp (r : List ℕ) : SCCsp where
  nv := scOff I r (scZ I * scZ I)
  scopes := (List.range (2 * scZ I)).map fun j => (scCBlocks I j).flatMap (scBlkVars I r)
  ev j vs :=
    match scDecodeAll I r (scCBlocks I j) vs with
    | none => none
    | some sel =>
      if j < scZ I then
        if (sel.map Prod.snd).Nodup ∧
            (sel.map Prod.snd).length = ((List.range I.n).filter fun u => u % scZ I = j).length
        then some 0 else none
      else some (setWt I.wtOf (sel.map Prod.fst).toFinset)

/-- All lists `l` with `l.length = bs.length` and `l[i] ≤ bs[i]`. -/
def boundedLists : List ℕ → List (List ℕ)
  | [] => [[]]
  | b :: bs => (List.range (b + 1)).flatMap fun x => (boundedLists bs).map (x :: ·)

/-- The guesses: `r_{p,q} ≤ |E_{p,q}|` with `Σ_p r_{p,q} = |U_q|` for every `q`. -/
def scGuesses : List (List ℕ) :=
  (boundedLists ((List.range (scZ I * scZ I)).map fun b =>
      (scPairs I (b / scZ I) (b % scZ I)).length)).filter fun r =>
    decide (∀ q < scZ I, ((List.range (scZ I)).map fun p => r.getD (p * scZ I + q) 0).sum =
      ((List.range I.n).filter fun u => u % scZ I = q).length)

/-- The least exponent `e ≤ n W` with a nonzero coefficient. -/
def lowestCoeff (P : SCCsp) (D : ℕ) : Option ℕ := (List.range (D + 1)).find? fun e => P.coeff e ≠ 0

/-- The sparse answer: the least, over the guesses, of the least exponent. -/
def scSparse : Option ℕ :=
  (scGuesses I).foldl (fun acc r => optMin acc (lowestCoeff (scCsp I r) (I.n * I.W))) none

/-! ## Small `n`: dynamic programming over subsets of the universe -/

/-- The bit mask of a set. -/
def setMask (F : Finset ℕ) : ℕ := ∑ u ∈ F, 2 ^ u

/-- One DP entry: the least weight of a family of sets covering the mask `X` (`X ⊆ range n`):
`0` for `X = 0`, else the least `wt_i + dp[X \ F_i]` over the `i` with `F_i ∩ X ≠ ∅`. -/
def dpStep (tab : List (Option ℕ)) (X : ℕ) : Option ℕ :=
  if X = 0 then some 0 else
    ((List.range I.m).filter fun i => (X &&& setMask (I.setOf i)) ≠ 0).foldl
      (fun acc i => optMin acc ((tab.getD (X - (X &&& setMask (I.setOf i))) none).map
        (· + I.wtOf i))) none

/-- The DP table for the masks `0, …, 2^n − 1`. -/
def scDPTab : List (Option ℕ) :=
  (List.range (2 ^ I.n)).foldl (fun tab X => tab ++ [dpStep I tab X]) []

/-- The DP answer: the entry of the full mask. -/
def scDP : Option ℕ := (scDPTab I).getD (2 ^ I.n - 1) none

/-! ## The answer of the algorithm -/

/-- DP below the threshold `n0`; otherwise the least sparse answer over the containers. -/
def scAnswer (n0 : ℕ) : Option ℕ :=
  if I.n < n0 then scDP I
  else (scConts I).foldl (fun acc C => optMin acc (scSparse (subInst I C))) none

end SC

end RingCSP.Cont
