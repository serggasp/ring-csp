module

public import RingCSP.SpecCont
public import RingCSP.Cont.WDefs

@[expose] public section

namespace RingCSP.Cont.Pack

open Finset RingCSPSpecCont

/-! ### Packings and the preference order -/

/-- `Q` is a packing of `j` sets: `j` indices `< m` with pairwise disjoint sets. -/
def IsPack (m : ℕ) (A : ℕ → Finset ℕ) (j : ℕ) (Q : Finset ℕ) : Prop :=
  Q ⊆ range m ∧ Q.card = j ∧ (Q : Set ℕ).PairwiseDisjoint A

/-- The union of the sets of a family of indices. -/
def uni (A : ℕ → Finset ℕ) (Q : Finset ℕ) : Finset ℕ := Q.biUnion A

/-- Preference: `Q` is preferred to `R` (larger weight, then `LexLt`). -/
def PrefLt (w : ℕ → ℕ) (Q R : Finset ℕ) : Prop :=
  setWt w R < setWt w Q ∨ (setWt w Q = setWt w R ∧ LexLt Q R)

instance decLexLt (S T : Finset ℕ) : Decidable (LexLt S T) := by
  unfold LexLt; infer_instance

instance decPrefLt (w : ℕ → ℕ) (Q R : Finset ℕ) : Decidable (PrefLt w Q R) := by
  unfold PrefLt; infer_instance

/-- `P` is the preferred `j`-packing (KPSZ: the lexicographically first maximum-weight one). -/
def IsPreferred (m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (j : ℕ) (P : Finset ℕ) : Prop :=
  IsPack m A j P ∧ ∀ R, IsPack m A j R → R ≠ P → PrefLt w P R

/-- `Y_Q = ⋃ (P \ Q)`: the elements of the rest of `P`. -/
def yOf (A : ℕ → Finset ℕ) (P Q : Finset ℕ) : Finset ℕ := uni A (P \ Q)

/-! ### Padding to size exactly `d` -/

/-- An element larger than every element of the sets of index `< m`. -/
def fresh (m : ℕ) (A : ℕ → Finset ℕ) : ℕ := ((range m).biUnion A).sup id + 1

/-- The set of index `i` padded by `d - |A i|` private elements `fresh + d i + t`. -/
def padA (d m : ℕ) (A : ℕ → Finset ℕ) (i : ℕ) : Finset ℕ :=
  A i ∪ (range (d - (A i).card)).image fun t => fresh m A + d * i + t

/-- A bound on all elements of the padded sets of index `< m`. -/
def padBound (d m : ℕ) (A : ℕ → Finset ℕ) : ℕ := fresh m A + d * m + d

/-! ### The polynomial method (substitute for FLPS representative families) -/

/-- `Φ_A = ∏_{a∈A} Σ_{j ≤ q} a^j z_j ∈ 𝔽_P[z_0, …, z_q]`, homogeneous of degree `|A|`. -/
noncomputable def phi (P q : ℕ) (A : Finset ℕ) : MvPolynomial (Fin (q + 1)) (ZMod P) :=
  ∏ a ∈ A, ∑ j : Fin (q + 1), MvPolynomial.C ((a : ZMod P) ^ (j : ℕ)) * MvPolynomial.X j

/-- `Q_Y(t) = ∏_{y∈Y} (t − y) ∈ 𝔽_P[t]`. -/
noncomputable def qPoly (P : ℕ) (Y : Finset ℕ) : Polynomial (ZMod P) :=
  ∏ y ∈ Y, (Polynomial.X - Polynomial.C (y : ZMod P))

/-- The coefficients `q_0, …, q_q` of `Q_Y` (the point at which `Φ_A` is evaluated). -/
noncomputable def yCoeffs (P q : ℕ) (Y : Finset ℕ) : Fin (q + 1) → ZMod P :=
  fun j => (qPoly P Y).coeff j

open Classical in
/-- Greedy independent selection in the given order: keep `x` iff `V x` is not in the span of the
vectors of the members kept so far. -/
noncomputable def greedy (K : Type) {M α : Type} [Semiring K] [AddCommMonoid M] [Module K M]
    (V : α → M) (C : List α) : List α :=
  C.foldl (fun kept x =>
    if V x ∈ Submodule.span K {v | ∃ y ∈ kept, V y = v} then kept else kept ++ [x]) []

/-! ### Levels (KPSZ Lemma `lem:representative-subpackings`) -/

/-- All extensions `Q ∪ {a}` of members `Q` of `L` by an index `a < m`, `a ∉ Q`, whose set is
disjoint from `⋃ Q` (in the order of `L`, then of `a`). -/
def extend (m : ℕ) (A : ℕ → Finset ℕ) (L : List (Finset ℕ)) : List (Finset ℕ) :=
  L.flatMap fun Q =>
    ((List.range m).filter fun a => decide (a ∉ Q ∧ Disjoint (A a) (uni A Q))).map
      fun a => insert a Q

/-- Sorting by preference (stable; `PrefLt` is a strict total order on packings of equal size). -/
def sortPref (w : ℕ → ℕ) (L : List (Finset ℕ)) : List (Finset ℕ) :=
  L.mergeSort fun Q R => decide (PrefLt w Q R ∨ Q = R)

/-- Keep the first member for each union. -/
def firstPerUnion (A : ℕ → Finset ℕ) (L : List (Finset ℕ)) : List (Finset ℕ) :=
  L.foldl (fun kept Q => if kept.any (fun R => decide (uni A R = uni A Q)) then kept
    else kept ++ [Q]) []

/-- One level: extend, sort by preference, first per union, then the greedy selection on the
vectors `Φ_{⋃Q}` with `q` the size of the forbidden sets. -/
noncomputable def levelStep (P q m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (L : List (Finset ℕ)) :
    List (Finset ℕ) :=
  greedy (ZMod P) (fun Q => phi P q (uni A Q)) (firstPerUnion A (sortPref w (extend m A L)))

/-- The levels `L_0 = [∅], L_1, …` for the target size `k` (level `i` uses `q = d(k − i)`). -/
noncomputable def levels (P d k m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) : ℕ → List (Finset ℕ)
  | 0 => [∅]
  | i + 1 => levelStep P (d * (k - (i + 1))) m A w (levels P d k m A w i)

/-! ### The frequency lemma (KPSZ Lemma `lem:frequency`) -/

/-- `L_Z`: the members of `L` containing `Z`. -/
def subL (L : List (Finset ℕ)) (Z : Finset ℕ) : List (Finset ℕ) := L.filter fun Q => decide (Z ⊆ Q)

/-- `F_Z`: the indices `a < m` contained in at least `|L_Z|/D` members of `L_Z`. -/
def freqSet (m D : ℕ) (L : List (Finset ℕ)) (Z : Finset ℕ) : Finset ℕ :=
  (range m).filter fun a =>
    (subL L Z).length ≤ D * ((subL L Z).filter fun Q => decide (a ∈ Q)).length

/-- The outputs `F_Z` for every member `Q` of `L` and every proper subset `Z ⊊ Q` (as sublists of
the sorted list of `Q`, the full one excluded). -/
def freqOut (m D : ℕ) (L : List (Finset ℕ)) : List (Finset ℕ) :=
  L.flatMap fun Q =>
    (((Q.sort (· ≤ ·)).sublists.filter fun s => decide (s.length < Q.card)).map
      fun s => freqSet m D L s.toFinset)

/-! ### KPSZ Theorem 1.1 and `LocalPacking` -/

/-- The prime used for the target size `j`: the least prime above every padded element. -/
def primeAbove (N : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (N + 1))

/-- The prime of the levels: above all padded elements. -/
def pkPrime (d m : ℕ) (A : ℕ → Finset ℕ) : ℕ := primeAbove (padBound d m A)

/-- The frequency threshold `D = (3 ⌈j/r⌉)^d`, `r = ⌊j/b⌋`. -/
def dPar (d j b : ℕ) : ℕ := (3 * ((j + j / b - 1) / (j / b))) ^ d

/-- The listed families for the target size `j` and the block parameter `b` (`2 ≤ b ≤ j`): the
frequency outputs on the level `r = ⌊j/b⌋` of the padded instance. -/
noncomputable def sparsify (d b j m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) : List (Finset ℕ) :=
  freqOut m (dPar d j b) (levels (pkPrime d m A) d j m (padA d m A) w (j / b))

/-- `LocalPacking`: the last level for `r = j` (empty, or the preferred `j`-packing). -/
noncomputable def localPacking (d j m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) : List (Finset ℕ) :=
  levels (pkPrime d m A) d j m (padA d m A) w j

/-! ### The packing CSP `I_F` (Boolean variables, constraints of arity ≤ 3) -/

/-- Constraint kinds: `wt a` on `[x]` is `t^{a x}`; `first` on `[x, y]` is `[y = x]`;
`chain` on `[p, x, y]` is `[¬(p ∧ x) ∧ y = p ∨ x]` (values `some 0` = 1, `none` = 0). -/
inductive PKind where
  | wt (a : ℕ)
  | first
  | chain
  deriving DecidableEq

/-- The value of a constraint on the values of its scope (variables Boolean: `0`/`1`). -/
def kindEv : PKind → List ℕ → Option ℕ
  | .wt a, [x] => some (x * a)
  | .first, [x, y] => if y = x then some 0 else none
  | .chain, [p, x, y] => if p = 1 ∧ x = 1 then none else if y = max p x then some 0 else none
  | _, _ => none

/-- A Boolean CSP: `nv` variables of domain `{0, 1}`, constraints `(scope, kind)`. -/
structure PCsp where
  nv : ℕ
  cons : List (List ℕ × PKind)

/-- The exponent of `t` of an assignment (`none` if some constraint is `0`). -/
def PCsp.val (C : PCsp) (φ : ℕ → ℕ) : Option ℕ :=
  C.cons.foldr (fun c acc => Option.map₂ (· + ·) (kindEv c.2 (c.1.map φ)) acc) (some 0)

/-- The coefficient of `t^e` of the partition function: the number of assignments of value `t^e`. -/
def pcCount (C : PCsp) (e : ℕ) : ℕ :=
  (univ.filter fun φ : Fin C.nv → Fin 2 =>
    C.val (fun x => if h : x < C.nv then ((φ ⟨x, h⟩ : Fin 2) : ℕ) else 0) = some e).card

/-- The positions `i` (in `F`) of the sets containing `v`. -/
def occOf (A : ℕ → Finset ℕ) (F : List ℕ) (v : ℕ) : List ℕ :=
  (List.range F.length).filter fun i => decide (v ∈ A (F.getD i 0))

/-- The chain of an element with occurrences `occ`, auxiliary variables `base, base+1, …`. -/
def chainCons (base : ℕ) : List ℕ → List (List ℕ × PKind)
  | [] => []
  | o :: os => ([o, base], .first) :: (os.zipIdx 1).map fun p => ([base + p.2 - 1, p.1, base + p.2], .chain)

/-- The chains of the elements `vs`, auxiliary variables from `base` on. -/
def elemCons (A : ℕ → Finset ℕ) (F : List ℕ) : ℕ → List ℕ → List (List ℕ × PKind)
  | _, [] => []
  | base, v :: vs => chainCons base (occOf A F v) ++ elemCons A F (base + (occOf A F v).length) vs

/-- The elements of the sets of `F`, increasing. -/
def elemsOf (A : ℕ → Finset ℕ) (F : List ℕ) : List ℕ := (F.toFinset.biUnion A).sort (· ≤ ·)

/-- `I_F` with `t₂ = t^B`: variable `i < |F|` is `x_{F[i]}` with constraint `t^{(w + B) x}`; then the
chains of the elements. -/
def pkCsp (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (B : ℕ) (F : List ℕ) : PCsp where
  nv := F.length + ((elemsOf A F).map fun v => (occOf A F v).length).sum
  cons := ((List.range F.length).map fun i => ([i], PKind.wt (w (F.getD i 0) + B))) ++
    elemCons A F F.length (elemsOf A F)

/-- `B`: one more than the weight of all of `F`. -/
def bigB (w : ℕ → ℕ) (F : Finset ℕ) : ℕ := setWt w F + 1

/-- The largest weight `a < B` of a `j`-packing in `F`, read off the counts (`none` if none). -/
def famBest (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (j : ℕ) (F : Finset ℕ) : Option ℕ :=
  ((List.range (bigB w F)).filter fun a =>
    decide (pcCount (pkCsp A w (bigB w F) (F.sort (· ≤ ·))) (a + j * bigB w F) ≠ 0)).getLast?

/-! ### The parameter `b` and the algorithm -/

/-- `ℓ₁ ℓ₂²` with `ℓ₁ = ⌊log₂(k+2)⌋`, `ℓ₂ = ⌊log₂ ⌊log₂(k+4)⌋⌋ + 1` (integer versions of `r₁`, `r₂`). -/
def bTarget (k : ℕ) : ℕ := Nat.log 2 (k + 2) * (Nat.log 2 (Nat.log 2 (k + 4)) + 1) ^ 2

/-- `b = max 2 ⌈(ℓ₁ ℓ₂²)^{1/(2d)}⌉` (within constant factors of `(√r₁ r₂)^{1/d}`). -/
def bPar (d k : ℕ) : ℕ :=
  max 2 (Nat.find (p := fun b => bTarget k ≤ b ^ (2 * d) ∨ bTarget k ≤ b) ⟨bTarget k, Or.inr le_rfl⟩)

/-- The largest weight of a packing of exactly `j` sets (`none` if there is none): `LocalPacking`
if `j < b`, otherwise the best over the listed families. -/
noncomputable def pkBest (d k j m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) : Option ℕ :=
  if j < bPar d k then ((localPacking d j m A w).map (setWt w)).max?
  else ((sparsify d (bPar d k) j m A w).filterMap (famBest A w j)).max?

/-- The answer: the largest `pkBest` over `j ≤ min(k, m)` (`0` for the empty packing). -/
noncomputable def pkSolve (d : ℕ) (I : PackInst) : ℕ :=
  ((List.range (min I.k I.m + 1)).filterMap fun j => pkBest d I.k j I.m I.setOf I.wtOf).foldr max 0

/-! ### Max `k`-Coverage as packing -/

/-- The packing instance of a coverage instance: every nonempty subset `A'` of every set (as a
sublist of the deduplicated list), with weight `Σ_{v∈A'} u_v`; weight bound `W · (max size)`. -/
def covToPack (I : CovInst) : PackInst where
  k := I.k
  W := I.W * (I.sets.map List.length).foldr max 0
  sets := I.sets.flatMap fun A => A.dedup.sublists.filter fun s => decide (s ≠ [])
  wt := (I.sets.flatMap fun A => A.dedup.sublists.filter fun s => decide (s ≠ [])).map
    fun s => (s.map fun v => I.u.getD v 0).sum

end RingCSP.Cont.Pack
