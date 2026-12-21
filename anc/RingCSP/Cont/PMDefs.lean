module

public import RingCSP.Cont.PDefs
public import RingCSP.Cont.EDefs
public import RingCSP.Cont.IODefs

@[expose] public section

namespace RingCSP.Cont.Pack

open RingCSPSpec RingCSPSpecCont RingCSP.Cont Groundwork

/-! ## Normalisation and compression -/

/-- Increasing sort of a list of numbers. -/
def sortN (l : List ℕ) : List ℕ := l.mergeSort fun a b => decide (a ≤ b)

/-- The distinct elements of all sets, increasing. -/
def elemsAll (sets : List (List ℕ)) : List ℕ := sortN sets.flatten.dedup

/-- Compression: every element replaced by its rank among all elements; sets increasing, without
repetition. -/
def compressSets (sets : List (List ℕ)) : List (List ℕ) :=
  sets.map fun A => sortN (A.dedup.map fun v => (elemsAll sets).idxOf v)

/-- The prepared packing tuple `(k, W, compressed sets, weights)`. -/
def pkPrep (t : SCT) : SCT := (t.1, t.2.1, compressSets t.2.2.1, t.2.2.2)

/-- The tuple of a packing instance. -/
def packT (I : PackInst) : SCT := (I.k, I.W, I.sets, I.wt)

/-- Coverage instances with every set cut to at most `d` distinct elements (the identity when all
sets have at most `d` elements, P19), so that `covToPack` stays polynomial on every input. -/
def covTrunc (d : ℕ) (I : CovInst) : CovInst :=
  { I with sets := I.sets.map fun A => if A.dedup.length ≤ d then A else A.dedup.take d }

/-! ## Accessors, pads, prime -/

/-- The largest weight of an index `< m`. -/
def wmax (t : SCT) : ℕ := ((List.range t.2.2.1.length).map fun i => t.2.2.2.getD i 0).foldr max 0

/-- `fresh` on lists: one more than the largest element. -/
def freshL (sets : List (List ℕ)) : ℕ := sets.flatten.foldr max 0 + 1

/-- The padded set of index `i` (list version of `padA`). -/
def padL (d : ℕ) (sets : List (List ℕ)) (i : ℕ) : List ℕ :=
  sets.getD i [] ++ (List.range (d - (sets.getD i []).length)).map fun t => freshL sets + d * i + t

/-- All padded sets. -/
def psetsL (d : ℕ) (sets : List (List ℕ)) : List (List ℕ) := (List.range sets.length).map (padL d sets)

/-- `padBound` on lists. -/
def pbound (d : ℕ) (sets : List (List ℕ)) : ℕ := freshL sets + d * sets.length + d

/-- Primality by trial division. -/
def trialPrime (p : ℕ) : Bool := decide (2 ≤ p) && (List.range' 2 (p - 2)).all fun q => p % q != 0

/-- The least prime in `(N, 2N + 2]` by trial division if `N + 2 ≤ |pad|` (then `= primeAbove N`,
P18), else `2` (so that it is polynomial in the input on every input). -/
def primeTD (pad : List Unit) (N : ℕ) : ℕ :=
  if N + 2 ≤ pad.length then ((List.range' (N + 1) (N + 2)).find? trialPrime).getD 2 else 2

/-- `bPar` by a bounded search (`= bPar`, P18). -/
def bParL (d k : ℕ) : ℕ :=
  max 2 (((List.range (bTarget k + 1)).find? fun b =>
    decide (bTarget k ≤ b ^ (2 * d) ∨ bTarget k ≤ b)).getD 0)

/-- The length of the global pad: degrees `(j + 1) B ≤ (min(k, m) + 1)(m wmax + 1)`, and the trial
division up to `2 padBound + 2`. -/
def gLen (d : ℕ) (t : SCT) : ℕ :=
  (min t.1 t.2.2.1.length + 1) * (t.2.2.1.length * wmax t + 1) + 2 * pbound d t.2.2.1 + 2

/-! ## Packings as increasing lists -/

/-- The union of the padded sets of `Q`, increasing. -/
def uniL (PS : List (List ℕ)) (Q : List ℕ) : List ℕ := sortN (Q.flatMap fun i => PS.getD i []).dedup

/-- Disjointness of lists. -/
def disjL (a b : List ℕ) : Bool := a.all fun x => !b.contains x

/-- `extend` on lists (the index inserted in order). -/
def extendL (m : ℕ) (PS : List (List ℕ)) (L : List (List ℕ)) : List (List ℕ) :=
  L.flatMap fun Q =>
    ((List.range m).filter fun a => !Q.contains a && disjL (PS.getD a []) (uniL PS Q)).map
      fun a => Q.orderedInsert (· ≤ ·) a

/-- The weight of an index list. -/
def wtL (w : List ℕ) (Q : List ℕ) : ℕ := (Q.map fun i => w.getD i 0).sum

/-- `LexLt` on increasing lists: shorter first, then lexicographic. -/
def lexLtL (Q R : List ℕ) : Bool :=
  decide (Q.length < R.length) || (decide (Q.length = R.length) && decide (Q < R))

/-- `PrefLt ∨ =` on increasing lists. -/
def prefLeL (w : List ℕ) (Q R : List ℕ) : Bool :=
  decide (wtL w R < wtL w Q) || (decide (wtL w Q = wtL w R) && (lexLtL Q R || Q == R))

/-- `sortPref` on lists. -/
def sortPrefL (w : List ℕ) (L : List (List ℕ)) : List (List ℕ) := L.mergeSort (prefLeL w)

/-- `firstPerUnion` on lists. -/
def firstPerUnionL (PS : List (List ℕ)) (L : List (List ℕ)) : List (List ℕ) :=
  L.foldl (fun kept Q => if kept.any (fun R => uniL PS R == uniL PS Q) then kept else kept ++ [Q])
    []

/-! ## Coefficient vectors of `Φ` -/

/-- The exponent lists of length `n` and sum `p` (lexicographic by the first exponent). -/
def monos : ℕ → ℕ → List (List ℕ)
  | 0, p => if p = 0 then [[]] else []
  | n + 1, p => (List.range (p + 1)).flatMap fun a => (monos n (p - a)).map (a :: ·)

/-- Multiplication of the vector `v` (on `monos n s`) by the linear form `Σ_j c_j z_j`, mod `P`:
the vector on `monos n (s + 1)`. -/
def mulLin (P n s : ℕ) (v c : List ℕ) : List ℕ :=
  (monos n (s + 1)).map fun μ =>
    ((List.range n).map fun j =>
      if μ.getD j 0 = 0 then 0
      else c.getD j 0 * v.getD ((monos n s).idxOf (μ.set j (μ.getD j 0 - 1))) 0).sum % P

/-- The coefficients of `Σ_{j ≤ q} a^j z_j`, mod `P`. -/
def linCoeffs (P q a : ℕ) : List ℕ := (List.range (q + 1)).map fun j => a ^ j % P

/-- The coefficient vector of `Φ_U = ∏_{a ∈ U} Σ_j a^j z_j` on `monos (q+1) |U|`, mod `P`. -/
def phiVec (P q : ℕ) (U : List ℕ) : List ℕ :=
  (U.foldl (fun (st : ℕ × List ℕ) a => (st.1 + 1, mulLin P (q + 1) st.1 st.2 (linCoeffs P q a)))
    (0, [1 % P])).2

/-- An exponent list as a monomial in `n` variables. -/
noncomputable def expF (n : ℕ) (μ : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => μ.getD i 0

/-- A list as a vector of `(ZMod P)^n` (`0` beyond its length). -/
def toVecZ (P n : ℕ) (l : List ℕ) : Fin n → ZMod P := fun i => (l.getD i 0 : ZMod P)

/-! ## Gaussian elimination mod `P` -/

/-- `(a u − b v) mod P`, entrywise. -/
def lcomb (P a : ℕ) (u : List ℕ) (b : ℕ) (v : List ℕ) : List ℕ :=
  List.zipWith (fun x y => (a * x + (P - b % P) * y) % P) u v

/-- Reduce `v` by the rows `(pivot, row)` in order: `v ↦ row[piv] v − v[piv] row`. -/
def reduceV (P : ℕ) (rows : List (ℕ × List ℕ)) (v : List ℕ) : List ℕ :=
  rows.foldl (fun v r => if v.getD r.1 0 = 0 then v else lcomb P (r.2.getD r.1 0) v (v.getD r.1 0) r.2)
    v

/-- One step: reduce, keep `x` (with a new row, pivot its first nonzero entry) iff a nonzero entry is
left. -/
def gaussStep {α : Type} (P : ℕ) (vec : α → List ℕ) (st : List α × List (ℕ × List ℕ)) (x : α) :
    List α × List (ℕ × List ℕ) :=
  match firstNZ (reduceV P st.2 ((vec x).map (· % P))) with
  | none => st
  | some p => (st.1 ++ [x], st.2 ++ [(p, reduceV P st.2 ((vec x).map (· % P)))])

/-- Gaussian elimination: the members kept, in order (`= greedy (ZMod P)`, P12b). -/
def gaussSel {α : Type} (P : ℕ) (vec : α → List ℕ) (C : List α) : List α :=
  (C.foldl (gaussStep P vec) ([], [])).1

/-! ## Levels -/

/-- The pad is long enough for the vectors of a union `U` with forbidden size `q`. -/
def vdimOK (q : ℕ) (lpad : List Unit) (U : List ℕ) : Bool :=
  decide (q ≤ lpad.length) && decide ((U.length + q).choose q ≤ lpad.length)

/-- `phiVec`, guarded by the pad. -/
def vecG (P q : ℕ) (lpad : List Unit) (U : List ℕ) : List ℕ :=
  if vdimOK q lpad U then phiVec P q U else []

/-- One level on lists. -/
def levelStepL (P q m : ℕ) (PS : List (List ℕ)) (w : List ℕ) (lpad : List Unit)
    (L : List (List ℕ)) : List (List ℕ) :=
  gaussSel P (fun Q => vecG P q lpad (uniL PS Q)) (firstPerUnionL PS (sortPrefL w (extendL m PS L)))

/-- The levels on lists (target size `j`). -/
def levelsL (P d j m : ℕ) (PS : List (List ℕ)) (w : List ℕ) (lpad : List Unit) :
    ℕ → List (List ℕ)
  | 0 => [[]]
  | i + 1 => levelStepL P (d * (j - (i + 1))) m PS w lpad (levelsL P d j m PS w lpad i)

/-- The level pad for the target `j` and the last level `r`: `d j` plus the largest dimension. -/
def lpadLen (d j r : ℕ) : ℕ := d * j + ((List.range (r + 1)).map fun i => (d * j).choose (d * i)).foldr max 0

/-! ## Frequency lemma on lists -/

/-- `L_Z` on lists. -/
def subLL (L : List (List ℕ)) (Z : List ℕ) : List (List ℕ) := L.filter fun Q => Z.all Q.contains

/-- `F_Z` on lists (increasing). -/
def freqSetL (m D : ℕ) (L : List (List ℕ)) (Z : List ℕ) : List ℕ :=
  (List.range m).filter fun a =>
    decide ((subLL L Z).length ≤ D * ((subLL L Z).filter fun Q => Q.contains a).length)

/-- `freqOut` on lists (the proper sublists of each member). -/
def freqOutL (m D : ℕ) (L : List (List ℕ)) : List (List ℕ) :=
  L.flatMap fun Q => ((Q.sublists.filter fun s => decide (s.length < Q.length)).map
    fun s => freqSetL m D L s)

/-! ## The packing CSP on lists and its engine instance -/

/-- `occOf` on lists. -/
def occOfL (sets : List (List ℕ)) (F : List ℕ) (v : ℕ) : List ℕ :=
  (List.range F.length).filter fun i => (sets.getD (F.getD i 0) []).contains v

/-- `elemsOf` on lists. -/
def elemsOfL (sets : List (List ℕ)) (F : List ℕ) : List ℕ := sortN (F.flatMap fun i => sets.getD i []).dedup

/-- `elemCons` on lists. -/
def elemConsL (sets : List (List ℕ)) (F : List ℕ) : ℕ → List ℕ → List (List ℕ × PKind)
  | _, [] => []
  | base, v :: vs => chainCons base (occOfL sets F v) ++
      elemConsL sets F (base + (occOfL sets F v).length) vs

/-- `pkCsp` on lists (`= pkCsp`, P18). -/
def pkCspL (sets : List (List ℕ)) (w : List ℕ) (B : ℕ) (F : List ℕ) : PCsp where
  nv := F.length + ((elemsOfL sets F).map fun v => (occOfL sets F v).length).sum
  cons := ((List.range F.length).map fun i => ([i], PKind.wt (w.getD (F.getD i 0) 0 + B))) ++
    elemConsL sets F F.length (elemsOfL sets F)

/-- `bigB` on lists. -/
def bigBL (w : List ℕ) (F : List ℕ) : ℕ := wtL w F + 1

/-- The bits `idx / 2^i % 2`, `i < r` (inverse of `binIdx` on 0/1 lists). -/
def bitsOf (r idx : ℕ) : List ℕ := (List.range r).map fun i => idx / 2 ^ i % 2

/-- `none ↦ 0`, `some a ↦ a + 1` (the entries of `tabEv`). -/
def optCode : Option ℕ → ℕ
  | none => 0
  | some a => a + 1

/-- The table of a kind on `r` Boolean variables. -/
def kindTab (κ : PKind) (r : ℕ) : List ℕ := (List.range (2 ^ r)).map fun idx => optCode (kindEv κ (bitsOf r idx))

/-- The engine instance of a Boolean CSP with the unary degree bound `deg`. -/
def toBCspU (C : PCsp) (deg : List Unit) : BCsp :=
  ((C.cons.map fun c => (kindTab c.2 c.1.length).length :: kindTab c.2 c.1.length).flatten,
    List.replicate C.nv 2, C.cons.map Prod.fst, deg)

/-- The engine instance with degree bound `D` (P16: `gfCoef tabEv (toBCsp C D) e = pcCount C e`). -/
def toBCsp (C : PCsp) (D : ℕ) : BCsp := toBCspU C (List.replicate D ())

/-- The answer of a family from the coefficients `g`: the largest `a < B` with `g[a + jB] ≠ 0`
(the range cut at `|g|`, which changes nothing as `g.getD` is `0` beyond `|g|`). -/
def famBestOf (B j : ℕ) (g : List ℕ) : Option ℕ :=
  ((List.range (min B g.length)).filter fun a => decide (g.getD (a + j * B) 0 ≠ 0)).getLast?

/-- The engine instance of the family `F` (degree bound `(j+1) B`, cut from the pad). -/
def famBCsp (sets : List (List ℕ)) (w : List ℕ) (j : ℕ) (pad : List Unit) (F : List ℕ) : BCsp :=
  toBCspU (pkCspL sets w (bigBL w F) F) (pad.take ((j + 1) * bigBL w F))

/-- `famBest` on lists, through the generating polynomial. -/
def famBestL (sets : List (List ℕ)) (w : List ℕ) (j : ℕ) (pad : List Unit) (F : List ℕ) : Option ℕ :=
  famBestOf (bigBL w F) j (gf tabEv (famBCsp sets w j pad F))

/-- The larger of two optional numbers. -/
def optMax : Option ℕ → Option ℕ → Option ℕ
  | none, o => o
  | some a, none => some a
  | some a, some b => some (max a b)

/-! ## The list algorithm -/

/-- The last level: `j` if `j < b`, else `⌊j/b⌋`. -/
def rOf (d : ℕ) (t : SCT) (j : ℕ) : ℕ := if j < bParL d t.1 then j else j / bParL d t.1

/-- The last level of the target `j` (global pad `pad`). -/
def levOf (d : ℕ) (t : SCT) (pad : List Unit) (j : ℕ) : List (List ℕ) :=
  levelsL (primeTD pad (pbound d t.2.2.1)) d j t.2.2.1.length (psetsL d t.2.2.1) t.2.2.2
    (List.replicate (lpadLen d j (rOf d t j)) ()) (rOf d t j)

/-- The members `Q` with `2^|Q| ≤ n` (a guard for `freqOutL`, which makes `2^|Q|` entries per
member; in runs it removes nothing: the members of level `r` have `r` indices and
`2^r ≤ C(dj, dr) ≤ lpadLen d j r` for `r ≤ j/2`, P18). -/
def capL (n : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.filter fun Q => decide (2 ^ Q.length ≤ n)

/-- The cap removes nothing when every member satisfies it. -/
theorem capL_of_le (n : ℕ) (L : List (List ℕ)) (h : ∀ Q ∈ L, 2 ^ Q.length ≤ n) : capL n L = L :=
  List.filter_eq_self.2 fun Q hQ => decide_eq_true (h Q hQ)

/-- The families of the target `j` (`j ≥ b`). -/
def famsL (d : ℕ) (t : SCT) (pad : List Unit) (j : ℕ) : List (List ℕ) :=
  freqOutL t.2.2.1.length (dPar d j (bParL d t.1))
    (capL (lpadLen d j (rOf d t j)) (levOf d t pad j))

/-- `pkBest` on lists. -/
def pkBestL (d : ℕ) (t : SCT) (pad : List Unit) (j : ℕ) : Option ℕ :=
  if j < bParL d t.1 then ((levOf d t pad j).map (wtL t.2.2.2)).max?
  else ((famsL d t pad j).map (famBestL t.2.2.1 t.2.2.2 j pad)).foldl optMax none

/-- `pkSolve` on lists (`= pkSolve d (toPack t)` for prepared `t`, P18). -/
def pkSolveL (d : ℕ) (t : SCT) : ℕ :=
  ((List.range (min t.1 t.2.2.1.length + 1)).map
    (pkBestL d t (List.replicate (gLen d t) ()))).foldl (fun acc o => max acc (o.getD 0)) 0

/-! ## The machine -/

/-- The context: the prepared tuple and the global pad. -/
abbrev PkC : Type := SCT × List Unit

/-- A unary list of length `N a`, one cell per step. -/
def unaryM {α : Type} [HasSize α] (N : α → ℕ) : Stepped α (List Unit) :=
  Stepped.foldRange N (Stepped.ofFun fun _ : α × ℕ => ()) (fun acc _ _ => () :: acc) (fun _ => [])

/-- One level step inside the loop (input `((ctx, j), lpad)`, level index `i`). -/
def levG (d : ℕ) (L : List (List ℕ)) (i : ℕ) (y : (PkC × ℕ) × List Unit) : List (List ℕ) :=
  levelStepL (primeTD y.1.1.2 (pbound d y.1.1.1.2.2.1)) (d * (y.1.2 - (i + 1)))
    y.1.1.1.2.2.1.length (psetsL d y.1.1.1.2.2.1) y.1.1.1.2.2.2 y.2 L

/-- The levels of the target `j`. -/
def levM (d : ℕ) : Stepped ((PkC × ℕ) × List Unit) (List (List ℕ)) :=
  Stepped.foldRange (fun y => rOf d y.1.1.1 y.1.2)
    (Stepped.ofFun fun p : ((PkC × ℕ) × List Unit) × ℕ => p.1) (fun L i y => levG d L i y)
    (fun _ => [[]])

/-- The state after the levels. -/
abbrev PkL : Type := ((PkC × ℕ) × List Unit) × List (List ℕ)

/-- `j < b`: LocalPacking. -/
def jSel (d : ℕ) (z : PkL) : PkL ⊕ PkL :=
  if z.1.1.2 < bParL d z.1.1.1.1.1 then .inl z else .inr z

/-- LocalPacking: the largest weight in the last level. -/
def localM : Stepped PkL (Option ℕ) :=
  Stepped.ofFun fun z : PkL => (z.2.map (wtL z.1.1.1.1.2.2.2)).max?

/-- The state of the family loop: `((ctx, j), families)`. -/
abbrev PkF : Type := (PkC × ℕ) × List (List ℕ)

/-- The engine instance of the `f`-th family. -/
def famB (z : PkF × ℕ) : BCsp :=
  famBCsp z.1.1.1.1.2.2.1 z.1.1.1.1.2.2.2 z.1.1.2 z.1.1.1.2 (z.1.2.getD z.2 [])

/-- The answer of the `f`-th family from the engine's output. -/
def famPost (z : (PkF × ℕ) × List ℕ) : Option ℕ :=
  famBestOf (bigBL z.1.1.1.1.1.2.2.2 (z.1.1.2.getD z.1.2 [])) z.1.1.1.2 z.2

/-- One family: the engine, then `famPost`. -/
def famBodyM (c1 cp x0 : ℕ) : Stepped (PkF × ℕ) (Option ℕ) :=
  Stepped.bind (Stepped.mapIn famB (engM c1 cp x0 tabEv)) (Stepped.ofFun famPost)

/-- All families, folded by `optMax`. -/
def famLoopM (c1 cp x0 : ℕ) : Stepped PkF (Option ℕ) :=
  Stepped.foldRange (fun z : PkF => z.2.length) (famBodyM c1 cp x0) (fun acc _ o => optMax acc o)
    (fun _ => none)

/-- The input of the family loop: the families of the last level (its members capped by the
level pad, `capL`). -/
def sparseIn (d : ℕ) (z : PkL) : PkF :=
  (z.1.1, freqOutL z.1.1.1.1.2.2.1.length (dPar d z.1.1.2 (bParL d z.1.1.1.1.1))
    (capL z.1.2.length z.2))

/-- `j ≥ b`: the families of the last level, then the family loop. -/
def sparseM (d c1 cp x0 : ℕ) : Stepped PkL (Option ℕ) :=
  Stepped.mapIn (sparseIn d) (famLoopM c1 cp x0)

/-- The length of the level pad of the target `x.2`, cut to `0` when `j > m` (so that it is
polynomial in the input on every input). -/
def lpadN (d : ℕ) (x : PkC × ℕ) : ℕ :=
  if x.2 ≤ x.1.1.2.2.1.length then lpadLen d x.2 (rOf d x.1.1 x.2) else 0

/-- The target `j`: level pad, levels, then LocalPacking or the families. -/
def pkJM (d c1 cp x0 : ℕ) : Stepped (PkC × ℕ) (Option ℕ) :=
  Stepped.bind (unaryM (lpadN d))
    (Stepped.bind (levM d) (Stepped.branch (jSel d) localM (sparseM d c1 cp x0)))

/-- All targets `j ≤ min(k, m)`. -/
def pkCoreM (d c1 cp x0 : ℕ) : Stepped PkC ℕ :=
  Stepped.foldRange (fun c : PkC => min c.1.1 c.1.2.2.1.length + 1) (pkJM d c1 cp x0)
    (fun acc _ o => max acc (o.getD 0)) (fun _ => 0)

/-- The global pad, then the core (`pkSolveL d t`, P13a). -/
def pkMainM (d c1 cp x0 : ℕ) : Stepped SCT ℕ := Stepped.bind (unaryM (gLen d)) (pkCoreM d c1 cp x0)

/-- The machine of `thm:packing`, packing part. -/
def pkTopM (d c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn (fun x => pkPrep (decSC x)) (pkMainM d c1 cp x0)) natWord

/-- The prepared packing tuple of a coverage input. -/
def covPrep (d : ℕ) (x : List Bool) : SCT := pkPrep (packT (covToPack (covTrunc d (toCov (decCov x)))))

/-- The machine of `thm:packing`, coverage part. -/
def covTopM (d c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn (covPrep d) (pkMainM d c1 cp x0)) natWord

/-! ## The measure -/

/-- The measure of a run of `pkMainM` on `t`: the global pad, and for each `j` the level pad, the
levels and the engine measures of the families. -/
noncomputable def pkLam (c : ℝ) (d : ℕ) (t : SCT) : ℕ :=
  gLen d t + ((List.range (min t.1 t.2.2.1.length + 1)).map fun j =>
    lpadN d ((t, List.replicate (gLen d t) ()), j) + rOf d t j + 1 +
      (if j < bParL d t.1 then 0
       else ((famsL d t (List.replicate (gLen d t) ()) j).map fun F =>
         engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()) F) + 1).sum)).sum

end RingCSP.Cont.Pack
