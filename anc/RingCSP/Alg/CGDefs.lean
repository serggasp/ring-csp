module

public import RingCSP.Alg.CombDefs
public import RingCSP.Rcsp.GenDefs

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp

/-! ### Pairs and symmetric tables -/

/-- The pairs `(a, b)` with `a < b < N`, in lexicographic order. -/
def pairs (N : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun a => ((List.range N).filter fun b => decide (a < b)).map fun b => (a, b)

/-- Domain sizes given on pairs `a < b` (read at `(min, max)`), as a function on `Sym2 (Fin K)`. -/
def toSym2 (K : ℕ) (dN : ℕ → ℕ → ℕ) : Sym2 (Fin K) → ℕ :=
  Sym2.lift ⟨fun a b => dN (min a.1 b.1) (max a.1 b.1), fun a b => by dsimp only; rw [min_comm, max_comm]⟩

/-! ### Concrete graph instances -/

/-- A concrete graph instance: vertices `0, …, N-1`, edge sizes `d a b` (`a < b`), and vertex
functions `F a w` (`w b` = value of the edge `{a, b}`). -/
structure CG (R : Type) where
  /-- The number of vertices. -/
  N : ℕ
  /-- The domain size of the edge `{a, b}`, read with `a < b`. -/
  d : ℕ → ℕ → ℕ
  /-- The function of vertex `a`. -/
  F : ℕ → (ℕ → ℕ) → R

namespace CG

variable {R : Type} (G : CG R)

/-- The edges: pairs `a < b`. -/
abbrev Edge : Type := {p : Fin G.N × Fin G.N // p.1 < p.2}

/-- Assignments: a value `< d a b` on every edge. -/
abbrev Asg : Type := (p : G.Edge) → Fin (G.d p.1.1 p.1.2)

/-- The value of `x` on the pair `(a, b)` with `a < b < N` (`0` otherwise). -/
def val (x : G.Asg) (a b : ℕ) : ℕ :=
  if h : a < b ∧ b < G.N then
    (x ⟨(⟨a, lt_trans h.1 h.2⟩, ⟨b, h.2⟩), Fin.mk_lt_mk.2 h.1⟩).val
  else 0

/-- What vertex `a` sees: the value of the edge `{a, b}` (`0` for `b = a` or `b ≥ N`). -/
def sym (x : G.Asg) (a : ℕ) : ℕ → ℕ := fun b => G.val x (min a b) (max a b)

/-- The partition function `Σ_x Π_a F a (x at a)`. -/
def Z [CommRing R] : R := ∑ x : G.Asg, ∏ a : Fin G.N, G.F a (G.sym x a)

/-- `G` as a Part A graph instance on `Fin N` with domains `Fin (d (min) (max))`, whose oracles
are the pairs `(a, w)`; answer them by `fun o => G.F o.1 o.2`. -/
def toGI : GI (ℕ × (ℕ → ℕ)) where
  ι := Fin G.N
  D e := Fin (toSym2 G.N G.d e)
  F a z := OVal.ev (a.1, fun b =>
    if h : b < G.N then
      (if h' : (⟨b, h⟩ : Fin G.N) ≠ a then (z ⟨⟨b, h⟩, h'⟩).val else 0)
    else 0)

end CG

/-! ### Merging -/

/-- The pairs `a < b < N` whose ends are mapped by `μ` to `{A, B}`, in lexicographic order. -/
def edgesOver (N : ℕ) (μ : ℕ → ℕ) (A B : ℕ) : List (ℕ × ℕ) :=
  (pairs N).filter fun e => decide ((μ e.1 = A ∧ μ e.2 = B) ∨ (μ e.1 = B ∧ μ e.2 = A))

namespace CG

variable {R : Type} (G : CG R)

/-- The product of the sizes of the edges over `{A, B}`. -/
def cdProd (μ : ℕ → ℕ) (A B : ℕ) : ℕ :=
  ((edgesOver G.N μ A B).map fun e => G.d e.1 e.2).prod

/-- The value of the edge `e` read from the mixed-radix `code` of the edge list `l`. -/
def edgeDigit (l : List (ℕ × ℕ)) (code : ℕ) (e : ℕ × ℕ) : ℕ :=
  mrDigit (l.map fun e => G.d e.1 e.2) code (l.idxOf e)

/-- The mixed-radix code of the values of `x` on the edge list `l`. -/
def edgeCode (l : List (ℕ × ℕ)) (x : G.Asg) : ℕ :=
  mrEncode (l.map fun e => G.d e.1 e.2) (l.map fun e => G.val x e.1 e.2)

/-- The code of the restriction of `x` to the edges over `{A, B}`. -/
def cmergeCode (μ : ℕ → ℕ) (A B : ℕ) (x : G.Asg) : ℕ := G.edgeCode (edgesOver G.N μ A B) x

/-- What vertex `a` of class `A` sees, given the codes `z B` of the class pairs `{A, B}` and the
code `y` of the inner edges of `A`. -/
def mview (μ : ℕ → ℕ) (A : ℕ) (z : ℕ → ℕ) (y : ℕ) (a : ℕ) : ℕ → ℕ := fun b =>
  if b < G.N ∧ b ≠ a then
    (if μ b = A then G.edgeDigit (edgesOver G.N μ A A) y (min a b, max a b)
     else G.edgeDigit (edgesOver G.N μ A (μ b)) (z (μ b)) (min a b, max a b))
  else 0

end CG

/-- Merging `G` along `μ` into `N'` classes (meaningful when `μ` maps `[0, G.N)` into
`[0, N')`). -/
def cmerge {R : Type} [CommRing R] (G : CG R) (N' : ℕ) (μ : ℕ → ℕ) : CG R where
  N := N'
  d A B := G.cdProd μ A B
  F A z := ∑ y ∈ Finset.range (G.cdProd μ A A),
    ∏ a ∈ (Finset.range G.N).filter (fun a => μ a = A), G.F a (G.mview μ A z y a)

/-! ### Grouping candidates and their integer score (`alg-design.md` §1.4 -/

/-- The `k`-th candidate grouping of `N` vertices into `K` classes: the base-`K` digits of `k`
(`k < K ^ N`; vertex `a` goes to digit `a`). -/
def groupMap (N K k : ℕ) : ℕ → ℕ := fun a => mrDigit (List.replicate N K) k a

/-- The product of the sizes `d (min a b) (max a b)` over the **ordered** pairs `a ≠ b < N` with
`π a = A` and `π b = A'` (for `A = A'` every inner edge counts twice). -/
def classPairProd (N : ℕ) (d : ℕ → ℕ → ℕ) (π : ℕ → ℕ) (A A' : ℕ) : ℕ :=
  ((List.range N).flatMap fun a => (List.range N).filterMap fun b =>
    if a ≠ b ∧ π a = A ∧ π b = A' then some (d (min a b) (max a b)) else none).prod

/-- The score of a grouping: the maximum of `classPairProd` over all ordered class pairs
`A, A' < K`, **including the diagonal pairs** `A = A'`. -/
def groupScore (N : ℕ) (d : ℕ → ℕ → ℕ) (K : ℕ) (π : ℕ → ℕ) : ℕ :=
  ((List.range K).flatMap fun A => (List.range K).map fun A' => classPairProd N d π A A').foldl
    max 0

/-! ### Normal forms -/

/-- The normal form `nfGI K (toSym2 K dN)` with oracle answers `env`, as a concrete instance.
A view `w` out of range gives `0`. -/
def nfCG {R : Type} [CommRing R] (K : ℕ) (dN : ℕ → ℕ → ℕ) (env : NFO K (toSym2 K dN) → R) :
    CG R where
  N := K
  d := dN
  F a w :=
    if h : a < K then
      if hw : ∀ b : {b : Fin K // b ≠ ⟨a, h⟩}, w b.1 < toSym2 K dN s(⟨a, h⟩, b.1) then
        env ⟨⟨a, h⟩, fun b => ⟨w b.1, hw b⟩⟩
      else 0
    else 0

/-- Normal-form oracle answers from a `CG`-style function `envF` (the view is passed as natural
numbers, `0` at `a` itself and out of range). -/
def nfEnvOf {R : Type} (K : ℕ) (dN : ℕ → ℕ → ℕ) (envF : ℕ → (ℕ → ℕ) → R) :
    NFO K (toSym2 K dN) → R := fun o =>
  envF o.1 fun b =>
    if h : b < K then
      (if h' : (⟨b, h⟩ : Fin K) ≠ o.1 then (o.2 ⟨⟨b, h⟩, h'⟩).val else 0)
    else 0

/-! ### Rectangles and the expanded instance -/

/-- The rectangles `((i, i'), (j, j'))`, `i < i' < g`, `j < j' < g`, in lexicographic order. -/
def rects (g : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (pairs g).flatMap fun p => (pairs g).map fun p' => (p, p')

/-- The number of rectangles. -/
def nRect (g : ℕ) : ℕ := (rects g).length

/-- The rectangle with index `q` (`((0,0),(0,0))` out of range). -/
def rectAt (g q : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) := (rects g).getD q ((0, 0), (0, 0))

/-- The index of a Part A rectangle in `rects g`. -/
def rectIdx {g : ℕ} (q : Grid.Rect g) : ℕ :=
  (rects g).idxOf ((q.i.val, q.i'.val), (q.j.val, q.j'.val))

/-- Part A's grid domain sizes (`Sym2 (Grid.Cell g) → ℕ`) read from `dN` through
`finProdFinEquiv`, as in `Z_grid_eq_ZNF`. -/
abbrev gridD (g : ℕ) (dN : ℕ → ℕ → ℕ) : Sym2 (Grid.Cell g) → ℕ :=
  fun E => toSym2 (g * g) dN (E.map finProdFinEquiv)

/-- The number of the cell `(r, c)`: `c + g * r` (as `finProdFinEquiv`). -/
def cellN (g r c : ℕ) : ℕ := c + g * r

/-- Corner `k` of the rectangle with index `q`: `(i,j), (i,j'), (i',j), (i',j')` for
`k = 0, 1, 2, 3`. -/
def cornerN (g q k : ℕ) : ℕ :=
  match k with
  | 0 => cellN g (rectAt g q).1.1 (rectAt g q).2.1
  | 1 => cellN g (rectAt g q).1.1 (rectAt g q).2.2
  | 2 => cellN g (rectAt g q).1.2 (rectAt g q).2.1
  | _ => cellN g (rectAt g q).1.2 (rectAt g q).2.2

/-- Two distinct cells in the same row or column. -/
def alignedN (g a b : ℕ) : Prop := a ≠ b ∧ (a / g = b / g ∨ a % g = b % g)

instance (g a b : ℕ) : Decidable (alignedN g a b) := by unfold alignedN; infer_instance

/-- The index of the rectangle of which the cells `a`, `b` are a diagonal. -/
def rectOfN (g a b : ℕ) : ℕ :=
  (rects g).idxOf ((min (a / g) (b / g), max (a / g) (b / g)), (min (a % g) (b % g), max (a % g) (b % g)))

/-- The corner index of the cell `a` in the rectangle with index `q`. -/
def cornerIdxN (g q a : ℕ) : ℕ :=
  if a / g = (rectAt g q).1.1 then (if a % g = (rectAt g q).2.1 then 0 else 1)
  else (if a % g = (rectAt g q).2.1 then 2 else 3)

/-- `lk o` and `rk o` of Part A, as natural numbers. -/
def lkN (o : Bool) : ℕ := if o then 1 else 2
def rkN (o : Bool) : ℕ := if o then 2 else 1

/-- The domain size of the grid edge between cells `a`, `b`. -/
def dcN (dN : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ := dN (min a b) (max a b)

/-- `d1` and `d2` of the rectangle with index `q`. -/
def d1N (g : ℕ) (dN : ℕ → ℕ → ℕ) (q : ℕ) : ℕ := dcN dN (cornerN g q 0) (cornerN g q 3)
def d2N (g : ℕ) (dN : ℕ → ℕ → ℕ) (q : ℕ) : ℕ := dcN dN (cornerN g q 1) (cornerN g q 2)

/-- Domain size of the edge between cell `a` and the left (`cellLN`) or right (`cellRN`)
constraint of the rectangle with index `q`. -/
def cellLN (g : ℕ) (dN : ℕ → ℕ → ℕ) (o : Bool) (q a : ℕ) : ℕ :=
  if a = cornerN g q 0 then d1N g dN q else if a = cornerN g q (lkN o) then d2N g dN q else 1
def cellRN (g : ℕ) (dN : ℕ → ℕ → ℕ) (o : Bool) (q a : ℕ) : ℕ :=
  if a = cornerN g q 3 then d1N g dN q else if a = cornerN g q (rkN o) then d2N g dN q else 1

/-- Domain sizes of the expanded instance on the numbered vertices (Part A's `xsz`). -/
def xszN (g : ℕ) (dN : ℕ → ℕ → ℕ) (o : Bool) (r : ℕ → ℕ) (u v : ℕ) : ℕ :=
  if u < g * g then
    if v < g * g then (if alignedN g u v then dcN dN u v else 1)
    else if v < g * g + nRect g then cellLN g dN o (v - g * g) u
    else cellRN g dN o (v - g * g - nRect g) u
  else if u < g * g + nRect g then
    if v < g * g then cellLN g dN o (u - g * g) v
    else if v < g * g + nRect g then 1
    else (if u - g * g = v - g * g - nRect g then r (u - g * g) else 1)
  else
    if v < g * g then cellRN g dN o (u - g * g - nRect g) v
    else if v < g * g + nRect g then (if v - g * g = u - g * g - nRect g then r (v - g * g) else 1)
    else 1

/-- The function of cell `a` of the expanded instance (Part A's `Fcell`): the outer function
`envF a`, fed with the aligned edges and with the copies held by the left or right constraint of
the rectangle of each diagonal. -/
def FcellN {R : Type} (g : ℕ) (dN : ℕ → ℕ → ℕ) (o : Bool) (envF : ℕ → (ℕ → ℕ) → R) (a : ℕ)
    (w : ℕ → ℕ) : R :=
  envF a fun b =>
    if b < g * g ∧ b ≠ a then
      (if alignedN g a b then w b
       else if cornerIdxN g (rectOfN g a b) a = 0 ∨ cornerIdxN g (rectOfN g a b) a = lkN o then
         w (g * g + rectOfN g a b)
       else w (g * g + nRect g + rectOfN g a b)) % dcN dN a b
    else 0

/-- The expanded instance of Part A's `expGI`, with numbered vertices. -/
def CG_exp {R : Type} [CommRing R] (g : ℕ) (dN : ℕ → ℕ → ℕ) (o : Bool) (r : ℕ → ℕ)
    (Lf Rf : ℕ → ℕ → ℕ → ℕ → ℤ) (envF : ℕ → (ℕ → ℕ) → R) : CG R where
  N := g * g + 2 * nRect g
  d := xszN g dN o r
  F u w :=
    if u < g * g then FcellN g dN o envF u w
    else if u < g * g + nRect g then
      ((Lf (u - g * g) (w (cornerN g (u - g * g) 0)) (w (cornerN g (u - g * g) (lkN o)))
        (w (g * g + nRect g + (u - g * g))) : ℤ) : R)
    else
      ((Rf (u - g * g - nRect g) (w (cornerN g (u - g * g - nRect g) (rkN o)))
        (w (cornerN g (u - g * g - nRect g) 3)) (w (g * g + (u - g * g - nRect g))) : ℤ) : R)

/-- Part A's `rowMap o` on the numbered vertices of `CG_exp`. -/
def rowMapN (g : ℕ) (o : Bool) (u : ℕ) : ℕ :=
  if u < g * g then (if o then u / g else u % g)
  else if u < g * g + nRect g then
    (if o then (rectAt g (u - g * g)).1.1 else (rectAt g (u - g * g)).2.1)
  else
    (if o then (rectAt g (u - g * g - nRect g)).1.2 else (rectAt g (u - g * g - nRect g)).2.2)

/-- Merge rows (`true`) if at least half of the rectangles carry `T_row` (`σ q = true`). -/
def orientN (g : ℕ) (σ : ℕ → Bool) : Bool :=
  decide (nRect g ≤ 2 * ((List.range (nRect g)).filter σ).length)

/-- The rank of the decomposition of the piece of rectangle `q` across the cut `o`. -/
def rnkN (g : ℕ) (dN : ℕ → ℕ → ℕ) (lam : ℕ) (σ : ℕ → Bool) (o : Bool) (q : ℕ) : ℕ :=
  if σ q = o then (if o then cntRow lam else cntCol lam) else d1N g dN q * d2N g dN q

/-- The left functions: `τ_ω` (`τ'_ω`) with `ω` unranked from `ℓ` where the piece matches the
cut, and the indicator that `ℓ` encodes the left pair otherwise. -/
def LfN (g : ℕ) (dN : ℕ → ℕ → ℕ) (lam : ℕ) (σ : ℕ → Bool) (o : Bool) :
    ℕ → ℕ → ℕ → ℕ → ℤ := fun q a b ℓ =>
  if σ q = o then
    (if o then tauRowN lam (unrankRow lam ℓ) a b else tauColN lam (unrankCol lam ℓ) a b)
  else (if ℓ = a * d2N g dN q + b then 1 else 0)

/-- The right functions: `β_ω` (`β'_ω`) where the piece matches the cut, and the piece at the
left pair encoded by `ℓ` otherwise. -/
def RfN (g : ℕ) (dN : ℕ → ℕ → ℕ) (lam : ℕ) (σ : ℕ → Bool) (o : Bool) :
    ℕ → ℕ → ℕ → ℕ → ℤ := fun q a b ℓ =>
  if σ q = o then
    (if o then betaRowN lam (unrankRow lam ℓ) a b else betaColN lam (unrankCol lam ℓ) a b)
  else
    (if o then TcolN lam (ℓ / d2N g dN q) (ℓ % d2N g dN q) a b
     else TrowN lam (ℓ / d2N g dN q) a (ℓ % d2N g dN q) b)

/-- The base instance of an amplification frame for the piece choice `σ`: `CG_exp` with the cut
`orientN g σ` and the computable decomposition. -/
def ampBase {R : Type} [CommRing R] (g : ℕ) (dN : ℕ → ℕ → ℕ) (lam : ℕ) (σ : ℕ → Bool)
    (envF : ℕ → (ℕ → ℕ) → R) : CG R :=
  CG_exp g dN (orientN g σ) (rnkN g dN lam σ (orientN g σ)) (LfN g dN lam σ (orientN g σ))
    (RfN g dN lam σ (orientN g σ)) envF

/-- A two-merge frame: merge `B` along `μ` into `g` lines or blocks, then along `π` into `K`
classes. -/
def twoMerge {R : Type} [CommRing R] (B : CG R) (g : ℕ) (μ : ℕ → ℕ) (K : ℕ) (π : ℕ → ℕ) : CG R :=
  cmerge (cmerge B g μ) K π

/-! ### Read-twice instances of Boolean shapes -/

/-- Well-formed scopes: no repeated variable, and every variable `< n`. -/
def ScopesOK (n : ℕ) (sc : List (List ℕ)) : Prop :=
  ∀ c < sc.length, (sc.getD c []).Nodup ∧ ∀ x ∈ sc.getD c [], x < n

/-- The scope of constraint `c` (empty out of range). -/
def scopeL (sc : List (List ℕ)) (c : ℕ) : List ℕ := sc.getD c []

/-- For `c < c'`: the variables of the scope of `c` that are in the scope of `c'` and of no
constraint strictly between (in the order of the scope of `c`). -/
def linked (sc : List (List ℕ)) (c c' : ℕ) : List ℕ :=
  (scopeL sc c).filter fun x =>
    decide (x ∈ scopeL sc c' ∧ ∀ c'' < c', c < c'' → x ∉ scopeL sc c'')

/-- `linked` on an unordered pair. -/
def linkedN (sc : List (List ℕ)) (a b : ℕ) : List ℕ := linked sc (min a b) (max a b)

/-- The assignment `y` (bits over the scope of `c`, in list order) agrees with every copy seen
by `c` (bit `i` of `w b` is the copy of the `i`-th variable of `linkedN sc c b`). -/
def rtAgree (sc : List (List ℕ)) (c : ℕ) (w : ℕ → ℕ) (y : ℕ) : Prop :=
  ∀ b < sc.length, b ≠ c → ∀ i < (linkedN sc c b).length,
    (w b).testBit i = y.testBit ((scopeL sc c).idxOf ((linkedN sc c b).getD i 0))

instance (sc : List (List ℕ)) (c : ℕ) (w : ℕ → ℕ) (y : ℕ) : Decidable (rtAgree sc c w y) := by
  unfold rtAgree; infer_instance

/-- The read-twice instance of the Boolean shape with scopes `sc` and constraint values `f`. -/
def CG_rt {R : Type} [CommRing R] (sc : List (List ℕ)) (f : ℕ → ℕ → R) : CG R where
  N := sc.length
  d a b := 2 ^ (linkedN sc a b).length
  F c w := ∑ y ∈ Finset.range (2 ^ (scopeL sc c).length), if rtAgree sc c w y then f c y else 0

/-- The Boolean Part A shape with `n` variables and scopes `sc`. -/
def shapeOf (n : ℕ) (sc : List (List ℕ)) : RingCSPSpec.Shape where
  n := n
  m := sc.length
  dom := fun _ => 2
  dom_pos := fun _ => by norm_num
  scope c := ((scopeL sc c.1).filterMap fun x => if h : x < n then some ⟨x, h⟩ else none).toFinset

/-- The oracle answers of `shapeOf n sc` given by `f`: the assignment of the scope is read as the
number whose bit `i` is the value of the `i`-th variable of the scope. -/
def rtEnvOf {R : Type} (n : ℕ) (sc : List (List ℕ)) (f : ℕ → ℕ → R) :
    SOracle (shapeOf n sc) → R := fun o =>
  f o.1 (∑ i ∈ Finset.range (scopeL sc o.1).length,
    (if h : (scopeL sc o.1).getD i 0 < n then
      (if h' : (⟨(scopeL sc o.1).getD i 0, h⟩ : Fin (shapeOf n sc).n) ∈ (shapeOf n sc).scope o.1 then
        (o.2 ⟨_, h'⟩).val else 0)
     else 0) * 2 ^ i)

/-- The total length of the scopes before constraint `c`. -/
def prefixLen (sc : List (List ℕ)) (c : ℕ) : ℕ := ((sc.take c).map List.length).sum

/-- The total length of the scopes. -/
def totalLen (sc : List (List ℕ)) : ℕ := (sc.map List.length).sum

/-- The block of constraint `c`: `min (g-1) ⌊g · prefixLen c / totalLen⌋`. -/
def blockNat (g : ℕ) (sc : List (List ℕ)) (c : ℕ) : ℕ :=
  min (g - 1) (g * prefixLen sc c / totalLen sc)

end RingCSP.Alg
