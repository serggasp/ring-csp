module

public import RingCSP.Alg.NodeDefs
public import RingCSP.Unif.UDefs
public import RingCSP.Unif.ShapeDefs
public import RingCSP.Unif.PcCDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Alg

/-! ### The read-twice instance of a Ring CSP shape -/

/-- The edge size of `{a, b}`: the product of the domains of `linkedN sd.sc a b`. -/
def edgeS (sd : SData) (a b : ℕ) : ℕ := ((linkedN sd.sc a b).map sd.d).prod

/-- The values of the scope of `c` (in increasing variable order) of the mixed-radix code `y`. -/
def digitsS (sd : SData) (c y : ℕ) : List ℕ :=
  (List.range (sd.scope c).length).map fun i => mrDigit ((sd.scope c).map sd.d) y i

/-- The scope assignment `y` of `c` agrees with every copy `w b` (mixed radix over the domains
of `linkedN sd.sc c b`). -/
def agreeS (sd : SData) (c : ℕ) (w : ℕ → ℕ) (y : ℕ) : Bool :=
  (List.range sd.sc.length).all fun b => b == c ||
    (List.range (linkedN sd.sc c b).length).all fun i =>
      mrDigit ((linkedN sd.sc c b).map sd.d) (w b) i ==
        mrDigit ((sd.scope c).map sd.d) y ((sd.scope c).idxOf ((linkedN sd.sc c b).getD i 0))

/-- The read-twice concrete instance of the shape data `sd`, oracle answered by `env`. -/
def CG_rtS {R : Type} [CommRing R] (sd : SData) (env : UO → R) : CG R where
  N := sd.sc.length
  d := edgeS sd
  F c w := ∑ y ∈ Finset.range (cProd sd c), if agreeS sd c w y then env (c, digitsS sd c y) else 0

/-- `∏_{c' < c} cProd c'` (`= 2^{prefixW c}`). -/
def Dpre (sd : SData) (c : ℕ) : ℕ := ((List.range c).map (cProd sd)).prod

/-- The block of constraint `c`: `min (g-1) ⌊g · prefixW c / L⌋`, i.e. the largest `k ≤ g-1`
with `Dtot^k ≤ Dpre^g` (`0` if `Dtot ≤ 1`). Equal to Part A's `RT.blockOf`. -/
def blockS (g : ℕ) (sd : SData) (c : ℕ) : ℕ :=
  if Dtot sd ≤ 1 then 0
  else min (g - 1) (((List.range (g + 1)).filter fun k => Dtot sd ^ k ≤ Dpre sd c ^ g).length - 1)

/-! ### The amplification frame's decomposition (Part A's `Grid.oS`, `rS`, `LfS`, `RfS`) -/

/-- The piece of rectangle `q`: digit `q` of `s` in base `tab.N`. -/
def iotaU (tab : PTab) (g s q : ℕ) : ℕ := groupMap (nRect g) tab.N s q

/-- Merge rows iff `∑_q cr(ι q) ≤ ∑_q cc(ι q)`. -/
def oU (tab : PTab) (g s : ℕ) : Bool :=
  decide (((List.range (nRect g)).map fun q => tab.crf (iotaU tab g s q)).sum ≤
    ((List.range (nRect g)).map fun q => tab.ccf (iotaU tab g s q)).sum)

/-- The number of bits of the factorization of `q` along `oU`. -/
def cU (tab : PTab) (g s q : ℕ) : ℕ :=
  if oU tab g s then tab.crf (iotaU tab g s q) else tab.ccf (iotaU tab g s q)

/-- The rank used for `q`. -/
def rU (T : List (List ℕ)) (tab : PTab) (g s q : ℕ) : ℕ :=
  if cU tab g s q ≤ 2 * tab.lam then 2 ^ cU tab g s q else d1N g (tbl T) q * d2N g (tbl T) q

/-- The left functions. -/
def LfU (T : List (List ℕ)) (tab : PTab) (g s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℤ := fun q a b ℓ =>
  if cU tab g s q ≤ 2 * tab.lam then
    (if oU tab g s then tab.frf (iotaU tab g s q) a b ℓ else tab.fcf (iotaU tab g s q) a b ℓ)
  else (if ℓ = a * d2N g (tbl T) q + b then 1 else 0)

/-- The right functions. -/
def RfU (T : List (List ℕ)) (tab : PTab) (g s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℤ := fun q a b ℓ =>
  if cU tab g s q ≤ 2 * tab.lam then
    (if oU tab g s then tab.hrf (iotaU tab g s q) a b ℓ else tab.hcf (iotaU tab g s q) a b ℓ)
  else if ℓ < d1N g (tbl T) q * d2N g (tbl T) q then
    (if oU tab g s then tab.Af (iotaU tab g s q) (ℓ / d2N g (tbl T) q) (ℓ % d2N g (tbl T) q) a b
     else tab.Af (iotaU tab g s q) (ℓ / d2N g (tbl T) q) a (ℓ % d2N g (tbl T) q) b)
  else 0

/-- The base instance of an amplification frame (grid `g`, outer sizes `T`, piece code `s`). -/
def ampBaseU {R : Type} [CommRing R] (T : List (List ℕ)) (tab : PTab) (g s : ℕ)
    (envF : ℕ → (ℕ → ℕ) → R) : CG R :=
  CG_exp g (tbl T) (oU tab g s) (rU T tab g s) (LfU T tab g s) (RfU T tab g s) envF

/-! ### Frames -/

/-- A two-merge frame (see the header). -/
inductive UFrame
  | gen (sd : SData) (K : ℕ) (pi : List ℕ)
  | amp (T : List (List ℕ)) (s : ℕ) (tab : PTab) (K : ℕ) (pi : List ℕ)
  deriving DecidableEq, Inhabited, Repr

/-- A context: frames, innermost first. -/
abbrev UCtx : Type := List UFrame

namespace UFrame

/-- The number of classes. -/
def K : UFrame → ℕ
  | gen _ K _ => K
  | amp _ _ _ K _ => K

/-- The class map, one entry per line. -/
def pi : UFrame → List ℕ
  | gen _ _ pi => pi
  | amp _ _ _ _ pi => pi

/-- The number of lines (blocks). -/
def g (fr : UFrame) : ℕ := fr.pi.length

/-- The class map as a function. -/
def piF (fr : UFrame) : ℕ → ℕ := getL fr.pi

/-- The number of base vertices. -/
def bN : UFrame → ℕ
  | gen sd _ _ => sd.sc.length
  | amp _ _ _ _ pi => pi.length * pi.length + 2 * nRect pi.length

/-- The base edge sizes. -/
def bD : UFrame → ℕ → ℕ → ℕ
  | gen sd _ _ => edgeS sd
  | amp T s tab _ pi => xszN pi.length (tbl T) (oU tab pi.length s) (rU T tab pi.length s)

/-- The line map. -/
def mu : UFrame → ℕ → ℕ
  | gen sd _ pi => blockS pi.length sd
  | amp _ s tab _ pi => rowMapN pi.length (oU tab pi.length s)

/-- The base shape. -/
def baseShape (fr : UFrame) : CG Unit := shapeCG fr.bN fr.bD

/-- The line-level edge sizes. -/
def lineD (fr : UFrame) : ℕ → ℕ → ℕ := fr.baseShape.cdProd fr.mu

/-- The line shape. -/
def lineShape (fr : UFrame) : CG Unit := shapeCG fr.g fr.lineD

/-- The class-level edge sizes. -/
def d (fr : UFrame) : ℕ → ℕ → ℕ := fr.lineShape.cdProd fr.piF

/-- The class shape. -/
def shape (fr : UFrame) : CG Unit := shapeCG fr.K fr.d

/-- The score of the grouping (Part B's `groupScore`). -/
def score (fr : UFrame) : ℕ := groupScore fr.g fr.lineD fr.K fr.piF

end UFrame

/-! ### Levels -/

/-- The level list `[(K̂_j, ĝ_j), …, (K̂_0, ĝ_0)]`. -/
def ksU (x0 j : ℕ) : List (ℕ × ℕ) :=
  (List.range (j + 1)).reverse.map fun i => (Khat x0 i, ghat x0 i)

/-- The root is well formed: a first level with at least one class. -/
def rootOKU : List (ℕ × ℕ) → Bool
  | (K, _) :: _ => decide (1 ≤ K)
  | [] => false

/-- The `k`-th grouping candidate of the general level (`g = K^6` blocks, `K` classes). -/
def genFrameU (sd : SData) (K k : ℕ) : UFrame :=
  .gen sd K (listOf (K ^ 6) (groupMap (K ^ 6) K k))

/-- A `znf` node with head frame `fr` is amplified when the next level `(K', g')` has `K' ≥ 1`,
`g' ≥ 1`, `fr.K = g'²` and all edge sizes of `fr` are positive; otherwise brute force. -/
def ampOKU (ks : List (ℕ × ℕ)) (fr : UFrame) : Bool :=
  match ks with
  | (K', g') :: _ =>
    decide (1 ≤ K') && decide (1 ≤ g') && decide (fr.K = g' * g') &&
      (pairs fr.K).all fun e => decide (0 < fr.d e.1 e.2)
  | [] => false

/-- A `sigma` node is well formed. -/
def sigOKU (ks : List (ℕ × ℕ)) (ctx : UCtx) : Bool :=
  match ks, ctx with
  | (K', _) :: _, _ :: _ => decide (1 ≤ K')
  | _, _ => false

/-- The `K × K` table of `d` with the diagonal replaced by `1` (the diagonal of a class table
is never read by an amplification frame). -/
def offTable (K : ℕ) (d : ℕ → ℕ → ℕ) : List (List ℕ) :=
  (List.range K).map fun a => (List.range K).map fun b => if a = b then 1 else d a b

/-- The width `λ` of the amplification below `fr`: `max 1 ⌈log₂⌉` of the largest off-diagonal
class-pair size (as Part A's `AchievableS`, which bounds only `d E` for `¬ E.IsDiag`). -/
def lamFr (fr : UFrame) : ℕ := lamOf (offTable fr.K fr.d)

/-- The amplification frame of the piece code `s` and the `k`-th grouping candidate below `fr`. -/
def ampFrame (ks : List (ℕ × ℕ)) (tab : PTab) (s : ℕ) (fr : UFrame) (k : ℕ) : UFrame :=
  .amp (tableOf fr.K fr.d) s tab (ks.headD (0, 0)).1
    (listOf (ks.headD (0, 0)).2 (groupMap (ks.headD (0, 0)).2 (ks.headD (0, 0)).1 k))

/-! ### Nodes -/

/-- The nodes of the uniform tree (see the header). -/
inductive UNode
  | cst (v : ℤ)
  | ev (q : UO)
  | bfAll (sd : SData)
  | bfAsg (sd : SData) (φ : ℕ)
  | root (ks : List (ℕ × ℕ)) (sd : SData)
  | znf (ks : List (ℕ × ℕ)) (ctx : UCtx)
  | ampSum (ks : List (ℕ × ℕ)) (tab : PTab) (ctx : UCtx)
  | sigma (ks : List (ℕ × ℕ)) (tab : PTab) (s : ℕ) (ctx : UCtx)
  | bfProd (y : ℕ) (ctx : UCtx)
  | classSum (fr : UFrame) (ctx : UCtx) (A : ℕ) (z : List ℕ)
  | classProd (fr : UFrame) (ctx : UCtx) (A : ℕ) (z : List ℕ) (y : ℕ)
  | lineSum (fr : UFrame) (ctx : UCtx) (a : ℕ) (w : List ℕ)
  | lineProd (fr : UFrame) (ctx : UCtx) (a : ℕ) (w : List ℕ) (y : ℕ)
  | rtSumS (sd : SData) (c : ℕ) (w : List ℕ)
  deriving DecidableEq, Inhabited, Repr

namespace UNode

/-- The value of variable `x` in the brute-force assignment code `φ`. -/
def bfVal (sd : SData) (φ x : ℕ) : ℕ := mrDigit sd.dom φ x

/-- The query of constraint `c` under the brute-force assignment `φ`. -/
def bfQuery (sd : SData) (φ c : ℕ) : UO := (c, (sd.scope c).map (bfVal sd φ))

/-- The function of class `A` of the head frame of `ctx` at the view `z` (`cst 0` for the
empty context). -/
def oracleNode : UCtx → ℕ → List ℕ → UNode
  | [], _, _ => cst 0
  | fr :: ctx, A, z => classSum fr ctx A z

/-- The value of the left constraint `q` of an amplification frame at the view `w`. -/
def ampLU (T : List (List ℕ)) (tab : PTab) (s g q : ℕ) (w : ℕ → ℕ) : ℤ :=
  LfU T tab g s q (w (cornerN g q 0)) (w (cornerN g q (lkN (oU tab g s))))
    (w (g * g + nRect g + q))

/-- The value of the right constraint `q` of an amplification frame at the view `w`. -/
def ampRU (T : List (List ℕ)) (tab : PTab) (s g q : ℕ) (w : ℕ → ℕ) : ℤ :=
  RfU T tab g s q (w (cornerN g q (rkN (oU tab g s)))) (w (cornerN g q 3)) (w (g * g + q))

/-- The node of base vertex `v` of the frame `fr` (context `ctx` below) at the view `w`. -/
def vertexNode (fr : UFrame) (ctx : UCtx) (v : ℕ) (w : List ℕ) : UNode :=
  match fr with
  | .gen sd _ _ => rtSumS sd v w
  | .amp T s tab _ pi =>
    if v < pi.length * pi.length then
      oracleNode ctx v (listOf (pi.length * pi.length)
        (cellViewN pi.length (tbl T) (oU tab pi.length s) v (getL w)))
    else if v < pi.length * pi.length + nRect pi.length then
      cst (ampLU T tab s pi.length (v - pi.length * pi.length) (getL w))
    else
      cst (ampRU T tab s pi.length (v - pi.length * pi.length - nRect pi.length) (getL w))

/-- The kind of a node. -/
def kind : UNode → UKind
  | cst _ => .const
  | ev _ => .eval
  | bfAll _ => .sum
  | bfAsg _ _ => .prod
  | root ks _ => if rootOKU ks then .choose else .const
  | znf _ [] => .const
  | znf _ (_ :: _) => .sum
  | ampSum _ _ [] => .const
  | ampSum _ _ (_ :: _) => .sum
  | sigma ks _ _ ctx => if sigOKU ks ctx then .choose else .const
  | bfProd _ [] => .const
  | bfProd _ (_ :: _) => .prod
  | classSum .. => .sum
  | classProd .. => .prod
  | lineSum .. => .sum
  | lineProd .. => .prod
  | rtSumS .. => .sum

/-- The number of children. -/
def arity : UNode → ℕ
  | bfAll sd => sd.dom.prod
  | bfAsg sd _ => sd.sc.length
  | root ks _ => (ks.headD (0, 0)).1 ^ ((ks.headD (0, 0)).1 ^ 6)
  | znf _ [] => 0
  | znf ks (fr :: _) => if ampOKU ks fr then 1 else fr.shape.cdProd (fun _ => 0) 0 0
  | ampSum _ _ [] => 0
  | ampSum ks tab (_ :: _) => tab.N ^ nRect (ks.headD (0, 0)).2
  | sigma ks _ _ _ => (ks.headD (0, 0)).1 ^ (ks.headD (0, 0)).2
  | bfProd _ [] => 0
  | bfProd _ (fr :: _) => fr.K
  | classSum fr _ A _ => fr.d A A
  | classProd fr _ A _ _ => (members fr.g fr.piF A).length
  | lineSum fr _ a _ => fr.lineD a a
  | lineProd fr _ a _ _ => (members fr.bN fr.mu a).length
  | rtSumS sd c _ => cProd sd c
  | _ => 0

/-- The `k`-th child (`c1`: the modulus exponent of the pieces tables). -/
def child (c1 : ℕ) : UNode → ℕ → UNode
  | bfAll sd, k => bfAsg sd k
  | bfAsg sd φ, c => ev (bfQuery sd φ c)
  | root ks sd, k => znf ks.tail [genFrameU sd (ks.headD (0, 0)).1 k]
  | znf ks (fr :: ctx), k =>
    if ampOKU ks fr then ampSum ks (piecesTab c1 (lamFr fr)) (fr :: ctx) else bfProd k (fr :: ctx)
  | ampSum ks tab ctx, s => sigma ks tab s ctx
  | sigma ks tab s (fr :: ctx), k => znf ks.tail (ampFrame ks tab s fr k :: fr :: ctx)
  | bfProd y (fr :: ctx), a =>
    oracleNode (fr :: ctx) a (listOf fr.K (fr.shape.mview (fun _ => 0) 0 (fun _ => 0) y a))
  | classSum fr ctx A z, y => classProd fr ctx A z y
  | classProd fr ctx A z y, i =>
    lineSum fr ctx ((members fr.g fr.piF A).getD i 0)
      (listOf fr.g (fr.lineShape.mview fr.piF A (getL z) y ((members fr.g fr.piF A).getD i 0)))
  | lineSum fr ctx a w, y => lineProd fr ctx a w y
  | lineProd fr ctx a w y, i =>
    vertexNode fr ctx ((members fr.bN fr.mu a).getD i 0)
      (listOf fr.bN (fr.baseShape.mview fr.mu a (getL w) y ((members fr.bN fr.mu a).getD i 0)))
  | rtSumS sd c w, y => if agreeS sd c (getL w) y then ev (c, digitsS sd c y) else cst 0
  | _, _ => cst 0

/-- The value of a `const` node (`0` for the malformed nodes of kind `const`). -/
def cval : UNode → ℤ
  | cst v => v
  | _ => 0

/-- The query of an `eval` node. -/
def evq : UNode → UO
  | ev q => q
  | _ => (0, [])

/-- The score of child `k` of a choose node: the score of its new frame. -/
def score : UNode → ℕ → ℕ
  | root ks sd, k => (genFrameU sd (ks.headD (0, 0)).1 k).score
  | sigma ks tab s (fr :: _), k => (ampFrame ks tab s fr k).score
  | _, _ => 0

/-- The explicit height. -/
def height : UNode → ℕ
  | cst _ => 0
  | ev _ => 0
  | bfAll _ => 2
  | bfAsg _ _ => 1
  | root ks _ => 8 * ks.length + 2
  | znf ks ctx => 8 * ks.length + 5 * ctx.length + 4
  | ampSum ks _ ctx => 8 * ks.length + 5 * ctx.length + 3
  | sigma ks _ _ ctx => 8 * ks.length + 5 * ctx.length + 2
  | bfProd _ ctx => 5 * ctx.length + 1
  | classSum _ ctx _ _ => 5 * ctx.length + 5
  | classProd _ ctx _ _ _ => 5 * ctx.length + 4
  | lineSum _ ctx _ _ => 5 * ctx.length + 3
  | lineProd _ ctx _ _ _ => 5 * ctx.length + 2
  | rtSumS .. => 1

end UNode

/-- The uniform tree, with modulus exponent `c1`. -/
def uTree (c1 : ℕ) : UTree UNode UO where
  kind := UNode.kind
  arity := UNode.arity
  child := UNode.child c1
  cval := UNode.cval
  ev := UNode.evq
  score := UNode.score
  height := UNode.height

/-- The root of the algorithm for the shape data `sd` (`x0`: the level constant). -/
def top (x0 : ℕ) (sd : SData) : UNode :=
  match jSel x0 sd with
  | none => .bfAll sd
  | some j => .root (ksU x0 j) sd

/-- The emitted program (fuel: the height). -/
def progU (c1 x0 : ℕ) (sd : SData) : List (OInstr UO) :=
  (uTree c1).emitF ((uTree c1).height (top x0 sd)) (top x0 sd) 0

end RingCSP.Unif
