module

public import RingCSP.UnifSeg.SegDefs

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

/-! ### Levels and tables -/

/-- A level `(K̂_i, ĝ_i, λ₀,i)`. -/
abbrev SLevel : Type := ℕ × ℕ × ℕ

/-- The level list `[(K̂_j, ĝ_j, λ₀,j), …, (K̂_0, ĝ_0, λ₀,0)]`. -/
def ksS (x0 j : ℕ) : List SLevel :=
  (List.range (j + 1)).reverse.map fun i => (Khat x0 i, ghat x0 i, lam0 x0 i)

/-- The classes of the head level. -/
def hK (ks : List SLevel) : ℕ := (ks.headD (0, 0, 0)).1

/-- The grid of the head level. -/
def hG (ks : List SLevel) : ℕ := (ks.headD (0, 0, 0)).2.1

/-- The segment length bound `λ₀` of the head level. -/
def hL0 (ks : List SLevel) : ℕ := (ks.headD (0, 0, 0)).2.2

/-- The pieces table at width `w`, guarded by the pad. -/
def tabG (c1 cp : ℕ) (pad : List Unit) (w : ℕ) : PTab :=
  if 2 ^ (cp * w) ≤ pad.length then piecesTab c1 w else default

/-- The segment tables of an amplification of width `λ` at a level with bound `λ₀`. -/
def stabOf (c1 cp : ℕ) (pad : List Unit) (lam l0 : ℕ) : STab :=
  ⟨lam, segLen lam l0, tabG c1 cp pad (segLen lam l0),
    tabG c1 cp pad (lam - (nSeg lam (segLen lam l0) - 1) * segLen lam l0)⟩

/-- The pad of the root of level `j`: `2^{cp·λ₀,j−1}` cells (`j - 1` truncated). -/
def padTop (x0 cp j : ℕ) : List Unit := List.replicate (2 ^ (cp * lam0 x0 (j - 1))) ()

/-! ### The amplification frame's decomposition -/

/-- The composite piece of rectangle `q`: digit `q` of `s` in base `NC`. -/
def iotaS (st : STab) (g s q : ℕ) : ℕ := groupMap (nRect g) st.NC s q

/-- `c^row` of rectangle `q`. -/
def crS (st : STab) (g s q : ℕ) : ℕ := st.crC (iotaS st g s q)

/-- `c^col` of rectangle `q`. -/
def ccS (st : STab) (g s q : ℕ) : ℕ := st.ccC (iotaS st g s q)

/-- Merge rows iff `∑_q crS ≤ ∑_q ccS`. -/
def oS' (st : STab) (g s : ℕ) : Bool :=
  decide (((List.range (nRect g)).map fun q => crS st g s q).sum ≤
    ((List.range (nRect g)).map fun q => ccS st g s q).sum)

/-- The number of label bits of rectangle `q` along `oS'`. -/
def cS' (st : STab) (g s q : ℕ) : ℕ := if oS' st g s then crS st g s q else ccS st g s q

/-- The rank of rectangle `q`: `2^{cS'}` if `cS' ≤ 2λ`, else `d1 · d2` (trivial labels). -/
def rS' (T : List (List ℕ)) (st : STab) (g s q : ℕ) : ℕ :=
  if cS' st g s q ≤ 2 * st.lam then 2 ^ cS' st g s q else d1N g (tbl T) q * d2N g (tbl T) q

/-- The left functions. -/
def LfS' (T : List (List ℕ)) (st : STab) (g s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℤ := fun q a b ℓ =>
  if cS' st g s q ≤ 2 * st.lam then
    (if oS' st g s then st.FrC (iotaS st g s q) a b ℓ else st.FcC (iotaS st g s q) a b ℓ)
  else (if ℓ = a * d2N g (tbl T) q + b then 1 else 0)

/-- The right functions. -/
def RfS' (T : List (List ℕ)) (st : STab) (g s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℤ := fun q a b ℓ =>
  if cS' st g s q ≤ 2 * st.lam then
    (if oS' st g s then st.HrC (iotaS st g s q) a b ℓ else st.HcC (iotaS st g s q) a b ℓ)
  else if ℓ < d1N g (tbl T) q * d2N g (tbl T) q then
    (if oS' st g s then
      st.AC (iotaS st g s q) (ℓ / d2N g (tbl T) q) (ℓ % d2N g (tbl T) q) a b
     else st.AC (iotaS st g s q) (ℓ / d2N g (tbl T) q) a (ℓ % d2N g (tbl T) q) b)
  else 0

/-- The base instance of an amplification frame. -/
def ampBaseS {R : Type} [CommRing R] (T : List (List ℕ)) (st : STab) (g s : ℕ)
    (envF : ℕ → (ℕ → ℕ) → R) : CG R :=
  CG_exp g (tbl T) (oS' st g s) (rS' T st g s) (LfS' T st g s) (RfS' T st g s) envF

/-! ### Frames -/

/-- A two-merge frame: as `UFrame`, with segment tables in the amplification frames. -/
inductive SFrame
  | gen (sd : SData) (K : ℕ) (pi : List ℕ)
  | amp (T : List (List ℕ)) (s : ℕ) (st : STab) (K : ℕ) (pi : List ℕ)
  deriving DecidableEq, Inhabited, Repr

/-- A context: frames, innermost first. -/
abbrev SCtx : Type := List SFrame

namespace SFrame

/-- The number of classes. -/
def K : SFrame → ℕ
  | gen _ K _ => K
  | amp _ _ _ K _ => K

/-- The class map, one entry per line. -/
def pi : SFrame → List ℕ
  | gen _ _ pi => pi
  | amp _ _ _ _ pi => pi

/-- The number of lines. -/
def g (fr : SFrame) : ℕ := fr.pi.length

/-- The class map as a function. -/
def piF (fr : SFrame) : ℕ → ℕ := getL fr.pi

/-- The number of base vertices. -/
def bN : SFrame → ℕ
  | gen sd _ _ => sd.sc.length
  | amp _ _ _ _ pi => pi.length * pi.length + 2 * nRect pi.length

/-- The base edge sizes. -/
def bD : SFrame → ℕ → ℕ → ℕ
  | gen sd _ _ => edgeS sd
  | amp T s st _ pi => xszN pi.length (tbl T) (oS' st pi.length s) (rS' T st pi.length s)

/-- The line map. -/
def mu : SFrame → ℕ → ℕ
  | gen sd _ pi => blockS pi.length sd
  | amp _ s st _ pi => rowMapN pi.length (oS' st pi.length s)

/-- The base shape. -/
def baseShape (fr : SFrame) : CG Unit := shapeCG fr.bN fr.bD

/-- The line-level edge sizes. -/
def lineD (fr : SFrame) : ℕ → ℕ → ℕ := fr.baseShape.cdProd fr.mu

/-- The line shape. -/
def lineShape (fr : SFrame) : CG Unit := shapeCG fr.g fr.lineD

/-- The class-level edge sizes. -/
def d (fr : SFrame) : ℕ → ℕ → ℕ := fr.lineShape.cdProd fr.piF

/-- The class shape. -/
def shape (fr : SFrame) : CG Unit := shapeCG fr.K fr.d

/-- The score of the grouping. -/
def score (fr : SFrame) : ℕ := groupScore fr.g fr.lineD fr.K fr.piF

end SFrame

/-- The root is well formed. -/
def rootOKS : List SLevel → Bool
  | (K, _, _) :: _ => decide (1 ≤ K)
  | [] => false

/-- The `k`-th grouping candidate of the general level. -/
def genFrameS (sd : SData) (K k : ℕ) : SFrame :=
  .gen sd K (listOf (K ^ 6) (groupMap (K ^ 6) K k))

/-- A `znf` node with head frame `fr` is amplified (as `ampOKU`). -/
def ampOKS (ks : List SLevel) (fr : SFrame) : Bool :=
  match ks with
  | (K', g', _) :: _ =>
    decide (1 ≤ K') && decide (1 ≤ g') && decide (fr.K = g' * g') &&
      (pairs fr.K).all fun e => decide (0 < fr.d e.1 e.2)
  | [] => false

/-- A `sigma` node is well formed. -/
def sigOKS (ks : List SLevel) (ctx : SCtx) : Bool :=
  match ks, ctx with
  | (K', _, _) :: _, _ :: _ => decide (1 ≤ K')
  | _, _ => false

/-- The width `λ` of the amplification below `fr` (diagonal ignored). -/
def lamFrS (fr : SFrame) : ℕ := lamOf (offTable fr.K fr.d)

/-- The amplification frame of the code `s` and the `k`-th grouping candidate below `fr`. -/
def ampFrameS (ks : List SLevel) (st : STab) (s : ℕ) (fr : SFrame) (k : ℕ) : SFrame :=
  .amp (tableOf fr.K fr.d) s st (hK ks) (listOf (hG ks) (groupMap (hG ks) (hK ks) k))

/-! ### Nodes -/

/-- The nodes of the segment-variant tree. -/
inductive SNode
  | cst (v : ℤ)
  | ev (q : UO)
  | bfAll (sd : SData)
  | bfAsg (sd : SData) (φ : ℕ)
  | root (ks : List SLevel) (pad : List Unit) (sd : SData)
  | znf (ks : List SLevel) (pad : List Unit) (ctx : SCtx)
  | ampSum (ks : List SLevel) (pad : List Unit) (st : STab) (ctx : SCtx)
  | sigma (ks : List SLevel) (pad : List Unit) (st : STab) (s : ℕ) (ctx : SCtx)
  | bfProd (y : ℕ) (ctx : SCtx)
  | classSum (fr : SFrame) (ctx : SCtx) (A : ℕ) (z : List ℕ)
  | classProd (fr : SFrame) (ctx : SCtx) (A : ℕ) (z : List ℕ) (y : ℕ)
  | lineSum (fr : SFrame) (ctx : SCtx) (a : ℕ) (w : List ℕ)
  | lineProd (fr : SFrame) (ctx : SCtx) (a : ℕ) (w : List ℕ) (y : ℕ)
  | rtSumS (sd : SData) (c : ℕ) (w : List ℕ)
  deriving DecidableEq, Inhabited, Repr

namespace SNode

/-- The value of variable `x` in the brute-force assignment code `φ`. -/
def bfVal (sd : SData) (φ x : ℕ) : ℕ := mrDigit sd.dom φ x

/-- The query of constraint `c` under the brute-force assignment `φ`. -/
def bfQuery (sd : SData) (φ c : ℕ) : UO := (c, (sd.scope c).map (bfVal sd φ))

/-- The function of class `A` of the head frame of `ctx` at the view `z`. -/
def oracleNode : SCtx → ℕ → List ℕ → SNode
  | [], _, _ => cst 0
  | fr :: ctx, A, z => classSum fr ctx A z

/-- The value of the left constraint `q` of an amplification frame at the view `w`. -/
def ampLS (T : List (List ℕ)) (st : STab) (s g q : ℕ) (w : ℕ → ℕ) : ℤ :=
  LfS' T st g s q (w (cornerN g q 0)) (w (cornerN g q (lkN (oS' st g s))))
    (w (g * g + nRect g + q))

/-- The value of the right constraint `q` of an amplification frame at the view `w`. -/
def ampRS (T : List (List ℕ)) (st : STab) (s g q : ℕ) (w : ℕ → ℕ) : ℤ :=
  RfS' T st g s q (w (cornerN g q (rkN (oS' st g s)))) (w (cornerN g q 3)) (w (g * g + q))

/-- The node of base vertex `v` of the frame `fr` at the view `w`. -/
def vertexNode (fr : SFrame) (ctx : SCtx) (v : ℕ) (w : List ℕ) : SNode :=
  match fr with
  | .gen sd _ _ => rtSumS sd v w
  | .amp T s st _ pi =>
    if v < pi.length * pi.length then
      oracleNode ctx v (listOf (pi.length * pi.length)
        (cellViewN pi.length (tbl T) (oS' st pi.length s) v (getL w)))
    else if v < pi.length * pi.length + nRect pi.length then
      cst (ampLS T st s pi.length (v - pi.length * pi.length) (getL w))
    else
      cst (ampRS T st s pi.length (v - pi.length * pi.length - nRect pi.length) (getL w))

/-- The kind of a node. -/
def kind : SNode → UKind
  | cst _ => .const
  | ev _ => .eval
  | bfAll _ => .sum
  | bfAsg _ _ => .prod
  | root ks _ _ => if rootOKS ks then .choose else .const
  | znf _ _ [] => .const
  | znf _ _ (_ :: _) => .sum
  | ampSum _ _ _ [] => .const
  | ampSum _ _ _ (_ :: _) => .sum
  | sigma ks _ _ _ ctx => if sigOKS ks ctx then .choose else .const
  | bfProd _ [] => .const
  | bfProd _ (_ :: _) => .prod
  | classSum .. => .sum
  | classProd .. => .prod
  | lineSum .. => .sum
  | lineProd .. => .prod
  | rtSumS .. => .sum

/-- The number of children. -/
def arity : SNode → ℕ
  | bfAll sd => sd.dom.prod
  | bfAsg sd _ => sd.sc.length
  | root ks _ _ => hK ks ^ (hK ks ^ 6)
  | znf _ _ [] => 0
  | znf ks _ (fr :: _) => if ampOKS ks fr then 1 else fr.shape.cdProd (fun _ => 0) 0 0
  | ampSum _ _ _ [] => 0
  | ampSum ks _ st (_ :: _) => st.NC ^ nRect (hG ks)
  | sigma ks _ _ _ _ => hK ks ^ hG ks
  | bfProd _ [] => 0
  | bfProd _ (fr :: _) => fr.K
  | classSum fr _ A _ => fr.d A A
  | classProd fr _ A _ _ => (members fr.g fr.piF A).length
  | lineSum fr _ a _ => fr.lineD a a
  | lineProd fr _ a _ _ => (members fr.bN fr.mu a).length
  | rtSumS sd c _ => cProd sd c
  | _ => 0

/-- The `k`-th child (`c1`: modulus exponent of the tables; `cp`: pad exponent). -/
def child (c1 cp : ℕ) : SNode → ℕ → SNode
  | bfAll sd, k => bfAsg sd k
  | bfAsg sd φ, c => ev (bfQuery sd φ c)
  | root ks pad sd, k => znf ks.tail pad [genFrameS sd (hK ks) k]
  | znf ks pad (fr :: ctx), k =>
    if ampOKS ks fr then ampSum ks pad (stabOf c1 cp pad (lamFrS fr) (hL0 ks)) (fr :: ctx)
    else bfProd k (fr :: ctx)
  | ampSum ks pad st ctx, s => sigma ks pad st s ctx
  | sigma ks pad st s (fr :: ctx), k => znf ks.tail pad (ampFrameS ks st s fr k :: fr :: ctx)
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

/-- The value of a `const` node. -/
def cval : SNode → ℤ
  | cst v => v
  | _ => 0

/-- The query of an `eval` node. -/
def evq : SNode → UO
  | ev q => q
  | _ => (0, [])

/-- The score of child `k` of a choose node. -/
def score : SNode → ℕ → ℕ
  | root ks _ sd, k => (genFrameS sd (hK ks) k).score
  | sigma ks _ st s (fr :: _), k => (ampFrameS ks st s fr k).score
  | _, _ => 0

/-- The explicit height (as `UNode.height`). -/
def height : SNode → ℕ
  | cst _ => 0
  | ev _ => 0
  | bfAll _ => 2
  | bfAsg _ _ => 1
  | root ks _ _ => 8 * ks.length + 2
  | znf ks _ ctx => 8 * ks.length + 5 * ctx.length + 4
  | ampSum ks _ _ ctx => 8 * ks.length + 5 * ctx.length + 3
  | sigma ks _ _ _ ctx => 8 * ks.length + 5 * ctx.length + 2
  | bfProd _ ctx => 5 * ctx.length + 1
  | classSum _ ctx _ _ => 5 * ctx.length + 5
  | classProd _ ctx _ _ _ => 5 * ctx.length + 4
  | lineSum _ ctx _ _ => 5 * ctx.length + 3
  | lineProd _ ctx _ _ _ => 5 * ctx.length + 2
  | rtSumS .. => 1

end SNode

/-- The segment-variant tree (modulus exponent `c1`, pad exponent `cp`). -/
def uTreeS (c1 cp : ℕ) : UTree SNode UO where
  kind := SNode.kind
  arity := SNode.arity
  child := SNode.child c1 cp
  cval := SNode.cval
  ev := SNode.evq
  score := SNode.score
  height := SNode.height

/-- The root for the shape data `sd`. -/
def topS (x0 cp : ℕ) (sd : SData) : SNode :=
  match jSel x0 sd with
  | none => .bfAll sd
  | some j => .root (ksS x0 j) (padTop x0 cp j) sd

/-- The emitted program (for the `#eval` checks and the length bound; the streaming engine
evaluates the tree instead). -/
def progS (c1 cp x0 : ℕ) (sd : SData) : List (OInstr UO) :=
  (uTreeS c1 cp).emitF ((uTreeS c1 cp).height (topS x0 cp sd)) (topS x0 cp sd) 0

end RingCSP.UnifSeg
