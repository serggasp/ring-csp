module

public import RingCSP.Alg.TreeDefs
public import RingCSP.Alg.CGDefs
public import RingCSP.Front.FrontDefs
public import ToTuring.Enc

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front

/-! ### Lists as functions -/

/-- A view or map stored as a list, read with default `0`. -/
def getL (w : List ℕ) : ℕ → ℕ := fun b => w.getD b 0

/-- The values `w 0, …, w (N-1)` as a list. -/
def listOf (N : ℕ) (w : ℕ → ℕ) : List ℕ := (List.range N).map w

/-- A table read with default `0`. -/
def tbl (T : List (List ℕ)) : ℕ → ℕ → ℕ := fun a b => (T.getD a []).getD b 0

/-- The `K × K` table of `d`. -/
def tableOf (K : ℕ) (d : ℕ → ℕ → ℕ) : List (List ℕ) :=
  (List.range K).map fun a => (List.range K).map (d a)

/-- The largest entry of a table (`0` if empty). -/
def maxTable (T : List (List ℕ)) : ℕ := (T.map fun r => r.foldr max 0).foldr max 0

/-- `λ = max 1 ⌈log₂ (largest entry)⌉`: every entry is `≤ 2^λ`. -/
def lamOf (T : List (List ℕ)) : ℕ := max 1 (Nat.clog 2 (maxTable T))

/-- A concrete instance with only vertices and edge sizes (for `cdProd`, `mview`, which do not
read the vertex functions). -/
def shapeCG (N : ℕ) (d : ℕ → ℕ → ℕ) : CG Unit := ⟨N, d, fun _ _ => ()⟩

/-- The members `a < N` with `μ a = A`, in increasing order. -/
def members (N : ℕ) (μ : ℕ → ℕ) (A : ℕ) : List ℕ := (List.range N).filter fun a => μ a = A

/-- The function inside `FcellN`: what cell `a` of the expanded instance passes to the outer
function (`FcellN g dN o envF a w = envF a (cellViewN g dN o a w)`). -/
def cellViewN (g : ℕ) (dN : ℕ → ℕ → ℕ) (o : Bool) (a : ℕ) (w : ℕ → ℕ) : ℕ → ℕ := fun b =>
  if b < g * g ∧ b ≠ a then
    (if alignedN g a b then w b
     else if cornerIdxN g (rectOfN g a b) a = 0 ∨ cornerIdxN g (rectOfN g a b) a = lkN o then
       w (g * g + rectOfN g a b)
     else w (g * g + nRect g + rectOfN g a b)) % dcN dN a b
  else 0

/-! ### Frames -/

/-- A two-merge frame (see the header). `g = pi.length`. -/
inductive Frame
  /-- `lem:general`: the read-twice instance of `G`, blocks, `K` classes by `pi`. -/
  | gen (G : RCNF) (K : ℕ) (pi : List ℕ)
  /-- `lem:amplify` for the piece choice `s.testBit`, outer sizes `T`, `K` classes by `pi`. -/
  | amp (T : List (List ℕ)) (s : ℕ) (K : ℕ) (pi : List ℕ)
  deriving Repr, DecidableEq, Inhabited

/-- A context: a stack of frames, innermost first. -/
abbrev Ctx : Type := List Frame

namespace Frame

/-- The number of classes. -/
def K : Frame → ℕ
  | gen _ K _ => K
  | amp _ _ K _ => K

/-- The grouping of the lines into classes, as a list. -/
def pi : Frame → List ℕ
  | gen _ _ pi => pi
  | amp _ _ _ pi => pi

/-- The number of lines (blocks). -/
def g (fr : Frame) : ℕ := fr.pi.length

/-- The grouping as a function. -/
def piF (fr : Frame) : ℕ → ℕ := getL fr.pi

/-- The number of base vertices. -/
def bN : Frame → ℕ
  | gen G _ _ => G.scopes.length
  | amp _ _ _ pi => pi.length * pi.length + 2 * nRect pi.length

/-- The base edge sizes. -/
def bD : Frame → ℕ → ℕ → ℕ
  | gen G _ _ => fun a b => 2 ^ (linkedN G.scopes a b).length
  | amp T s _ pi =>
    xszN pi.length (tbl T) (orientN pi.length s.testBit)
      (rnkN pi.length (tbl T) (lamOf T) s.testBit (orientN pi.length s.testBit))

/-- The line (block) map of the base vertices. -/
def mu : Frame → ℕ → ℕ
  | gen G _ pi => blockNat pi.length G.scopes
  | amp _ s _ pi => rowMapN pi.length (orientN pi.length s.testBit)

/-- The base shape. -/
def baseShape (fr : Frame) : CG Unit := shapeCG fr.bN fr.bD

/-- The edge sizes between lines (`B.cdProd μ`). -/
def lineD (fr : Frame) : ℕ → ℕ → ℕ := fr.baseShape.cdProd fr.mu

/-- The line shape. -/
def lineShape (fr : Frame) : CG Unit := shapeCG fr.g fr.lineD

/-- The edge sizes between classes (`(cmerge B g μ).cdProd π`); `d A A` is the number of inner
line assignments of class `A`. -/
def d (fr : Frame) : ℕ → ℕ → ℕ := fr.lineShape.cdProd fr.piF

/-- The class shape. -/
def shape (fr : Frame) : CG Unit := shapeCG fr.K fr.d

/-- The integer score of the grouping of the frame (`groupScore` on the line sizes). -/
def score (fr : Frame) : ℕ := groupScore fr.g fr.lineD fr.K fr.piF

end Frame

/-! ### Levels and the choice of `j` -/

/-- The level list `[K_j, …, K_0]`. -/
def ksOf (j : ℕ) : List ℕ := (List.range (j + 1)).reverse.map Kseq

/-- The largest `j` with `128 · 12^j ≤ log₂ ⌊L/B⌋` (`0` if there is none): the level of
`prop:rcsp-rate` for `ℓ = L/B`, computed on bit lengths. -/
def jOf (L B : ℕ) : ℕ :=
  (List.range (Nat.size (Nat.log 2 (L / B)))).foldl
    (fun acc j => if 128 * 12 ^ j ≤ Nat.log 2 (L / B) then j else acc) 0

/-- The largest scope length. -/
def maxLen (sc : List (List ℕ)) : ℕ := (sc.map List.length).foldr max 0

/-- The root is well formed: a first level with at least one class. -/
def rootOK : List ℕ → Bool
  | K :: _ => decide (1 ≤ K)
  | [] => false

/-- The frame of the `k`-th grouping candidate at the root (`g = K^6` blocks, `K` classes). -/
def genFrame (G : RCNF) (K k : ℕ) : Frame :=
  .gen G K (listOf (K ^ 6) (groupMap (K ^ 6) K k))

/-- A `znf` node with head frame `fr` is expanded by amplification (sum over piece choices) when
the next level has `K' ≥ 1` classes, `fr.K = (K'^6)²` and all edge sizes are positive; otherwise
by brute force. -/
def ampOK (ks : List ℕ) (fr : Frame) : Bool :=
  match ks with
  | K' :: _ =>
    decide (1 ≤ K') && decide (fr.K = K' ^ 6 * K' ^ 6) &&
      (pairs fr.K).all fun e => decide (0 < fr.d e.1 e.2)
  | [] => false

/-- A `sigma` node is well formed: a next level with `K' ≥ 1` and a nonempty context. -/
def sigOK (ks : List ℕ) (ctx : Ctx) : Bool :=
  match ks, ctx with
  | K' :: _, _ :: _ => decide (1 ≤ K')
  | _, _ => false

/-- The amplification frame of the piece choice `s` and the `k`-th grouping candidate, below the
frame `fr` (`g = K'^6`, `K' = ks.head`; the outer sizes are tabulated). -/
def sigFrame (ks : List ℕ) (s : ℕ) (fr : Frame) (k : ℕ) : Frame :=
  .amp (tableOf fr.K fr.d) s (ks.headD 0)
    (listOf (ks.headD 0 ^ 6) (groupMap (ks.headD 0 ^ 6) (ks.headD 0) k))

/-! ### Nodes -/

/-- The nodes of the tree of the algorithm (see the header). -/
inductive Node
  | leaf (v : ℤ)
  | root (ks : List ℕ) (G : RCNF)
  | znf (ks : List ℕ) (ctx : Ctx)
  | sigma (ks : List ℕ) (s : ℕ) (ctx : Ctx)
  | bfProd (y : ℕ) (ctx : Ctx)
  | classSum (fr : Frame) (ctx : Ctx) (A : ℕ) (z : List ℕ)
  | classProd (fr : Frame) (ctx : Ctx) (A : ℕ) (z : List ℕ) (y : ℕ)
  | lineSum (fr : Frame) (ctx : Ctx) (a : ℕ) (w : List ℕ)
  | lineProd (fr : Frame) (ctx : Ctx) (a : ℕ) (w : List ℕ) (y : ℕ)
  | rtSum (G : RCNF) (c : ℕ) (w : List ℕ)
  deriving Repr, DecidableEq, Inhabited

namespace Node

/-- The function of class `A` of the head frame of `ctx`, at the view `z` (a leaf `0` for the
empty context). -/
def oracleNode : Ctx → ℕ → List ℕ → Node
  | [], _, _ => leaf 0
  | fr :: ctx, A, z => classSum fr ctx A z

/-- The value of the left constraint `q` of an amplification frame at the view `w`. -/
def ampL (T : List (List ℕ)) (s : ℕ) (g q : ℕ) (w : ℕ → ℕ) : ℤ :=
  LfN g (tbl T) (lamOf T) s.testBit (orientN g s.testBit) q (w (cornerN g q 0))
    (w (cornerN g q (lkN (orientN g s.testBit)))) (w (g * g + nRect g + q))

/-- The value of the right constraint `q` of an amplification frame at the view `w`. -/
def ampR (T : List (List ℕ)) (s : ℕ) (g q : ℕ) (w : ℕ → ℕ) : ℤ :=
  RfN g (tbl T) (lamOf T) s.testBit (orientN g s.testBit) q
    (w (cornerN g q (rkN (orientN g s.testBit)))) (w (cornerN g q 3)) (w (g * g + q))

/-- The node computing the function of base vertex `v` of the frame `fr` (below it the context
`ctx`) at the view `w` (a list of length `fr.bN`). -/
def vertexNode (fr : Frame) (ctx : Ctx) (v : ℕ) (w : List ℕ) : Node :=
  match fr with
  | .gen G _ _ => rtSum G v w
  | .amp T s _ pi =>
    if v < pi.length * pi.length then
      oracleNode ctx v (listOf (pi.length * pi.length)
        (cellViewN pi.length (tbl T) (orientN pi.length s.testBit) v (getL w)))
    else if v < pi.length * pi.length + nRect pi.length then
      leaf (ampL T s pi.length (v - pi.length * pi.length) (getL w))
    else
      leaf (ampR T s pi.length (v - pi.length * pi.length - nRect pi.length) (getL w))

/-- The value of the scope assignment `y` of clause `c` of `G` at the view `w`: `1` if `y`
agrees with the copies in `w` and satisfies the clause, else `0`. -/
def rtLeaf (G : RCNF) (c : ℕ) (w : List ℕ) (y : ℕ) : ℤ :=
  if rtAgree G.scopes c (getL w) y ∧ RCNF.clauseVal (G.getD c []) (scopeL G.scopes c) y = true
  then 1 else 0

/-- The kind of a node. -/
def kind : Node → Kind
  | leaf _ => .leaf
  | root ks _ => if rootOK ks then .choose else .leaf
  | znf _ [] => .leaf
  | znf _ (_ :: _) => .sum
  | sigma ks _ ctx => if sigOK ks ctx then .choose else .leaf
  | bfProd _ [] => .leaf
  | bfProd _ (_ :: _) => .prod
  | classSum .. => .sum
  | classProd .. => .prod
  | lineSum .. => .sum
  | lineProd .. => .prod
  | rtSum .. => .sum

/-- The number of children. -/
def arity : Node → ℕ
  | leaf _ => 0
  | root ks _ => ks.headD 0 ^ (ks.headD 0 ^ 6)
  | znf _ [] => 0
  | znf ks (fr :: _) =>
    if ampOK ks fr then 2 ^ nRect (ks.headD 0 ^ 6) else fr.shape.cdProd (fun _ => 0) 0 0
  | sigma ks _ _ => ks.headD 0 ^ (ks.headD 0 ^ 6)
  | bfProd _ [] => 0
  | bfProd _ (fr :: _) => fr.K
  | classSum fr _ A _ => fr.d A A
  | classProd fr _ A _ _ => (members fr.g fr.piF A).length
  | lineSum fr _ a _ => fr.lineD a a
  | lineProd fr _ a _ _ => (members fr.bN fr.mu a).length
  | rtSum G c _ => 2 ^ (scopeL G.scopes c).length

/-- The `k`-th child. -/
def child : Node → ℕ → Node
  | root ks G, k => znf ks.tail [genFrame G (ks.headD 0) k]
  | znf ks (fr :: ctx), k => if ampOK ks fr then sigma ks k (fr :: ctx) else bfProd k (fr :: ctx)
  | sigma ks s (fr :: ctx), k => znf ks.tail (sigFrame ks s fr k :: fr :: ctx)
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
  | rtSum G c w, y => leaf (rtLeaf G c w y)
  | _, _ => leaf 0

/-- The value of a leaf. -/
def leafVal : Node → ℤ
  | leaf v => v
  | _ => 0

/-- The score of child `k` of a choose node: the score of the grouping of its new frame. -/
def score : Node → ℕ → ℕ
  | root ks G, k => (genFrame G (ks.headD 0) k).score
  | sigma ks s (fr :: _), k => (sigFrame ks s fr k).score
  | _, _ => 0

/-- The explicit height. -/
def height : Node → ℕ
  | leaf _ => 0
  | root ks _ => 7 * ks.length + 2
  | znf ks ctx => 7 * ks.length + 5 * ctx.length + 3
  | sigma ks _ ctx => 7 * ks.length + 5 * ctx.length + 2
  | bfProd _ ctx => 5 * ctx.length + 1
  | classSum _ ctx _ _ => 5 * ctx.length + 5
  | classProd _ ctx _ _ _ => 5 * ctx.length + 4
  | lineSum _ ctx _ _ => 5 * ctx.length + 3
  | lineProd _ ctx _ _ _ => 5 * ctx.length + 2
  | rtSum .. => 1

end Node

/-- the tree of the algorithm: one function family, with the levels `ks` and the class counts as data. -/
def rcspTree : TreeSpec Node where
  kind := Node.kind
  arity := Node.arity
  child := Node.child
  leaf := Node.leafVal
  score := Node.score
  height := Node.height

/-- The root for the leaf formula `G` at level `j`. -/
def rootJ (G : RCNF) (j : ℕ) : Node := .root (ksOf j) G

/-- The root for the leaf formula `G`, with `j` chosen from `ℓ = L/B`:
`L = Σ |scope|`, `B = max |scope|`. -/
def leafRoot (G : RCNF) : Node := rootJ G (jOf (totalLen G.scopes) (maxLen G.scopes))

/-! ### Encoding: unary levels and class counts -/

/-- A number in unary. -/
def unary (n : ℕ) : List Unit := List.replicate n ()

/-- The representation type of a frame. -/
abbrev FrameRep : Type :=
  (RCNF × List Unit × List ℕ) ⊕ (List (List ℕ) × ℕ × List Unit × List ℕ)

/-- The representation of a frame (`K` in unary). -/
def Frame.rep : Frame → FrameRep
  | .gen G K pi => .inl (G, unary K, pi)
  | .amp T s K pi => .inr (T, s, unary K, pi)

/-- The representation type of a node: a nested sum over the ten constructors. -/
abbrev NodeRep : Type :=
  ℤ ⊕ (List (List Unit) × RCNF) ⊕ (List (List Unit) × List FrameRep) ⊕
    (List (List Unit) × ℕ × List FrameRep) ⊕ (ℕ × List FrameRep) ⊕
    (FrameRep × List FrameRep × ℕ × List ℕ) ⊕ (FrameRep × List FrameRep × ℕ × List ℕ × ℕ) ⊕
    (FrameRep × List FrameRep × ℕ × List ℕ) ⊕ (FrameRep × List FrameRep × ℕ × List ℕ × ℕ) ⊕
    (RCNF × ℕ × List ℕ)

/-- The representation of a node (`ks` and the frames' `K` in unary). -/
def Node.rep : Node → NodeRep
  | .leaf v => .inl v
  | .root ks G => .inr (.inl (ks.map unary, G))
  | .znf ks ctx => .inr (.inr (.inl (ks.map unary, ctx.map Frame.rep)))
  | .sigma ks s ctx => .inr (.inr (.inr (.inl (ks.map unary, s, ctx.map Frame.rep))))
  | .bfProd y ctx => .inr (.inr (.inr (.inr (.inl (y, ctx.map Frame.rep)))))
  | .classSum fr ctx A z =>
    .inr (.inr (.inr (.inr (.inr (.inl (fr.rep, ctx.map Frame.rep, A, z))))))
  | .classProd fr ctx A z y =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inl (fr.rep, ctx.map Frame.rep, A, z, y)))))))
  | .lineSum fr ctx a w =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (fr.rep, ctx.map Frame.rep, a, w))))))))
  | .lineProd fr ctx a w y =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (fr.rep, ctx.map Frame.rep, a, w,
      y)))))))))
  | .rtSum G c w => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (G, c, w)))))))))

instance : Groundwork.HasSize Frame := ⟨fun fr => Groundwork.size fr.rep⟩
set_option synthInstance.maxSize 2000 in
instance : Groundwork.HasSize Node := ⟨fun n => Groundwork.size n.rep⟩
instance : Groundwork.Enc Frame := ⟨fun fr => Groundwork.Enc.toV fr.rep⟩
set_option synthInstance.maxSize 2000 in
instance : Groundwork.Enc Node := ⟨fun n => Groundwork.Enc.toV n.rep⟩

end RingCSP.Alg
