module

public import RingCSP.Alg.EvalDefs
public import RingCSP.UnifSeg.SPDefs
public import RingCSP.Cont.EDefs

@[expose] public section

namespace RingCSP.ContSp

open RingCSP.Alg RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont Groundwork

/-! ### The adapter -/

/-- The kind of a `UTree` node as a `TreeSpec` kind. -/
def toKind : UKind → Kind
  | .sum => .sum
  | .prod => .prod
  | .const => .leaf
  | .eval => .leaf
  | .choose => .choose

/-- A `UTree` with an environment carried by every node, as a `TreeSpec`; `lf e o` is the value of
the oracle leaf `o` under the environment `e`. -/
def toTS {N O E : Type} (U : UTree N O) (lf : E → O → ℤ) : TreeSpec (E × N) where
  kind x := toKind (U.kind x.2)
  arity x := U.arity x.2
  child x k := (x.1, U.child x.2 k)
  leaf x := if U.kind x.2 = .eval then lf x.1 (U.ev x.2) else U.cval x.2
  score x k := U.score x.2 k
  height x := U.height x.2

/-! ### The generic streaming core -/

/-- The root of the segment tree for the shape word `w`. -/
def segRoot (x0 cp : ℕ) (w : List Bool) : SNode := topS x0 cp (decodeShape w)

/-- The input of the evaluator: the modulus and the root (with the environment). -/
def segIn {E : Type} (x0 cp : ℕ) (w : E → List Bool) (md : E → ℕ) (e : E) : ℕ × (E × SNode) :=
  (md e, (e, segRoot x0 cp (w e)))

/-- The streaming core: evaluate the segment tree of the shape word `w e` modulo `md e`, oracle
leaves answered by `lf e`. -/
def segEvalM {E : Type} [HasSize E] (c1 cp x0 : ℕ) (w : E → List Bool) (md : E → ℕ)
    (lf : E → UO → ℤ) : Stepped E ℕ :=
  Stepped.mapIn (segIn x0 cp w md) ((toTS (uTreeS c1 cp) lf).evalM)

/-! ### The Ring CSP engine -/

/-- The oracle of the engine, as an integer leaf value (`eOr`: `2^{K a} mod 2^N`, guarded). -/
def eLf (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) (q : UO) : ℤ := (eOr ev p q : ℤ)

/-- The modulus `2^N` of the engine (`N` capped in `EPrep.N`). -/
def eMod (p : EPrep) : ℕ := 2 ^ p.N

/-- The streaming core of the engine on the prepared data. -/
def engSegCore (c1 cp x0 : ℕ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) : Stepped EPrep ℕ :=
  segEvalM c1 cp x0 eWord eMod (eLf ev)

/-- **The streaming engine**: `engM` with the emitter/interpreter replaced by the evaluation of
the segment tree. -/
def engSegM (c1 cp x0 : ℕ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) : Stepped BCsp (List ℕ) :=
  Stepped.branch (eSel ev) (Stepped.ofFun (id : List ℕ → List ℕ))
    (Stepped.bind (engSegCore c1 cp x0 ev) (Stepped.ofFun ePost))

end RingCSP.ContSp
