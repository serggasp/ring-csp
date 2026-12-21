module

public import RingCSP.SpecSpace4
public import RingCSP.Circ.MDefs
public import RingCSP.ContSp.EngSegDefs

@[expose] public section

namespace RingCSP.Space4

open RingCSP.Circ RingCSP.ContSp RingCSP.Unif RingCSP.UnifSeg RingCSP.Alg Groundwork

/-- The oracle leaf value: the table lookup `cOr` of the interpreter, as an integer. -/
def cLf (p : CPrep) (q : UO) : ℤ := (cOr p q : ℤ)

/-- The modulus `2^N`, `N = K(D + 1)`. -/
def cMod (p : CPrep) : ℕ := 2 ^ p.N

/-- The tree evaluated by the streaming core (environment `CPrep`). -/
def cirTS (c1 cp : ℕ) : TreeSpec (CPrep × SNode) := toTS (uTreeS c1 cp) cLf

/-- The streaming core: the segment tree of the shape of `p`, evaluated modulo `2^N`. -/
def cirSegCore (c1 cp x0 : ℕ) : Stepped CPrep ℕ := segEvalM c1 cp x0 cWord cMod cLf

/-- **The machine of part `it:circ-exact` in polynomial space.** -/
def cirSM (c1 cp x0 d : ℕ) (red : List ℤ) : Stepped (List Bool) (List Bool) :=
  Stepped.branch (cSel d red) (Stepped.ofFun (id : List Bool → List Bool))
    (Stepped.bind (cirSegCore c1 cp x0) (Stepped.ofFun (cPost d red)))

/-- **The machine of part `it:circ-approx` in polynomial space.** -/
def cirBSM (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.bind bPadLoop (Stepped.mapIn bTransU (cirSM c1 cp x0 2 [-1, 0]))

end RingCSP.Space4
