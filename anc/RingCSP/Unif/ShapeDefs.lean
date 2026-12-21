module

public import RingCSP.SpecUniform
public import RingCSP.Rcsp.SqrtDefs
public import RingCSP.Group3.G3Defs

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform

/-! ### Shapes as data -/

/-- A shape as lists: `n`, `m`, the domain sizes and the scopes (increasing variable lists). -/
structure SData where
  n : ℕ
  m : ℕ
  dom : List ℕ
  sc : List (List ℕ)
  deriving DecidableEq, Inhabited, Repr

/-- The data of a shape. -/
def sdata (S : Shape) : SData :=
  ⟨S.n, S.m, List.ofFn (fun x => S.dom x), List.ofFn (fun c => (scopeList S c).map Fin.val)⟩

/-- One number of the scope part: either a scope length (no scope open) or a variable. -/
def scStep (st : List (List ℕ) × Option (List ℕ × ℕ)) (x : ℕ) :
    List (List ℕ) × Option (List ℕ × ℕ) :=
  match st.2 with
  | none => if x = 0 then (st.1 ++ [[]], none) else (st.1, some ([], x))
  | some (vs, k) => if k ≤ 1 then (st.1 ++ [vs ++ [x]], none) else (st.1, some (vs ++ [x], k - 1))

/-- The scopes of the scope part of a description. -/
def parseScopes (l : List ℕ) : List (List ℕ) := (l.foldl scStep ([], none)).1

/-- The shape data of a description `[n, m, dom 0, …, dom (n-1), scopes…]`. -/
def parseShape (l : List ℕ) : SData :=
  ⟨l.headD 0, (l.drop 1).headD 0, (l.drop 2).take (l.headD 0),
    (parseScopes (l.drop (2 + l.headD 0))).take ((l.drop 1).headD 0)⟩

/-- The shape data of a bit word. -/
def decodeShape (w : List Bool) : SData := parseShape (RingCSP.Group3.decNats w)

/-- Domain size of variable `x` (`1` out of range). -/
def SData.d (sd : SData) (x : ℕ) : ℕ := sd.dom.getD x 1

/-- The scope of constraint `c` (`[]` out of range). -/
def SData.scope (sd : SData) (c : ℕ) : List ℕ := sd.sc.getD c []

/-- Well-formed data of a reduced shape: lengths, strictly increasing scopes of variables `< n`,
and the conditions of `Shape.Reduced`. -/
def SData.Valid (sd : SData) : Prop :=
  sd.dom.length = sd.n ∧ sd.sc.length = sd.m ∧ 0 < sd.m ∧
    (∀ c < sd.m, List.Pairwise (· < ·) (sd.scope c) ∧ sd.scope c ≠ [] ∧ ∀ x ∈ sd.scope c, x < sd.n) ∧
    (∀ x < sd.n, 2 ≤ sd.d x ∧ ∃ c < sd.m, x ∈ sd.scope c)

/-! ### Emitted instructions -/

/-- The oracle type of the trees: a constraint and the values of its scope, in increasing
variable order. -/
abbrev UO : Type := ℕ × List ℕ

/-- An emitted instruction as numbers (the tags of `RingCSPSpecUniform.instrNats`). -/
def onats : RingCSP.Rcsp.OInstr UO → List ℕ
  | .zero => [0]
  | .one => [1]
  | .neg i => [2, i]
  | .add i j => [3, i, j]
  | .mul i j => [4, i, j]
  | .eval q => 5 :: q.1 :: q.2

/-- The assignment of the scope of `c` read from the values `ys` (in `scopeList` order; out of
range and too large values are reduced modulo the domain size). -/
def assignOf (S : Shape) (c : Fin S.m) (ys : List ℕ) : S.Assign (S.scope c) :=
  fun x => ⟨(ys.getD ((scopeList S c).idxOf x.1) 0) % S.dom x, Nat.mod_lt _ (S.dom_pos x)⟩

/-- An emitted instruction as an instruction of `S` (an invalid query becomes `zero`). -/
def toInstr (S : Shape) : RingCSP.Rcsp.OInstr UO → Instr S
  | .zero => .zero
  | .one => .one
  | .neg i => .neg i
  | .add i j => .add i j
  | .mul i j => .mul i j
  | .eval q => if h : q.1 < S.m then .eval ⟨q.1, h⟩ (assignOf S ⟨q.1, h⟩ q.2) else .zero

/-- The oracle answers of the constraint functions `f` (`0` for an invalid constraint index). -/
def envS (S : Shape) {R : Type} [CommRing R] (f : Fns S R) : UO → R :=
  fun q => if h : q.1 < S.m then f ⟨q.1, h⟩ (assignOf S ⟨q.1, h⟩ q.2) else 0

/-- A valid query: a constraint index `< m` and one value `< dom x` per scope variable `x`, in
`scopeList` order. -/
def QueryOK (S : Shape) (q : UO) : Prop :=
  ∃ h : q.1 < S.m, List.Forall₂ (fun y x => y < S.dom x) q.2 (scopeList S ⟨q.1, h⟩)

/-- Every query of the instruction is valid. -/
def LeafOK (S : Shape) : RingCSP.Rcsp.OInstr UO → Prop
  | .eval q => QueryOK S q
  | _ => True

/-! ### Integer widths -/

/-- `∏_{x ∈ scope c} dom x` (`= 2^{cwidth c}`). -/
def cProd (sd : SData) (c : ℕ) : ℕ := ((sd.scope c).map sd.d).prod

/-- `∏_c cProd c` (`= 2^L`). -/
def Dtot (sd : SData) : ℕ := ((List.range sd.m).map (cProd sd)).prod

/-- `max_c cProd c` (`= 2^B` for `m ≥ 1`). -/
def Dmax (sd : SData) : ℕ := ((List.range sd.m).map (cProd sd)).foldr max 1

/-! ### The level `j` -/

/-- `L/B < K^30`, i.e. `Dtot < Dmax^(K^30)`, with the exponent capped at `log₂ Dtot + 1`. -/
def levLt (sd : SData) (K : ℕ) : Bool :=
  decide (Dtot sd < Dmax sd ^ min (K ^ 30) (Nat.log 2 (Dtot sd) + 1))

/-- The least `i < N` with `p i` (`N` if there is none). -/
def firstTrue (p : ℕ → Bool) (N : ℕ) : ℕ := ((List.range N).find? p).getD N

/-- The level: `none` (brute force) if `L/B < K̂_0^30`; otherwise the least `j` with
`L/B < K̂_{j+1}^30` (searched below `size (size Dtot) + 1`, which suffices). -/
def jSel (x0 : ℕ) (sd : SData) : Option ℕ :=
  if levLt sd (RingCSP.Rcsp.Khat x0 0) then none
  else some (firstTrue (fun i => levLt sd (RingCSP.Rcsp.Khat x0 (i + 1)))
    (Nat.size (Nat.size (Dtot sd)) + 1))

end RingCSP.Unif
