module

public import RingCSP.Value.VDefs

@[expose] public section

namespace RingCSP.Cont

open RingCSPSpec RingCSPSpecUniform RingCSP.Unif RingCSP.Rcsp RingCSP.Value Groundwork

/-! ### Instances -/

/-- A Ring CSP instance with evaluator data: `(dat, dom, sc, deg)`, `D = |deg|` (unary). -/
abbrev BCsp : Type := List ℕ × List ℕ × List (List ℕ) × List Unit

namespace BCsp

variable (b : BCsp)

/-- The evaluator data. -/
def dat : List ℕ := b.1
/-- The domain sizes. -/
def dom : List ℕ := b.2.1
/-- The scopes. -/
def sc : List (List ℕ) := b.2.2.1
/-- The degree bound (unary). -/
def deg : List Unit := b.2.2.2
/-- The degree bound. -/
def D : ℕ := b.deg.length
/-- The number of variables. -/
def n : ℕ := b.dom.length
/-- The number of constraints. -/
def m : ℕ := b.sc.length
/-- The scope of constraint `k` (`[]` out of range). -/
def scope (k : ℕ) : List ℕ := b.sc.getD k []
/-- The domain size of `x` (`1` out of range). -/
def domAt (x : ℕ) : ℕ := b.dom.getD x 1

/-- Positive domains; scopes of distinct variables `< n`. -/
def WF : Prop := (∀ d ∈ b.dom, 1 ≤ d) ∧ ∀ s ∈ b.sc, s.Nodup ∧ ∀ x ∈ s, x < b.n

/-- Assignments. -/
abbrev Asg : Type := (x : Fin b.n) → Fin (b.domAt x)

/-- The values of the variables of the list `s` (`0` out of range). -/
def vals (φ : b.Asg) (s : List ℕ) : List ℕ :=
  s.map fun x => if h : x < b.n then (φ ⟨x, h⟩).val else 0

end BCsp

/-- The sum of a list of optional numbers (`none` if some entry is `none`). -/
def optSum : List (Option ℕ) → Option ℕ
  | [] => some 0
  | o :: l => match o, optSum l with
    | some a, some s => some (a + s)
    | _, _ => none

/-- The exponent of `Π_k f_k(φ)` (`none`: the product is `0`). -/
def bWt (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (φ : b.Asg) : Option ℕ :=
  optSum ((List.range b.m).map fun k => ev b.dat k (b.vals φ (b.scope k)))

/-- The coefficient of `t^e` of the generating polynomial: the number of assignments of exponent
`e`. -/
def gfCoef (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (e : ℕ) : ℕ :=
  (Finset.univ.filter fun φ : b.Asg => bWt ev b φ = some e).card

/-- The coefficients of degree `0, …, D`. -/
def gf (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) : List ℕ :=
  (List.range (b.D + 1)).map (gfCoef ev b)

/-! ### Reduction -/

/-- The variables of `s` of domain `≥ 2`. -/
def effSc (dom : List ℕ) (s : List ℕ) : List ℕ := s.filter fun x => 2 ≤ dom.getD x 1

/-- The kept constraints (some scope variable of domain `≥ 2`). -/
def keptC (b : BCsp) : List ℕ :=
  (List.range b.m).filter fun k => !(effSc b.dom (b.scope k)).isEmpty

/-- The constant constraints. -/
def constC (b : BCsp) : List ℕ :=
  (List.range b.m).filter fun k => (effSc b.dom (b.scope k)).isEmpty

/-- The exponent of the product of the constant constraints. -/
def a0 (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) : Option ℕ :=
  optSum ((constC b).map fun k => ev b.dat k ((b.scope k).map fun _ => 0))

/-- The kept variables: domain `≥ 2` and in some scope, increasing. -/
def keptV (b : BCsp) : List ℕ :=
  (List.range b.n).filter fun x => decide (2 ≤ b.domAt x) && b.sc.any fun s => s.contains x

/-- The free factor: the product of the domain sizes of the other variables. -/
def freeF (b : BCsp) : ℕ :=
  (((List.range b.n).filter fun x => !(keptV b).contains x).map b.domAt).prod

/-- The reduced shape data: new variable `i` is `(keptV b)[i]`, new constraint `j` is
`(keptC b)[j]`. -/
def redSD (b : BCsp) : SData :=
  let X := keptV b
  ⟨X.length, (keptC b).length, X.map b.domAt,
    (keptC b).map fun k => (List.range X.length).filter fun i => (b.scope k).contains (X.getD i 0)⟩

/-- The prepared data `(sd, dat, dom, sc, kc, K, N, deg, a0, F)` (`deg` unary, so that `N` is
polynomial in the size of the state). -/
abbrev EPrep : Type :=
  SData × List ℕ × List ℕ × List (List ℕ) × List ℕ × ℕ × ℕ × List Unit × ℕ × ℕ

namespace EPrep

variable (p : EPrep)

/-- The reduced shape data. -/
def sd : SData := p.1
/-- The evaluator data. -/
def dat : List ℕ := p.2.1
/-- The domain sizes (original numbering). -/
def dom : List ℕ := p.2.2.1
/-- The scopes (original numbering). -/
def sc : List (List ℕ) := p.2.2.2.1
/-- The kept constraints (original indices). -/
def kc : List ℕ := p.2.2.2.2.1
/-- The degree bound (unary). -/
def deg : List Unit := p.2.2.2.2.2.2.2.1
/-- The degree bound `D`. -/
def D : ℕ := p.deg.length
/-- The digit width `K`, capped at `KV sd` (on the states of `eSel` the cap is inactive: the field
is `KV sd`). The cap makes `2^K` polynomial in the size of every state, as `IsPolyT` quantifies
over all states. -/
def K : ℕ := min p.2.2.2.2.2.1 (KV p.sd)
/-- The register width `N = K (D − a0 + 1)`, capped at `KV sd · (D + 1)` (inactive on the states
of `eSel`; `D` is unary, so `2^N` is polynomial in the size of every state). -/
def N : ℕ := min p.2.2.2.2.2.2.1 (KV p.sd * (p.D + 1))
/-- The constant exponent `a0`. -/
def a0 : ℕ := p.2.2.2.2.2.2.2.2.1
/-- The free factor `F`. -/
def F : ℕ := p.2.2.2.2.2.2.2.2.2

end EPrep

/-- The selector: an immediate answer or the prepared data. -/
def eSel (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) : List ℕ ⊕ EPrep :=
  match a0 ev b with
  | none => .inl (List.replicate (b.D + 1) 0)
  | some a =>
    if b.D < a then .inl (List.replicate (b.D + 1) 0)
    else if keptC b = [] then .inl ((List.range (b.D + 1)).map fun e => if e = a then freeF b else 0)
    else .inr (redSD b, b.dat, b.dom, b.sc, keptC b, KV (redSD b),
      KV (redSD b) * (b.D - a + 1), b.deg, a, freeF b)

/-! ### The oracle and the interpreter -/

/-- The values of a query `(k', ys)` in the order of the original scope `sc[kc[k']]`: a variable of
domain `≥ 2` reads `ys` at its rank in `effSc`, the others read `0`. -/
def qVals (p : EPrep) (q : UO) : List ℕ :=
  let s := p.sc.getD (p.kc.getD q.1 0) []
  s.map fun x => if 2 ≤ p.dom.getD x 1 then q.2.getD ((effSc p.dom s).countP (· < x)) 0 else 0

/-- The evaluator at a query of the reduced shape. -/
def redEv (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) (q : UO) : Option ℕ :=
  ev p.dat (p.kc.getD q.1 0) (qVals p q)

/-- The oracle answer `2^{K a} mod 2^N` (`0` for `none`; the power guarded by `K a < N`). -/
def eOr (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) (q : UO) : ℕ :=
  match redEv ev p q with
  | none => 0
  | some a => if p.K * a < p.N then 2 ^ (p.K * a) else 0

/-- One instruction (as its numbers `onats i`) on the registers, modulo `2^N`. -/
def execE (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) (regs w : List ℕ) : ℕ :=
  let t := w.headD 0
  let a := regs.getD ((w.drop 1).headD 0) 0
  let b := regs.getD ((w.drop 2).headD 0) 0
  if t = 0 then 0
  else if t = 1 then 1 % 2 ^ p.N
  else if t = 2 then (2 ^ p.N - a % 2 ^ p.N) % 2 ^ p.N
  else if t = 3 then (a + b) % 2 ^ p.N
  else if t = 4 then (a * b) % 2 ^ p.N
  else eOr ev p ((w.drop 1).headD 0, w.drop 2)

/-- The interpreter's state: the prepared data, the instructions left, the registers. -/
abbrev ESt : Type := EPrep × List (List ℕ) × List ℕ

/-- The initial state: decode the emitted numbers. -/
def slpEInit (a : EPrep × List Bool) : ESt :=
  (a.1, (parseInstrs a.1.sd (RingCSP.Group3.decNats a.2).length (RingCSP.Group3.decNats a.2)).map onats, [])

/-- One step: one instruction. -/
def slpEStep (ev : List ℕ → ℕ → List ℕ → Option ℕ) (s : ESt) : ESt :=
  match s.2.1 with
  | [] => s
  | w :: ws => (s.1, ws, s.2.2 ++ [execE ev s.1 s.2.2 w])

/-- Halted when no instruction is left: the last register. -/
def slpEOut (s : ESt) : Option ℕ :=
  if s.2.1 = [] then some (s.2.2.getLastD 0) else none

/-- The interpreter. -/
def slpEM (ev : List ℕ → ℕ → List ℕ → Option ℕ) : Stepped (EPrep × List Bool) ℕ where
  σ := ESt
  init := slpEInit
  step := slpEStep ev
  out := slpEOut

/-- The input word of the emitter. -/
def eWord (p : EPrep) : List Bool := encNats (sdNats p.sd)

/-- Emit, then interpret. -/
def engCore (c1 cp x0 : ℕ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) : Stepped EPrep ℕ :=
  Stepped.bind (Stepped.mapIn eWord (UM c1 cp x0)) (slpEM ev)

/-! ### Extraction and the machine -/

/-- The base-`2^K` digits `0, …, D'` of `Z`. -/
def digitsK (K D' Z : ℕ) : List ℕ := (List.range (D' + 1)).map fun e => Z / 2 ^ (K * e) % 2 ^ K

/-- The coefficients of degree `0, …, D` from the register value. -/
def ePost (q : EPrep × ℕ) : List ℕ :=
  (List.range (q.1.D + 1)).map fun e =>
    if q.1.a0 ≤ e then q.1.F * (digitsK q.1.K (q.1.D - q.1.a0) q.2).getD (e - q.1.a0) 0 else 0

/-- The engine. -/
def engM (c1 cp x0 : ℕ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) : Stepped BCsp (List ℕ) :=
  Stepped.branch (eSel ev) (Stepped.ofFun (id : List ℕ → List ℕ))
    (Stepped.bind (engCore c1 cp x0 ev) (Stepped.ofFun ePost))

/-! ### Semantics on the reduced shape, measure -/

/-- The oracle of the interpreter over `ZMod (2^N)`. -/
def eEnv (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) : UO → ZMod (2 ^ p.N) :=
  fun q => ((eOr ev p q : ℕ) : ZMod (2 ^ p.N))

/-- The reduced shape. -/
def redShape (p : EPrep) : Shape := shapeOfSD p.sd

/-- The constraint functions of the reduced shape (as exponents). -/
def redF (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) : Fns (redShape p) (Option ℕ) :=
  fun c y => redEv ev p (c.val, ysOf (redShape p) c y)

/-- `none ↦ 0`, `some a ↦ 2^{K a}` in a commutative ring. -/
def optPow {R : Type} [CommRing R] (K : ℕ) : Option ℕ → R
  | none => 0
  | some a => 2 ^ (K * a)

/-- The coefficient of `t^e` of the reduced instance. -/
def redCoef (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) (e : ℕ) : ℕ :=
  (Finset.univ.filter fun φ : (redShape p).FullAssign =>
    optSum ((List.finRange (redShape p).m).map fun c => redF ev p c (fun x => φ x)) = some e).card

/-- The measure of the run: `1` for an immediate answer, else `⌈TsqU c S'⌉₊` (`N` is polynomial in
the input, `D` being unary). -/
noncomputable def engLam (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) : ℕ :=
  match eSel ev b with
  | .inl _ => 1
  | .inr p => ⌈TsqU c (redShape p)⌉₊

/-- The width data of the instance: `Σ_{x ∈ sc[k]} log₂ dom x`. -/
noncomputable def bCw (b : BCsp) (k : ℕ) : ℝ :=
  ((b.scope k).map fun x => Real.logb 2 (b.domAt x)).sum

/-- The total width of the instance. -/
noncomputable def bTw (b : BCsp) : ℝ := ((List.range b.m).map (bCw b)).sum

/-! ### A generic table evaluator -/

/-- Split `l` into the pieces `|T| :: T` (fuel `f`). -/
def splitTabs : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, k :: l => l.take k :: splitTabs f (l.drop k)

/-- The binary index `Σ_i 2^i v_i`. -/
def binIdx (vs : List ℕ) : ℕ := vs.foldr (fun v acc => v + 2 * acc) 0

/-- The table evaluator: entry `0` is `none`, entry `a + 1` is `some a`. -/
def tabEv (dat : List ℕ) (k : ℕ) (vs : List ℕ) : Option ℕ :=
  match ((splitTabs dat.length dat).getD k []).getD (binIdx vs) 0 with
  | 0 => none
  | a + 1 => some a

/-! ### Reading the coefficients -/

/-- The least index of a nonzero entry. -/
def firstNZ (l : List ℕ) : Option ℕ := l.findIdx? (· ≠ 0)

/-- The largest index of a nonzero entry. -/
def lastNZ (l : List ℕ) : Option ℕ := (l.reverse.findIdx? (· ≠ 0)).map fun i => l.length - 1 - i

/-- The entrywise sum (the shorter list padded with zeros). -/
def vecAdd : List ℕ → List ℕ → List ℕ
  | [], l => l
  | l, [] => l
  | a :: l, b :: l' => (a + b) :: vecAdd l l'

end RingCSP.Cont
