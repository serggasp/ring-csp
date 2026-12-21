module

public import RingCSP.Circ.Defs
public import RingCSP.Cont.EKron
public import RingCSP.Unif.UPDefs

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecHamSparse RingCSP.Unif RingCSP.Value RingCSP.Cont
  Groundwork

/-! ### The data of `φ` -/

/-- The reduction list of `φ`: `t^d ≡ Σ_i red_i t^i`. -/
noncomputable def redOf (φ : Polynomial ℤ) : List ℤ :=
  (List.range φ.natDegree).map fun i => -(φ.coeff i)

/-- The coordinate list of `1` (length `d`). -/
def oneCoords (d : ℕ) : List ℤ := if d = 0 then [] else 1 :: List.replicate (d - 1) 0

/-- Pad a coordinate list with zeros to length `d` (and cut it at `d`). -/
def padTo (d : ℕ) (l : List ℤ) : List ℤ := (l ++ List.replicate d 0).take d

/-- The convolution of two coefficient lists. -/
def convZ (a b : List ℤ) : List ℤ :=
  (List.range (a.length + b.length)).map fun e =>
    ((List.range (e + 1)).map fun i => a.getD i 0 * b.getD (e - i) 0).sum

/-- One reduction step: replace the top coefficient `a t^{L−1}` by `a t^{L−1−d} Σ_i red_i t^i`. -/
def redStep (d : ℕ) (red : List ℤ) (l : List ℤ) : List ℤ :=
  let a := (l.getLast?).getD 0
  let l' := l.dropLast
  let s := l'.length - d
  (List.range l'.length).map fun e =>
    l'.getD e 0 + (if s ≤ e then a * red.getD (e - s) 0 else 0)

/-- Reduce modulo `φ` (fuel `f`). -/
def redPoly (d : ℕ) (red : List ℤ) : ℕ → List ℤ → List ℤ
  | 0, l => padTo d l
  | f + 1, l => if l.length ≤ d then padTo d l else redPoly d red f (redStep d red l)

/-- Reduce modulo `φ`: a coordinate list of length exactly `d`. -/
def redPolyF (d : ℕ) (red : List ℤ) (l : List ℤ) : List ℤ := redPoly d red (l.length + 1) l

/-- The product in `ℤ[t]/(φ)` of two coordinate lists. -/
def mulRed (d : ℕ) (red : List ℤ) (a b : List ℤ) : List ℤ := redPolyF d red (convZ a b)

/-! ### Parsing -/

/-- The inverse of `zcode`. -/
def zdecC (a : ℕ) : ℤ := if a % 2 = 0 then (a / 2 : ℕ) else -(((a + 1) / 2 : ℕ) : ℤ)

/-- Cut a list into pieces of `s` numbers (fuel `f`). -/
def chunks (s : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, l => l.take s :: chunks s f (l.drop s)

/-- One entry: `d` pairs `zcode num, den`. -/
def decEntry (d : ℕ) (l : List ℕ) : List (ℤ × ℕ) :=
  (chunks 2 d l).map fun p => (zdecC (p.getD 0 0), p.getD 1 1)

/-- The number of numbers taken by the entries of a gate of arity `k`, the exponent clamped by the
length `L` of the rest (inactive on well-formed inputs). -/
def entCnt (d k L : ℕ) : ℕ := 4 ^ min k (Nat.log 2 L + 1) * (2 * d)

/-- The gates (fuel `f`, `g` gates left). -/
def parseGates (d : ℕ) : ℕ → ℕ → List ℕ → List (Gate (List (ℤ × ℕ)))
  | 0, _, _ => []
  | _ + 1, 0, _ => []
  | f + 1, g + 1, l =>
    let k := l.headD 0
    let qs := (l.drop 1).take k
    let rest := l.drop (1 + k)
    let cnt := entCnt d k rest.length
    ⟨qs, (chunks (2 * d) (f + 1) (rest.take cnt)).map (decEntry d)⟩ ::
      parseGates d f g (rest.drop cnt)

/-- The parsed instance of part `it:circ-exact`, from the number list. -/
def cParseL (d : ℕ) (l : List ℕ) : Circ (List (ℤ × ℕ)) :=
  ⟨l.headD 0, ((l.drop 2).take (l.headD 0)).map fun b => b == 1,
    ((l.drop (2 + l.headD 0)).take (l.headD 0)).map fun b => b == 1,
    parseGates d (l.length + 1) ((l.drop 1).headD 0) (l.drop (2 + 2 * l.headD 0))⟩

/-- The parsed instance, from the input word. -/
def cParse (d : ℕ) (w : List Bool) : Circ (List (ℤ × ℕ)) :=
  cParseL d (RingCSP.Group3.decNats w)

/-! ### Scaling and parameters -/

/-- The product of the denominators of all coordinates of all entries of a gate (at least `1`). -/
def qden (g : Gate (List (ℤ × ℕ))) : ℕ :=
  max 1 ((g.mat.flatMap fun e => e.map Prod.snd).prod)

/-- The entry `e` scaled by `q`: integer coordinates when every denominator divides `q`. -/
def scaleE (q : ℕ) (e : List (ℤ × ℕ)) : List ℤ :=
  e.map fun p => p.1 * ((q / max 1 p.2 : ℕ) : ℤ)

/-- The output denominator `q_1 ⋯ q_m`. -/
def Dden (C : Circ (List (ℤ × ℕ))) : ℕ :=
  ((List.range C.gates.length).map fun j => qden (gateAt C j)).prod

/-- The total bit length of the parsed numerators and denominators. -/
def Apar (C : Circ (List (ℤ × ℕ))) : ℕ :=
  (C.gates.flatMap fun g =>
    g.mat.flatMap fun e => e.map fun p => Nat.size p.1.natAbs + Nat.size p.2).sum

/-- The digit width `K`. -/
def Kpar (d : ℕ) (C : Circ (List (ℤ × ℕ))) : ℕ :=
  2 * nSeg C + C.gates.length * (Apar C + Nat.size (d + 1)) + 4

/-- The degree bound `D = m(d − 1)`. -/
def Dpar (d : ℕ) (C : Circ (List (ℤ × ℕ))) : ℕ := C.gates.length * (d - 1)

/-! ### Tables -/

/-- The Kronecker packing of integer coordinates, as a residue in `[0, 2^N)`. -/
def packZ (K N : ℕ) (l : List ℤ) : ℕ :=
  (((l.mapIdx fun i a => a * 2 ^ (K * i)).sum) % (2 ^ N : ℤ)).toNat

/-- The assignment whose bit at the variable `x` is the bit of `v` at the rank of `x` in `vs`. -/
def asgV (vs : List ℕ) (v : ℕ) : ℕ → Bool := fun x => decide (v / 2 ^ vs.idxOf x % 2 = 1)

/-- The integer coordinates of constraint `c` at the segment assignment `σ`: the scaled gate
entry, or the coordinates of `1` or `0` for the boundary constraints. -/
def cValZ (d : ℕ) (C : Circ (List (ℤ × ℕ))) (c : ℕ) (σ : ℕ → Bool) : List ℤ :=
  if c < (keptG C).length then
    scaleE (qden (gateAt C ((keptG C).getD c 0)))
      ((gateAt C ((keptG C).getD c 0)).mat.getD
        (locOut C ((keptG C).getD c 0) σ * (gateAt C ((keptG C).getD c 0)).dim +
          locIn C ((keptG C).getD c 0) σ) [])
  else if c < (keptG C).length + (actQ C).length then
    (if σ (segBase C ((actQ C).getD (c - (keptG C).length) 0)) =
      C.x.getD ((actQ C).getD (c - (keptG C).length) 0) false then oneCoords d
    else List.replicate d 0)
  else
    (if σ (segBase C ((actQ C).getD (c - (keptG C).length - (actQ C).length) 0) +
        tcnt C ((actQ C).getD (c - (keptG C).length - (actQ C).length) 0)) =
      C.y.getD ((actQ C).getD (c - (keptG C).length - (actQ C).length) 0) false then oneCoords d
    else List.replicate d 0)

/-- The tables: one per constraint, its packed values at all assignments of its scope, the scope
length clamped at `L` (inactive on well-formed inputs). -/
def cTab (d K N L : ℕ) (C : Circ (List (ℤ × ℕ))) : List (List ℕ) :=
  (List.range (cSDn C).m).map fun c =>
    (List.range (2 ^ min ((cSDn C).scope c).length L)).map fun v =>
      packZ K N (cValZ d C c (asgV ((cSDn C).scope c) v))

/-- The product of the scaled entries of the arity-`0` gates, modulo `φ`. -/
def gNumOf (d : ℕ) (red : List ℤ) (C : Circ (List (ℤ × ℕ))) : List ℤ :=
  (((List.range C.gates.length).filter fun j => (gateAt C j).qubits.isEmpty).foldl
    (fun acc j => mulRed d red acc (padTo d (scaleE (qden (gateAt C j))
      ((gateAt C j).mat.getD 0 [])))) (oneCoords d))

/-- The parsed form of a circuit with rational coordinates: numerator and denominator of every
coordinate (Lean's `ℚ` is in lowest terms). -/
def toParsed (C : Circ (List ℚ)) : Circ (List (ℤ × ℕ)) :=
  C.map fun l => l.map fun q => (q.num, q.den)

/-- The scaling factor of constraint `c`: `q_j` for the constraint of gate `j`, `1` for a boundary
constraint. -/
def qdenC (C : Circ (List (ℤ × ℕ))) (c : ℕ) : ℕ :=
  if c < (keptG C).length then qden (gateAt C ((keptG C).getD c 0)) else 1

/-- The integer partition function of the segment instance: a polynomial of degree at most
`Dpar d C` whose coefficients are smaller than `2^{Kpar d C − 2}` in absolute value. -/
noncomputable def cPartZ (d : ℕ) (C : Circ (List (ℤ × ℕ))) : Polynomial ℤ :=
  partitionFn (cShape C) (Polynomial ℤ) fun c y => polyOf (cValZ d C c.val (asgOf C c y))

/-! ### The prepared data -/

/-- Every entry has at most `d` coordinates. -/
def CoordsOK (d : ℕ) (C : Circ (List (ℤ × ℕ))) : Prop :=
  ∀ j < C.gates.length, ∀ e ∈ (gateAt C j).mat, e.length = d

/-- `(sd, tab, K in unary, D in unary, gNum as `zcode`, den)`. -/
abbrev CPrep : Type := SData × List (List ℕ) × List Unit × List Unit × List ℕ × ℕ

namespace CPrep

variable (p : CPrep)

/-- The shape data. -/
def sd : SData := p.1
/-- The tables. -/
def tab : List (List ℕ) := p.2.1
/-- The digit width. -/
def K : ℕ := p.2.2.1.length
/-- The degree bound. -/
def D : ℕ := p.2.2.2.1.length
/-- The register width `N = K(D + 1)`. -/
def N : ℕ := p.K * (p.D + 1)
/-- The coordinates of the folded scalars (stored as `zcode`, so that the field is a list of
natural numbers and `CPrep` is encodable). -/
def gNum : List ℤ := p.2.2.2.2.1.map zdecC
/-- The output denominator. -/
def den : ℕ := p.2.2.2.2.2

end CPrep

/-- The selector: an immediate answer or the prepared data. -/
def cSel (d : ℕ) (red : List ℤ) (w : List Bool) : List Bool ⊕ CPrep :=
  let C := cParse d w
  if !idleOK C then .inl (exactOutput (List.replicate d 0) 1)
  else if (actQ C).isEmpty then .inl (exactOutput (gNumOf d red C) (Dden C))
  else
    .inr (cSDn C, cTab d (Kpar d C) (Kpar d C * (Dpar d C + 1))
      (2 * Nat.log 2 (w.length + 2) + 2) C,
      List.replicate (Kpar d C) (), List.replicate (Dpar d C) (),
      (gNumOf d red C).map zcode, Dden C)

/-- The input word of the emitter. -/
def cWord (p : CPrep) : List Bool := encNats (sdNats p.sd)

/-! ### The interpreter -/

/-- The oracle: a table lookup. -/
def cOr (p : CPrep) (q : UO) : ℕ := (p.tab.getD q.1 []).getD (binIdx q.2) 0 % 2 ^ p.N

/-- The oracle of the interpreter over `ZMod (2^N)`. -/
def cEnv (p : CPrep) : UO → ZMod (2 ^ p.N) := fun q => ((cOr p q : ℕ) : ZMod (2 ^ p.N))

/-- One instruction (as its numbers `onats i`) on the registers, modulo `2^N`. -/
def execC (p : CPrep) (regs w : List ℕ) : ℕ :=
  let t := w.headD 0
  let a := regs.getD ((w.drop 1).headD 0) 0
  let b := regs.getD ((w.drop 2).headD 0) 0
  if t = 0 then 0
  else if t = 1 then 1 % 2 ^ p.N
  else if t = 2 then (2 ^ p.N - a % 2 ^ p.N) % 2 ^ p.N
  else if t = 3 then (a + b) % 2 ^ p.N
  else if t = 4 then (a * b) % 2 ^ p.N
  else cOr p ((w.drop 1).headD 0, w.drop 2)

/-- The interpreter's state: the prepared data, the instructions left, the registers. -/
abbrev CSt : Type := CPrep × List (List ℕ) × List ℕ

/-- The initial state: decode the emitted numbers. -/
def slpCInit (a : CPrep × List Bool) : CSt :=
  (a.1, (parseInstrs a.1.sd (RingCSP.Group3.decNats a.2).length (RingCSP.Group3.decNats a.2)).map onats, [])

/-- One step: one instruction. -/
def slpCStep (s : CSt) : CSt :=
  match s.2.1 with
  | [] => s
  | w :: ws => (s.1, ws, s.2.2 ++ [execC s.1 s.2.2 w])

/-- Halted when no instruction is left: the last register. -/
def slpCOut (s : CSt) : Option ℕ :=
  if s.2.1 = [] then some (s.2.2.getLastD 0) else none

/-- The interpreter. -/
def slpCM : Stepped (CPrep × List Bool) ℕ where
  σ := CSt
  init := slpCInit
  step := slpCStep
  out := slpCOut

/-! ### Extraction and the machine -/

/-- The shift that makes the signed digits nonnegative: `Σ_{e ≤ D} 2^{K−2+Ke}`. -/
def shiftC (K D : ℕ) : ℕ := ((List.range (D + 1)).map fun e => 2 ^ (K - 2 + K * e)).sum

/-- The signed base-`2^K` digits `0, …, D` of `Z`. -/
def signedDigits (K D N Z : ℕ) : List ℤ :=
  (digitsK K D ((Z + shiftC K D) % 2 ^ N)).map fun u => (u : ℤ) - 2 ^ (K - 2)

/-- The output: the coordinates of `gNum · Σ_e c_e t^e` modulo `φ`, over the denominator. -/
def cPost (d : ℕ) (red : List ℤ) (q : CPrep × ℕ) : List Bool :=
  exactOutput (mulRed d red q.1.gNum (signedDigits q.1.K q.1.D q.1.N q.2)) q.1.den

/-- The machine of part `it:circ-exact`. -/
def cirM (c1 cp x0 d : ℕ) (red : List ℤ) : Stepped (List Bool) (List Bool) :=
  Stepped.branch (cSel d red) (Stepped.ofFun (id : List Bool → List Bool))
    (Stepped.bind (Stepped.bind (Stepped.mapIn cWord (UM c1 cp x0)) slpCM)
      (Stepped.ofFun (cPost d red)))

/-- The measure of the run. -/
noncomputable def cirLam (c : ℝ) (d : ℕ) (red : List ℤ) (w : List Bool) : ℕ :=
  match cSel d red w with
  | .inl _ => 1
  | .inr _ => ⌈TsqU c (cShape (cParse d w))⌉₊

/-! ### Part `it:circ-approx` -/

/-- One halving step of the dyadic fraction `x / D` (`D` a power of `2`, the fraction in lowest
terms): the value is divided by `2`, cancelling a factor `2` of `x` when there is one. -/
def dyStep (s : ℤ × ℕ) : ℤ × ℕ :=
  if s.1 = 0 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2) else (s.1, 2 * s.2)

/-- `ratNats (a / 2^{|pad|})`, computed by `|pad|` halving steps from `a / 1`. -/
def dyNats (a : ℤ) (pad : List Unit) : List ℕ :=
  let r := pad.foldl (fun s _ => dyStep s) (a, 1)
  [zcode r.1, r.2]

/-- The coordinates `a/2^q`, `a'/2^q` (`q` the length of the pad) of a parsed approximate entry,
as `zcode num, den`. -/
def bEntryU (pad : List Unit) (e : List (ℤ × ℕ)) : List ℕ :=
  dyNats (e.getD 0 (0, 0)).1 pad ++ dyNats (zdecC (e.getD 0 (0, 0)).2) pad

/-- The precision `p` of the input word of part (b) (the second number). -/
def bPadLen (w : List Bool) : ℕ := ((RingCSP.Group3.decNats w).drop 1).headD 0

/-- Grow the pad of length `p`, one cell per step. -/
def bPadLoop : Stepped (List Bool) (List Unit) :=
  Stepped.foldRange bPadLen (Stepped.ofFun fun _ : List Bool × ℕ => ())
    (fun acc _ _ => () :: acc) (fun _ => [])

/-- The transducer: drop `s` and `p`, read the rounded circuit, and write the `exactInput` of the
circuit over `ℚ(i)` with the entries divided by `2^{|pad|}`. -/
def bTransU (a : List Bool × List Unit) : List Bool :=
  let l := RingCSP.Group3.decNats a.1
  let A := cParseL 1 (l.drop 2)
  encNats (A.nats (bEntryU a.2))

/-- The circuit over `ℚ(i)` that the transducer writes: the entries `(a + i a')/2^p` as their two
rational coordinates. -/
def bCirc (p : ℕ) (A : Circ (ℤ × ℤ)) : Circ (List ℚ) :=
  A.map fun a => [(a.1 : ℚ) / 2 ^ p, (a.2 : ℚ) / 2 ^ p]

/-- The machine of part `it:circ-approx`: the pad, then the machine of part (a) for
`φ = t^2 + 1` behind the transducer. -/
def cirBM (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.bind bPadLoop (Stepped.mapIn bTransU (cirM c1 cp x0 2 [-1, 0]))

end RingCSP.Circ
