module

public import RingCSP.SpecCosts
public import RingCSP.Group3W.WideDefs

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

/-! ### Parsing `PInst.nats` -/

/-- A constraint as a pair `(scope, table)`. -/
abbrev PCon : Type := List ℕ × List PVal

/-- An instance as a tuple `(n, W, clauses, constraints)`. -/
abbrev PT : Type := ℕ × ℕ × List (List (ℕ × Bool)) × List PCon

/-- The tuple of an instance. -/
def toPT (I : PInst) : PT := (I.n, I.W, I.F, I.C.map fun c => (c.scope, c.table))

/-- The numbers of a tuple (the layout of `PInst.nats`). -/
def ptNats (x : PT) : List ℕ :=
  List.replicate x.1 1 ++ [0] ++ List.replicate x.2.1 1 ++ [0, x.2.2.1.length] ++
    (x.2.2.1.map fun cl => cl.length :: cl.map fun l => 2 * l.1 + if l.2 then 1 else 0).flatten ++
    [x.2.2.2.length] ++
    (x.2.2.2.map fun c => c.1.length :: c.1 ++
      (c.2.map fun p => p.length ::
        (p.map fun tm => tm.1 ++ [if tm.2 < 0 then 1 else 0, tm.2.natAbs]).flatten).flatten).flatten

/-- One term from the front of `r`: `s` exponents, sign, absolute value; and the rest. -/
def parseTerm (s : ℕ) (r : List ℕ) : (List ℕ × ℤ) × List ℕ :=
  ((r.take s, RingCSP.Group3W.zOf (r.getD s 0) (r.getD (s + 1) 0)), r.drop (s + 2))

/-- One value: its number of terms, then the terms (at most `|r|` rounds). -/
def parsePVal (s : ℕ) (r : List ℕ) : PVal × List ℕ :=
  RingCSP.Group3W.loopP (parseTerm s) (r.headD 0) (r.drop 1)

/-- One constraint: scope size `ℓ`, the scope, `2^ℓ` values (the exponent cut at the length of
the rest). -/
def parsePCon (s : ℕ) (r : List ℕ) : PCon × List ℕ :=
  let ℓ := r.headD 0
  let r1 := r.drop 1
  let r2 := r1.drop ℓ
  let tb := RingCSP.Group3W.loopP (parsePVal s) (2 ^ min ℓ r2.length) r2
  ((r1.take ℓ, tb.1), tb.2)

/-- The parser of `PInst.nats` (`n` and `W` are the lengths of the two leading runs of `1`s). -/
def parseP (s : ℕ) (l : List ℕ) : PT :=
  let n := (l.takeWhile (· == 1)).length
  let r0 := l.drop (n + 1)
  let W := (r0.takeWhile (· == 1)).length
  let r := r0.drop (W + 1)
  let pF := RingCSP.Group3W.loopP RingCSP.Group3W.parseCl (r.headD 0) (r.drop 1)
  (n, W, pF.1, (RingCSP.Group3W.loopP (parsePCon s) (pF.2.headD 0) (pF.2.drop 1)).1)

/-! ### Kronecker substitution -/

/-- The Kronecker index `Σ_{i<s} min(e_i, W) (D+1)^i` of an exponent list. -/
def kidx (s D W : ℕ) (l : List ℕ) : ℕ :=
  ((List.range s).map fun i => min (l.getD i 0) W * (D + 1) ^ i).sum

/-- The Kronecker image of a value: `Σ_terms coef · 2^{β · kidx}`. -/
def kronInt (s β D W : ℕ) (p : PVal) : ℤ :=
  (p.map fun tm => tm.2 * 2 ^ (β * kidx s D W tm.1)).sum

/-- The point of the substitution: `t_{i+1} ↦ 2^{β (D+1)^i}`. -/
def kpt (s β D : ℕ) : Fin s → ℤ := fun i => 2 ^ (β * (D + 1) ^ (i : ℕ))

/-- The digit width for the input word `w`. -/
def kβ (s : ℕ) (w : List Bool) : ℕ := (s + 2) * (w.length + 1) ^ 2

/-- The integer instance as a tuple of `RingCSP.Group3W.WT`, with `D = mW`. -/
def kronWT (s β : ℕ) (x : PT) : RingCSP.Group3W.WT :=
  (x.1, x.2.2.1,
    x.2.2.2.map fun c => (c.1, c.2.map (kronInt s β (x.2.2.2.length * x.2.1) x.2.1)))

/-- The numbers of a `WT` (the layout of `WInst.nats`). -/
def wtNats (y : RingCSP.Group3W.WT) : List ℕ :=
  List.replicate y.1 1 ++ [0, y.2.1.length] ++
    (y.2.1.map fun cl => cl.length :: cl.map fun l => 2 * l.1 + if l.2 then 1 else 0).flatten ++
    [y.2.2.length] ++
    (y.2.2.map fun c => c.1.length :: c.1 ++
      (c.2.map fun z => [if z < 0 then 1 else 0, z.natAbs]).flatten).flatten

/-- The preprocessing: the word of the integer instance. -/
def preC (s : ℕ) (w : List Bool) : List Bool :=
  encNats (wtNats (kronWT s (kβ s w) (parseP s (RingCSP.Group3.decNats w))))

/-- The integer instance of `I` (for the statements). -/
def kronI (s β : ℕ) (I : PInst) : WInst :=
  { n := I.n, F := I.F,
    C := I.C.map fun c => ⟨c.scope, c.table.map (kronInt s β I.deg I.W)⟩ }

/-! ### Postprocessing -/

/-- The integer of an `intWord`: sign bit, then the bits (least significant first). -/
def ofBitsZ : List Bool → ℤ
  | [] => 0
  | b :: bs => if b then -((bs.foldr Nat.bit 0 : ℕ) : ℤ) else ((bs.foldr Nat.bit 0 : ℕ) : ℤ)

/-- The offset `Σ_{r<K} 2^{β-1} 2^{βr}` that makes the balanced digits nonnegative. -/
def hOff (β K : ℕ) : ℕ := ((List.range K).map fun r => 2 ^ (β - 1) * 2 ^ (β * r)).sum

/-- The `K` balanced base-`2^β` digits of `z` (in `[-2^{β-1}, 2^{β-1})`). -/
def digitsZ (β K : ℕ) (z : ℤ) : List ℤ :=
  (List.range K).map fun r =>
    ((((z + hOff β K).toNat / 2 ^ (β * r)) % 2 ^ β : ℕ) : ℤ) - 2 ^ (β - 1)

/-- Sign bit and absolute value. -/
def signAbs (z : ℤ) : List ℕ := [if z < 0 then 1 else 0, z.natAbs]

/-- The postprocessing, on the input word and the output of `wdM`. -/
def postC (s : ℕ) (p : List Bool × List Bool) : List Bool :=
  let x := parseP s (RingCSP.Group3.decNats p.1)
  encNats ((digitsZ (kβ s p.1) ((x.2.2.2.length * x.2.1 + 1) ^ s) (ofBitsZ p.2)).flatMap signAbs)

/-! ### The machine for `cor:costs` -/

/-- The machine for `cor:costs` (`s` indeterminates, inner width `k'`, precision `s₀`). -/
def costM (s k' s₀ : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.bind (Stepped.mapIn (preC s) (RingCSP.Group3W.wdM k' s₀)) (Stepped.ofFun (postC s))

/-! ### `cor:linear-constraints`(a) -/

/-- Column `i` of the matrix: `a_{0,i}, …, a_{s-1,i}`. -/
def colL (s : ℕ) (a : List (List ℕ)) (i : ℕ) : List ℕ := (List.range s).map fun j => (a.getD j []).getD i 0

/-- The `cor:costs` constraints of a linear instance: scope `[i]`, table `[1, t^{a_{·,i}}]`. -/
def linCons (s n : ℕ) (a : List (List ℕ)) : List PCon :=
  (List.range n).map fun i => ([i], [[(List.replicate s 0, 1)], [(colL s a i, 1)]])

/-- The `cor:costs` instance of a linear instance. -/
def toPInst (s : ℕ) (I : LInst) : PInst :=
  { n := I.n, W := I.W, F := I.F,
    C := (linCons s I.n I.a).map fun c => ⟨c.1, c.2⟩ }

/-- The parser of `LInst.nats`: `(n, W, F, a)` (the matrix: `s` rows of `n` numbers). -/
def parseL (s : ℕ) (l : List ℕ) : ℕ × ℕ × List (List (ℕ × Bool)) × List (List ℕ) :=
  let n := (l.takeWhile (· == 1)).length
  let r0 := l.drop (n + 1)
  let W := (r0.takeWhile (· == 1)).length
  let r := r0.drop (W + 1)
  let pF := RingCSP.Group3W.loopP RingCSP.Group3W.parseCl (r.headD 0) (r.drop 1)
  (n, W, pF.1, (List.range s).map fun j => (pF.2.drop (j * n)).take n)

/-- The tuple of the `cor:costs` instance of a parsed linear instance. -/
def linPT (s : ℕ) (x : ℕ × ℕ × List (List (ℕ × Bool)) × List (List ℕ)) : PT :=
  (x.1, x.2.1, x.2.2.1, linCons s x.1 x.2.2.2)

/-- The preprocessing of (a): the word of the `cor:costs` instance. -/
def preA (s : ℕ) (w : List Bool) : List Bool :=
  encNats (ptNats (linPT s (parseL s (RingCSP.Group3.decNats w))))

/-- The numbers at the odd positions (the absolute values of sign/absolute-value pairs). -/
def oddPos (l : List ℕ) : List ℕ := (List.range (l.length / 2)).map fun r => l.getD (2 * r + 1) 0

/-- The postprocessing of (a): drop the sign bits. -/
def postA (w : List Bool) : List Bool := encNats (oddPos (RingCSP.Group3.decNats w))

/-- The machine for `cor:linear-constraints`(a). -/
def linM (s k' s₀ : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn (preA s) (costM s k' s₀)) postA

end RingCSP.Costs
