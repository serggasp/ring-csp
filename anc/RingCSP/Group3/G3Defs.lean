module

public import RingCSP.SpecGroup3
public import RingCSP.Main.MainDefs

@[expose] public section

namespace RingCSP.Group3

open Groundwork RingCSPSpecGroup3 RingCSPSpecUniform RingCSP.Front RingCSP.Main

/-! ### Decoding the bits -/

/-- One step of the decoder: state `(finished numbers as bit lists, current bits, expecting a
bit?)`. On `true` after a number boundary a bit follows; on `false` the number ends. -/
def decStep (st : List (List Bool) × List Bool × Bool) (x : Bool) :
    List (List Bool) × List Bool × Bool :=
  if st.2.2 then (st.1, st.2.1 ++ [x], false)
  else if x then (st.1, st.2.1, true) else (st.1 ++ [st.2.1], [], false)

/-- The numbers of a word `encNats l` (least significant bit first). -/
def decNats (w : List Bool) : List ℕ :=
  (w.foldl decStep ([], [], false)).1.map fun bs => bs.foldr Nat.bit 0

/-! ### Parsing the numbers -/

/-- A constraint: `(scope, number of allowed tuples, allowed tuples flattened)`. -/
abbrev CCon : Type := List ℕ × ℕ × List ℕ

/-- A CSP instance as a tuple `(n, dom, constraints)`. -/
abbrev CT : Type := ℕ × List ℕ × List CCon

/-- The tuple of an instance. -/
def toCT (I : CSPInst) : CT :=
  (I.n, I.dom, I.C.map fun c => (c.scope, c.allowed.length, c.allowed.flatten))

/-- One constraint from the front of `r`, and the rest of `r`. -/
def parseCon (r : List ℕ) : CCon × List ℕ :=
  let ℓ := r.headD 0
  let r1 := r.drop 1
  let r2 := r1.drop ℓ
  let a := r2.headD 0
  let r3 := r2.drop 1
  ((r1.take ℓ, a, r3.take (a * ℓ)), r3.drop (a * ℓ))

/-- `m` constraints from the front of `r` (at most `|r|` rounds, so the loop is polynomial
also on garbage). -/
def parseCons (m : ℕ) (r : List ℕ) : List CCon :=
  ((List.replicate (min m r.length) ()).foldl
    (fun (st : List CCon × List ℕ) (_ : Unit) => (st.1 ++ [(parseCon st.2).1], (parseCon st.2).2))
    ([], r)).1

/-- The parser of `I.nats`. -/
def parseCT (l : List ℕ) : CT :=
  let n := l.headD 0
  let r := (l.drop 1).drop n
  (n, (l.drop 1).take n, parseCons (r.headD 0) (r.drop 1))

/-! ### The translation to a CNF -/

/-- The clause excluding the value `v` on the block of `x`: literals `(b x + i, ¬ bit i of v)`. -/
def blockLits (b x v : ℕ) : List (ℕ × Bool) :=
  (List.range b).map fun i => (b * x + i, !v.testBit i)

/-- The clause excluding the tuple `t` on the scope `sc`. -/
def forbidCl (b : ℕ) (sc t : List ℕ) : List (ℕ × Bool) :=
  (sc.zip t).flatMap fun p => blockLits b p.1 p.2

/-- All tuples of length `ℓ` over `[0, 2^b)`. -/
def tuples (b : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | ℓ + 1 => (List.range (2 ^ b)).flatMap fun v => (tuples b ℓ).map (v :: ·)

/-- `tuples b ℓ` for `ℓ ≤ r`, as a constant table; `[]` for `ℓ > r`. -/
def tupsOf (b r ℓ : ℕ) : List (List ℕ) :=
  ((List.range (r + 1)).map (tuples b)).getD ℓ []

/-- Is `t` among the `a` allowed tuples of length `ℓ` listed in `ent`? (`ℓ = 0`: is `a > 0`?) -/
def memA (ℓ a : ℕ) (ent t : List ℕ) : Bool :=
  if ℓ = 0 then decide (0 < a)
  else ((List.range (min a ent.length)).map fun i => (ent.drop (i * ℓ)).take ℓ).contains t

/-- The domain clauses. -/
def domCls (b : ℕ) (dom : List ℕ) : RCNF :=
  (List.range dom.length).flatMap fun x =>
    ((List.range (2 ^ b)).filter fun v => dom.getD x 0 ≤ v).map (blockLits b x)

/-- The clauses of one constraint. -/
def conCls (b r : ℕ) (c : CCon) : RCNF :=
  ((tupsOf b r c.1.length).filter fun t => !memA c.1.length c.2.1 c.2.2 t).map (forbidCl b c.1)

/-- The translation: `(number of Boolean variables, CNF)`. -/
def transl (b r : ℕ) (p : CT) : ℕ × RCNF :=
  (b * p.2.1.length, domCls b p.2.1 ++ p.2.2.flatMap (conCls b r))

/-- The CNF of an instance. -/
def psiOf (b r : ℕ) (I : CSPInst) : RCNF := (transl b r (toCT I)).2

/-- The value of the block of `x` under `a`. -/
def blkVal (b : ℕ) (a : ℕ → Bool) (x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range b, if a (b * x + i) then 2 ^ i else 0

/-! ### The machine -/

/-- The input of the walk computed from the word. -/
def g3In (b r : ℕ) (w : List Bool) : ℕ × RCNF := transl b r (parseCT (decNats w))

/-- The selector: `0` if some clause is empty, otherwise the walk at precision `s`. -/
def g3Sel (b r s : ℕ) (w : List Bool) : ℕ ⊕ SIn :=
  bif (g3In b r w).2.any List.isEmpty then .inl 0
  else .inr (spIn s (g3In b r w).1 (g3In b r w).2)

/-- The counting machine for CSP instances (`b` bits per variable, arity `≤ r`, precision `s`). -/
def g3M (b r s : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.branch (g3Sel b r s) (Stepped.ofFun id) (walkT (b * r))) RingCSPSpec.natWord

/-! ### Measures of the walk on an arbitrary formula -/

/-- The largest leaf measure `2 · tsz (leafRoot G')` over the leaves of the walk on `ψ`. -/
def tLeafR (k s n : ℕ) (ψ : RCNF) : ℕ :=
  ((spLeaves k s n ψ).map fun y => 2 * RingCSP.Alg.tsz (RingCSP.Alg.leafRoot (leafC y))).foldr max 0

/-- The number of steps of the walk on `ψ`. -/
def walkTR (k s n : ℕ) (ψ : RCNF) : ℕ := (spLeaves k s n ψ).length * (tLeafR k s n ψ + 4)

end RingCSP.Group3
