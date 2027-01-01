module

public import RingCSP.Sparse3.HMDefs
public import RingCSP.SpecOaiSparsify

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork RingCSPSpecOaiSparsify RingCSPSpecSparsify2 RingCSP.Sparse2

/-- The literal of the number `m` (inverse of `litNat`). -/
def natLit (m : ℕ) : Lit := (m / 2, m % 2 == 1)

/-- The complementary literal's number. -/
def negL (m : ℕ) : ℕ := if m % 2 = 0 then m + 1 else m - 1

/-- `E` contains two complementary literals. -/
def complL (e : List ℕ) : Bool := e.any fun m => e.contains (negL m)

/-- The literal hypergraph: the clauses, then the pairs `{2v, 2v+1}`, `v < n`. -/
def litHG (n : ℕ) (F : CNF) : List (List ℕ) :=
  (F.map fun C => C.map litNat) ++ (List.range n).map fun v => [2 * v, 2 * v + 1]

/-- `litHG` with the range from the pad (equal to `litHG` if `n ≤ |pad|`). -/
def litHGP (pad : List Unit) (n : ℕ) (F : CNF) : List (List ℕ) :=
  (F.map fun C => C.map litNat) ++ (rangeP pad n).map fun v => [2 * v, 2 * v + 1]

/-- The formula of the pair `(S', H')`. -/
def cnfOfPair (x : List ℕ × List (List ℕ)) : CNF :=
  x.1.map (fun m => [natLit (negL m)]) ++ (x.2.filter fun e => !complL e).map fun e => e.map natLit

/-- The input formula, normalised: clauses as increasing lists of literal numbers, tautologies
dropped, repetitions removed. -/
def normF (F : CNF) : CNF :=
  (hdedup ((F.map fun C => canonL (C.map litNat)).filter fun e => !complL e)).map
    fun e => e.map natLit

/-- **The list of `LemLemmaAFromHS`** for `k`, `n`, `t` (`ε = 2^{-t}`) and `F`. -/
def lemAList (k n t : ℕ) (F : CNF) : List CNF :=
  if n < k then [normF F]
  else if F.contains [] then []
  else (hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F)).map cnfOfPair

/-- The input `(t, i, n, F)`. -/
abbrev AIn : Type := ℕ × ℕ × ℕ × CNF

/-- Decode `encNats (t :: i :: cnfNats n F)`. -/
def aDec (x : List Bool) : AIn :=
  let l := RingCSP.Group3.decNats x
  (l.headD 0, l.getD 1 0, l.getD 2 0, (parseHG (l.drop 3)).map fun e => e.map natLit)

/-- The three cases: `n < k`; the empty clause; the sparsification. -/
def aCase (k : ℕ) (z : AIn) : AIn ⊕ (AIn ⊕ AIn) :=
  if z.2.2.1 < k then .inl z else if z.2.2.2.contains [] then .inr (.inl z) else .inr (.inr z)

/-- The case `n < k`: the normalised formula for `i = 0`. -/
def aSmall (z : AIn) : List ℕ := cnfOptNats z.2.2.1 (if z.2.1 = 0 then some (normF z.2.2.2) else none)

/-- The input of `hsCoreM` from the input and the pad. -/
def aHsIn (k : ℕ) (q : AIn × List Unit) : HsIn :=
  (2 * q.1.2.2.1, k, pow2P q.2 (q.1.1 + 1), q.1.2.1, litHGP q.2 q.1.2.2.1 q.1.2.2.2)

/-- The translation of the pair. -/
def aOut (k : ℕ) (q : (AIn × List Unit) × Option (List ℕ × List (List ℕ))) : List ℕ :=
  cnfOptNats q.1.1.2.2.1 (q.2.map cnfOfPair)

/-- The sparsification case: pad, `hsCoreM`, translation. -/
def aBigM (k : ℕ) : Stepped AIn (List ℕ) :=
  Stepped.bind (RingCSP.Cont.Pack.unaryM fun z : AIn => z.2.2.1 + z.1 + 2)
    (Stepped.bind (Stepped.mapIn (aHsIn k) hsCoreM) (Stepped.ofFun (aOut k)))

/-- **The machine of `LemLemmaAFromHS`** for `k`. -/
def lemAM (k : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut
    (Stepped.mapIn aDec
      (Stepped.branch (aCase k) (Stepped.ofFun aSmall)
        (Stepped.branch id (Stepped.ofFun fun _ : AIn => ([] : List ℕ)) (aBigM k))))
    RingCSPSpecUniform.encNats

end RingCSP.Sparse3
