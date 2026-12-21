module

public import RingCSP.WFree.WAppDefs
public import RingCSP.ContSp.AppSDefs

@[expose] public section

namespace RingCSP.SpaceLogW

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.SC RingCSP.ContSp
  RingCSP.WFree

/-! ### Pad -/

/-- The pad length `(n+1)(m+1)`. -/
def scwPadLen (t : SCT) : ℕ := (t.1 + 1) * (t.2.2.1.length + 1)

/-- Grow the pad, one cell per step. -/
def scwPadLoop : Stepped SCT (List Unit) :=
  Stepped.foldRange scwPadLen (Stepped.ofFun fun _ : SCT × ℕ => ()) (fun acc _ _ => () :: acc)
    (fun _ => [])

/-! ### One count -/

/-- A count query `(t, J, Y, r, a, q)`: the instance, the list `J` of set indices, the list `Y`
of elements to cover, the size `r`, the weight `a`, the prime `q`. -/
abbrev CntQ : Type := SCT × List ℕ × List ℕ × ℕ × ℕ × ℕ

namespace CntQ

/-- The instance. -/
def t (Q : CntQ) : SCT := Q.1
/-- The set indices. -/
def J (Q : CntQ) : List ℕ := Q.2.1
/-- The elements to cover. -/
def Y (Q : CntQ) : List ℕ := Q.2.2.1
/-- The number of sets. -/
def r (Q : CntQ) : ℕ := Q.2.2.2.1
/-- The weight. -/
def a (Q : CntQ) : ℕ := Q.2.2.2.2.1
/-- The prime. -/
def q (Q : CntQ) : ℕ := Q.2.2.2.2.2
/-- The digit count `K = |J| + 1`. -/
def K (Q : CntQ) : ℕ := Q.J.length + 1
/-- The modulus `q^K`. -/
def M (Q : CntQ) : ℕ := Q.q ^ Q.K

end CntQ

/-- `[y^r] Π_{j ∈ js} (1 + y T^{w j}) mod M`, by a vector recursion over `js` (entries
`0, …, r`). -/
def pyMod (M T r : ℕ) (w : ℕ → ℕ) (js : List ℕ) : ℕ :=
  (js.foldl (fun v j => (List.range (r + 1)).map fun i =>
      (v.getD i 0 + if 1 ≤ i then v.getD (i - 1) 0 * powMod T (w j) (max 1 M) else 0) % M)
    ((List.range (r + 1)).map fun i => if i = 0 then 1 % M else 0)).getD r 0

/-- The signed term of the subset number `z` of `Y` at the point number `j` (`x = j + 1`):
`(−1)^{|Z|} [y^r] Π_{i ∈ J, F_i ∩ Z = ∅} (1 + y T(x)^{wt_i})`, as a residue modulo `M` (`0` for
`r > |J|`, where the coefficient vanishes; the guard keeps the vector of `pyMod` short on every
state). -/
def cntTerm (z : (CntQ × ℕ) × ℕ) : ℕ :=
  let Q := z.1.1
  let I := toSC Q.t
  let Z := subsetOfBits Q.Y z.2
  let v := if Q.r ≤ Q.J.length then
      pyMod Q.M (teich Q.q Q.K (z.1.2 + 1)) Q.r I.wtOf
        (Q.J.filter fun i => decide (Disjoint (I.setOf i) Z))
    else 0
  if Z.card % 2 = 0 then v % Q.M else (Q.M - v % Q.M) % Q.M

/-- The value `V(x)` at the point number `j`: the terms summed over the `2^{|Y|}` subsets of `Y`
(not reduced). -/
def cntInner : Stepped (CntQ × ℕ) ℕ :=
  Stepped.foldRange (fun p : CntQ × ℕ => 2 ^ p.1.Y.length) (Stepped.ofFun cntTerm)
    (fun acc _ v => acc + v) (fun _ => 0)

/-- The weighted value `T(x)^{(q−2) a} · V(x) mod M` of the point number `j`. -/
def cntOuter (z : (CntQ × ℕ) × ℕ) : ℕ :=
  let Q := z.1.1
  powMod (teich Q.q Q.K (z.1.2 + 1)) ((Q.q - 2) * Q.a) (max 1 Q.M) * (z.2 % Q.M) % Q.M

/-- The sum over the points `x = 1, …, q − 1` (not reduced). -/
def cntSum : Stepped CntQ ℕ :=
  Stepped.foldRange (fun Q : CntQ => Q.q - 1) (Stepped.bind cntInner (Stepped.ofFun cntOuter))
    (fun acc _ v => acc + v) (fun _ => 0)

/-- The count from the sum: `invQm1 q K · sum mod q^K`. -/
def cntFin (z : CntQ × ℕ) : ℕ := invQm1 z.1.q z.1.K * z.2 % z.1.M

/-- **One count**: on `(t, J, Y, r, a, q)`, the number `ieCountZ I J Y r a` (for `q` prime above
the degree and `a`). -/
def cntM : Stepped CntQ ℕ := Stepped.bind cntSum (Stepped.ofFun cntFin)

/-! ### The oracle -/

/-- The lower end of the prime search: `m W + 2`. -/
def memLow (x : SCC × List ℕ) : ℕ := (toSC x.1.1).m * (toSC x.1.1).W + 2

/-- The oracle input with the prime. -/
abbrev MemWD : Type := (SCC × List ℕ) × ℕ

/-- The number of counts: `wt(S) (m + 1) + |S| + |cs|`. -/
def memNQ (d : MemWD) : ℕ :=
  let D := memData d.1
  D.w * (D.I.m + 1) + D.S.card + D.cs.length

/-- The count query number `i`: case (a) `(J, X, i mod (m+1), i div (m+1))` for
`i < wt(S)(m+1)`, case (b) `(J, X, i − wt(S)(m+1), wt(S))` for the next `|S|` numbers, case (c)
the entries `(J_i, Y_i, r_i, a_i)` of `cs`. -/
def memQ (z : MemWD × ℕ) : CntQ :=
  let D := memData z.1.1
  let t := z.1.1.1.1
  let q := z.1.2
  let i := z.2
  let B := D.w * (D.I.m + 1)
  if i < B then (t, sortL D.J, D.X, i % (D.I.m + 1), i / (D.I.m + 1), q)
  else if i < B + D.S.card then (t, sortL D.J, D.X, i - B, D.w, q)
  else
    let c := D.cs.getD (i - B - D.S.card) (0, ∅, ∅, 0, 0)
    (t, sortL c.2.1, sortL c.2.2.1, c.2.2.2.1, c.2.2.2.2, q)

/-- The decision: `S ⊆ {0, …, m−1}` and no count is positive. -/
def memFinW (z : MemWD × Bool) : Bool :=
  decide ((memData z.1.1).S ⊆ Finset.range (memData z.1.1).I.m) && !z.2

/-- The counts one at a time, then the decision. -/
def memCore : Stepped MemWD Bool :=
  Stepped.bind
    (Stepped.foldRange memNQ (Stepped.mapIn memQ cntM) (fun acc _ v => acc || decide (0 < v))
      (fun _ => false))
    (Stepped.ofFun memFinW)

/-- **The oracle with short ring elements**: the prime, then the counts. -/
def memWM : Stepped (SCC × List ℕ) Bool := Stepped.bind (Stepped.mapIn memLow primeFromM) memCore

/-! ### The sparse solver -/

/-- The engine instance of a guess, without a degree bound (`scB` with `deg = []`). -/
def scBW (J : SCInst) (r : List ℕ) : BCsp :=
  (scDat J r, List.replicate (scCsp J r).nv 2, (scCsp J r).scopes, [])

/-- `scBW`, guarded by the pad (the empty instance if `n > |pad|`, never on real runs). -/
def scBWP (J : SCInst) (pad : List Unit) (r : List ℕ) : BCsp :=
  if J.n ≤ pad.length then scBW J r else ([], [], [], [])

/-- The number of degrees `n W + 1` of a guess. -/
def scNDeg (s : GSt) : ℕ := (toSC s.1.1).n * (toSC s.1.1).W + 1

/-- The least degree `≤ n W` with a nonzero coefficient, one degree at a time (W-free engine). -/
def scFirstW (c1 cp x0 : ℕ) : Stepped GSt (Option ℕ) :=
  Stepped.foldRange scNDeg
    (Stepped.mapIn (fun z : GSt × ℕ => (scBWP (toSC z.1.1.1) z.1.1.2 z.1.2, z.2))
      (engPtM c1 cp x0 scEv))
    firstStep (fun _ => none)

/-- The sparse solver (`scBodySM` with `scFirstW`). -/
def scBodyW (c1 cp x0 : ℕ) : Stepped (SCC × List ℕ) (Option ℕ) :=
  Stepped.foldWhile
    (fun q : SCC × List ℕ => some (((subT q.1.1 q.2, q.1.2),
      (scBoundsP (toSC (subT q.1.1 q.2)) q.1.2).map fun _ => 0) : GSt))
    (fun s : GSt => (nextBL (scBoundsP (toSC s.1.1) s.1.2) s.2).map fun r => (s.1, r))
    (Stepped.branch (fun s : GSt => if scValidP (toSC s.1.1) s.1.2 s.2 then Sum.inl s else Sum.inr s)
      (scFirstW c1 cp x0)
      (Stepped.ofFun fun _ : GSt => (none : Option ℕ)))
    (fun acc _ v => optMin acc v) (fun _ => none)

/-! ### Core and top machine -/

/-- The core: DP below `n0`, else the containers one at a time with `memWM` and `scBodyW`. -/
def scCoreW (c1 cp x0 n0 : ℕ) : Stepped SCC (Option ℕ) :=
  Stepped.branch (fun c : SCC => if c.1.1 < n0 then Sum.inl c else Sum.inr c)
    scDPM
    (Stepped.mapIn (fun c : SCC => (c, scKPar c.1))
      (contFoldSM memWM (scBodyW c1 cp x0) optMin (fun _ => none)))

/-- **The machine of `thm:setcover` with space polynomial in `n + |input|`.** -/
def scTopW (c1 cp x0 n0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn decSC (Stepped.bind scwPadLoop (scCoreW c1 cp x0 n0))) optWord

end RingCSP.SpaceLogW
