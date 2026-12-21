module

public import RingCSP.Cont.SCDefs
public import RingCSP.Cont.EDefs
public import RingCSP.Cont.IODefs

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpecCont RingCSP.Cont Groundwork

/-! ## Context and pad -/

/-- The context: the decoded instance and the unary pad. -/
abbrev SCC : Type := SCT × List Unit

/-- The pad length `(n+1)(m+1)(W+1)`. -/
def scPadLen (t : SCT) : ℕ := (t.1 + 1) * (t.2.2.1.length + 1) * (t.2.1 + 1)

/-- `min x |pad|`. -/
def padCut (pad : List Unit) (x : ℕ) : ℕ := min x pad.length

/-- Grow the pad, one cell per step. -/
def padLoop : Stepped SCT (List Unit) :=
  Stepped.foldRange scPadLen (Stepped.ofFun fun _ : SCT × ℕ => ()) (fun acc _ _ => () :: acc)
    (fun _ => [])

/-! ## The oracle machine -/

/-- The table `T[r][a]`, `r ≤ R`, `a ≤ A`, of `∏_{j ∈ js} (1 + y t^{w j})` (left fold, one factor
at a time; `pyTab_eq` in SC12 identifies it with `pyCoeff`). -/
def pyTab (w : ℕ → ℕ) (R A : ℕ) (js : List ℕ) : List (List ℕ) :=
  js.foldl (fun T j => (List.range (R + 1)).map fun r => (List.range (A + 1)).map fun a =>
      (T.getD r []).getD a 0 +
        (if 1 ≤ r ∧ w j ≤ a then (T.getD (r - 1) []).getD (a - w j) 0 else 0))
    ((List.range (R + 1)).map fun r => (List.range (A + 1)).map fun a =>
      if r = 0 ∧ a = 0 then 1 else 0)

/-- The subset of the list `xs` selected by the bits of `z`. -/
def subsetOfBits (xs : List ℕ) (z : ℕ) : Finset ℕ :=
  ((List.range xs.length).filter fun i => z.testBit i).toFinset.image fun i => xs.getD i 0

/-- The data of the oracle on `(ctx, q)`: `I`, `S`, `X` (sorted), `J`, `w = wt(S)`, the bound
`A = min(m W, |pad|)`, and the case-(c) list of `(i, J_i, Y_i, r_i, a_i)`. -/
structure MemData where
  I : SCInst
  S : Finset ℕ
  X : List ℕ
  J : Finset ℕ
  w : ℕ
  A : ℕ
  cs : List (ℕ × Finset ℕ × Finset ℕ × ℕ × ℕ)

/-- Compute the oracle data. -/
def memData (q : SCC × List ℕ) : MemData :=
  let I := toSC q.1.1
  let S := q.2.toFinset
  let X := SC.unionOf I S
  let J := (range I.m).filter fun j => I.setOf j ⊆ X
  let w := setWt I.wtOf S
  { I := I, S := S, X := sortL X, J := J, w := w, A := padCut q.1.2 (I.m * I.W)
    cs := ((sortL J).filter fun i => decide (i ∉ S ∧ (S.filter (· < i)).card + 1 ≤ S.card ∧
        setWt I.wtOf (S.filter (· < i)) + I.wtOf i ≤ w)).map fun i =>
      let P := S.filter (· < i)
      (i, J.filter (i < ·), X \ SC.unionOf I (insert i P), S.card - P.card - 1,
        w - setWt I.wtOf P - I.wtOf i) }

/-- The signed term of the `z`-th subset `Z` of `X`: the table for cases (a)/(b), and for each
`i` of case (c) the entry at `(r_i, a_i)` (0 if `Z ⊄ Y_i`). -/
def memTerm (q : (SCC × List ℕ) × ℕ) : List (List ℤ) × List ℤ :=
  let D := memData q.1
  let Z := subsetOfBits D.X q.2
  let sg : ℤ := (-1) ^ Z.card
  let avoid := fun (J : Finset ℕ) => sortL (J.filter fun j => Disjoint (D.I.setOf j) Z)
  (((pyTab D.I.wtOf D.I.m D.A (avoid D.J)).map fun row => row.map fun v => sg * (v : ℤ)),
    D.cs.map fun c => if Z ⊆ c.2.2.1 ∧ c.2.2.2.2 ≤ D.A then
      sg * (((pyTab D.I.wtOf c.2.2.2.1 c.2.2.2.2 (avoid c.2.1)).getD c.2.2.2.1 []).getD
        c.2.2.2.2 0 : ℤ) else 0)

/-- Entrywise sums. -/
def addL : List ℤ → List ℤ → List ℤ
  | [], l => l
  | l, [] => l
  | a :: l, b :: l' => (a + b) :: addL l l'

/-- Entrywise sums of tables. -/
def addT : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], T => T
  | T, [] => T
  | a :: T, b :: T' => addL a b :: addT T T'

/-- The accumulator of the oracle: the input and the two sums. -/
abbrev MemAcc : Type := (SCC × List ℕ) × List (List ℤ) × List ℤ

/-- The decision from the sums (`memOracle`). -/
def memFinal (acc : MemAcc) : Bool :=
  let D := memData acc.1
  let T := acc.2.1
  decide (D.S ⊆ range D.I.m ∧
    ¬ (∃ a < D.w, ∃ r ≤ D.I.m, 0 < (T.getD r []).getD a 0) ∧
    ¬ (∃ r < D.S.card, 0 < (T.getD r []).getD D.w 0) ∧
    ¬ (∃ j < D.cs.length, 0 < acc.2.2.getD j 0))

/-- The oracle machine. -/
def scMemM : Stepped (SCC × List ℕ) Bool :=
  Stepped.mapOut
    (Stepped.foldRange (fun q : SCC × List ℕ => 2 ^ (memData q).X.length)
      (Stepped.ofFun memTerm) (fun acc _ t => (acc.1, addT acc.2.1 t.1, addL acc.2.2 t.2))
      (fun q => ((q, [], []) : MemAcc)))
    memFinal

/-! ## The sparse solver -/

/-- The sub-instance of a container, as a tuple. -/
def subT (t : SCT) (K : List ℕ) : SCT :=
  let I := toSC t
  let J := SC.subInst I K.toFinset
  (J.n, J.W, J.sets, J.wt)

/-- The block sizes `|E_b|`, `b < z²`. -/
def scBounds (J : SCInst) : List ℕ :=
  (List.range (scZ J * scZ J)).map fun b => (scPairs J (b / scZ J) (b % scZ J)).length

/-- `scBounds` guarded by the pad (`[]` if `n > |pad|`, never on real runs). -/
def scBoundsP (J : SCInst) (pad : List Unit) : List ℕ :=
  if J.n ≤ pad.length then scBounds J else []

/-- The lexicographic successor of `r` among the lists bounded by `bs` (last entry fastest). -/
def nextBL : List ℕ → List ℕ → Option (List ℕ)
  | [], _ => none
  | b :: bs, r =>
    match nextBL bs r.tail with
    | some t => some (r.headD 0 :: t)
    | none => if r.headD 0 < b then some ((r.headD 0 + 1) :: bs.map fun _ => 0) else none

/-- `r` is a guess: `Σ_p r_{p,q} = |U_q|` for every `q` (bounds are kept by the loop). -/
def scValid (J : SCInst) (r : List ℕ) : Bool :=
  decide (∀ q < scZ J, ((List.range (scZ J)).map fun p => r.getD (p * scZ J + q) 0).sum =
    ((List.range J.n).filter fun u => u % scZ J = q).length)

/-- `scValid`, guarded: also `n ≤ |pad|` and `n ≤ Σ |F_i|` (otherwise there is no
semi-matching). -/
def scValidP (J : SCInst) (pad : List Unit) (r : List ℕ) : Bool :=
  decide (J.n ≤ pad.length ∧ J.n ≤ (J.sets.map List.length).sum) && scValid J r

/-- The data list of the engine: `|r| :: r ++ J.nats`. -/
def scDat (J : SCInst) (r : List ℕ) : List ℕ := r.length :: r ++ J.nats

/-- The evaluator of the engine: decode `r` and `J` from the data, evaluate `scCsp J r`. -/
def scEv (dat : List ℕ) (k : ℕ) (vs : List ℕ) : Option ℕ :=
  let r := (dat.drop 1).take (dat.headD 0)
  let J := toSC (parseSC ((dat.drop 1).drop (dat.headD 0)))
  if J.n ≤ (J.sets.map List.length).sum then (scCsp J r).ev k vs else none

/-- The engine instance of the guess `r` (degree bound `n W`, unary, from the pad). -/
def scB (J : SCInst) (pad : List Unit) (r : List ℕ) : BCsp :=
  (scDat J r, List.replicate (scCsp J r).nv 2, (scCsp J r).scopes, pad.take (J.n * J.W))

/-- `scB`, guarded by the pad (the empty instance if `n > |pad|`, never on real runs). -/
def scBP (J : SCInst) (pad : List Unit) (r : List ℕ) : BCsp :=
  if J.n ≤ pad.length then scB J pad r else ([], [], [], [])

/-- The state of the guess loop: the sub-instance, the pad, the current list. -/
abbrev GSt : Type := (SCT × List Unit) × List ℕ

/-- The sparse solver: all bounded lists, the engine on the guesses, least exponent, `optMin`. -/
def scBodyM (c1 cp x0 : ℕ) : Stepped (SCC × List ℕ) (Option ℕ) :=
  Stepped.foldWhile
    (fun q : SCC × List ℕ => some (((subT q.1.1 q.2, q.1.2),
      (scBoundsP (toSC (subT q.1.1 q.2)) q.1.2).map fun _ => 0) : GSt))
    (fun s : GSt => (nextBL (scBoundsP (toSC s.1.1) s.1.2) s.2).map fun r => (s.1, r))
    (Stepped.mapOut
      (Stepped.branch (fun s : GSt => if scValidP (toSC s.1.1) s.1.2 s.2 then Sum.inl s else Sum.inr s)
        (Stepped.mapIn (fun s : GSt => scBP (toSC s.1.1) s.1.2 s.2) (engM c1 cp x0 scEv))
        (Stepped.ofFun fun _ : GSt => ([] : List ℕ)))
      firstNZ)
    (fun acc _ v => optMin acc v) (fun _ => none)

/-! ## Small `n` and the top machine -/

/-- `dpStep`, guarded by the pad: every element of every set is `≤ |pad|` (true on real runs,
where elements are `< n ≤ |pad|`). -/
def dpStepP (c : SCC) (tab : List (Option ℕ)) (X : ℕ) : Option ℕ :=
  if ∀ F ∈ c.1.2.2.1, ∀ u ∈ F, u ≤ c.2.length then SC.dpStep (toSC c.1) tab X else none

/-- The number of masks, guarded by the pad. -/
def scDPN (c : SCC) : ℕ := if c.1.1 ≤ c.2.length then 2 ^ c.1.1 else 0

/-- The DP machine: one mask per step. -/
def scDPM : Stepped SCC (Option ℕ) :=
  Stepped.mapOut
    (Stepped.foldRange scDPN (Stepped.ofFun fun p : SCC × ℕ => p.1)
      (fun tab X c => tab ++ [dpStepP c tab X]) (fun _ => ([] : List (Option ℕ))))
    (fun tab => tab.getLastD none)

/-- The container parameters `(u, ℓ, d) = (m, ℓ, d)` of the instance. -/
def scKPar (t : SCT) : ℕ × ℕ × ℕ :=
  ((toSC t).m, scL (toSC t).n, scD (toSC t).n (scK (toSC t)))

/-- The core: DP below `n0`, else containers with the oracle and the sparse solver. -/
def scCoreM (c1 cp x0 n0 : ℕ) : Stepped SCC (Option ℕ) :=
  Stepped.branch (fun c : SCC => if c.1.1 < n0 then Sum.inl c else Sum.inr c)
    scDPM
    (Stepped.mapIn (fun c : SCC => (c, scKPar c.1))
      (contFoldM scMemM (scBodyM c1 cp x0) (fun acc _ v => optMin acc v) (fun _ => none)))

/-- The machine of `thm:setcover`: decode, pad, core, write `optWord`. -/
def scTopM (c1 cp x0 n0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn decSC (Stepped.bind padLoop (scCoreM c1 cp x0 n0))) optWord

/-! ## The measure of a run -/

/-- The bounded lists of the guess loop of the sub-instance `J`. -/
def scBL (J : SCInst) : List (List ℕ) := boundedLists (scBounds J)

/-- The measure of one bounded list of the guess loop: the engine measure on a guess (`scValidP`,
where the machine runs the engine), `1` otherwise (the machine skips the engine). (Deviation from
the first version, which charged `engLam` on every bounded list: on non-guesses the engine
measure can be `2^{Ω(n)}`, and the machine never runs it there.) -/
noncomputable def scLamR (c : ℝ) (J : SCInst) (pad : List Unit) (r : List ℕ) : ℕ :=
  if scValidP J pad r then engLam c scEv (scB J pad r) else 1

/-- The measure of the run: `2^n` below `n0`; otherwise the container part
`(|dfsList| + 1)(d + 1) 2^{k ℓ}` plus, for each container, the sum over the bounded lists of
`scLamR` (the engine measure on the guesses, `1` on the other lists). -/
noncomputable def scLam (c : ℝ) (n0 : ℕ) (I : SCInst) : ℕ :=
  if I.n < n0 then 2 ^ I.n
  else ((dfsList I.m (scL I.n) (memSC I)).length + 1) * (scD I.n (scK I) + 1) *
      2 ^ (scK I * scL I.n) +
    ((scConts I).map fun C =>
      ((scBL (subInst I C)).map fun r =>
        scLamR c (subInst I C) (List.replicate (scPadLen (I.n, I.W, I.sets, I.wt)) ()) r).sum).sum

end RingCSP.Cont.SC
