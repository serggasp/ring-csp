module

public import RingCSP.Sparse3.HLDefs
public import RingCSP.ContSp.WhileDefs
public import RingCSP.Cont.PMDefs
public import RingCSP.Group3.G3Defs
public import RingCSP.SpecSparsify2
public import StepMachines.Prog.Comb

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork RingCSP.Sparse2 RingCSP.ContSp

/-! ## The CS rule -/

/-- The input of the rule machine. -/
abbrev R1In : Type := HCtx × List (List ℕ)

/-- The result of a rule: `none` (stop) or the query `(Q, F)`. -/
abbrev RuleOut : Type := Option (List ℕ × List (List ℕ))

/-- Stop at once, or search. -/
def rule1Sel (a : R1In) : R1In ⊕ R1In := if csStop a.1 a.2 then .inl a else .inr a

/-- The first candidate (the empty set, `R = []`). -/
def rule1Start (a : R1In) : Option (R1In × List ℕ) := some (a, [])

/-- The next candidate. -/
def rule1Next (p : R1In × List ℕ) : Option (R1In × List ℕ) :=
  (combNextR (hcC p.1.1) (min (hcK p.1.1) (hcC p.1.1)) p.2).map fun R => (p.1, R)

/-- The query from the best pair. -/
def rule1Fin (acc : R1In × Option (ℕ × List ℕ)) : RuleOut :=
  acc.2.map fun sl => (sl.2, hslink sl.2 acc.1.2 sl.1)

/-- **The rule machine**: `csRuleL hc h` on `(hc, h)`. -/
def rule1M : Stepped R1In RuleOut :=
  Stepped.branch rule1Sel (Stepped.ofFun fun _ : R1In => (none : RuleOut))
    (Stepped.mapOut
      (Stepped.foldWhile rule1Start rule1Next (Stepped.ofFun fun p : R1In × List ℕ => candOfR p.2)
        (fun acc _ l => (acc.1, csUpd acc.1.1 acc.1.2 acc.2 l)) fun a => (a, none))
      rule1Fin)

/-! ## The first-stage run -/

/-- The state of the first-stage run: context, `X`, `(S_t, H_t)`. -/
abbrev Run1St : Type := HCtx × List ℕ × (List ℕ × List (List ℕ))

/-- After the rule: stop with the state, or apply the query. -/
def run1Upd (p : Run1St × RuleOut) : Run1St ⊕ (List ℕ × List (List ℕ)) :=
  match p.2 with
  | none => .inr p.1.2.2
  | some (q, f) => .inl (p.1.1, p.1.2.1,
      if lsub q p.1.2.1 then (lunion p.1.2.2.1 q, hmin (hunion p.1.2.2.2 f))
      else (p.1.2.2.1, hmin (hins q p.1.2.2.2)))

/-- One round: the rule, then the update. -/
def run1Body : Stepped Run1St (Run1St ⊕ (List ℕ × List (List ℕ))) :=
  Stepped.bind (Stepped.mapIn (fun z : Run1St => (z.1, z.2.2.2)) rule1M) (Stepped.ofFun run1Upd)

/-- **The first-stage run** on `(hc, x, ([], h₀))`. -/
def run1M : Stepped Run1St (List ℕ × List (List ℕ)) := whileM run1Body

/-! ## The second-stage run -/

/-- The state of the second-stage run: `Δ`, `X`, `(S_t, G_t)`. -/
abbrev Run2St : Type := ℕ × List ℕ × (List ℕ × List (List ℕ))

/-- One round: stop, or one step of the degree rule. -/
def run2Body (z : Run2St) : Run2St ⊕ (List ℕ × List (List ℕ)) :=
  match degRuleL z.1 z.2.2.1 z.2.2.2 with
  | none => .inr z.2.2
  | some _ => .inl (z.1, z.2.1, run2StepL z.1 z.2.1 z.2.2)

/-- **The second-stage run** on `(Δ, x, ([], g))`. -/
def run2M : Stepped Run2St (List ℕ × List (List ℕ)) := whileM (Stepped.ofFun run2Body)

/-! ## The enumeration -/

/-- The accumulator `(i, count, found)` of the indexed output. -/
abbrev PickAcc : Type := ℕ × ℕ × Option (List ℕ × List (List ℕ))

/-- The state of the outer loop: context, `hP`, the current `R` (an element of `combList`), the
accumulator. -/
abbrev EnSt : Type := HCtx × List (List ℕ) × List ℕ × PickAcc

/-- The current first-stage candidate. -/
def enS (z : EnSt) : List ℕ := candOfR z.2.2.1

/-- Fold an entry (if any) into the accumulator. -/
def pickG (acc : PickAcc) (_ : ℕ) (b : Option (List ℕ × List (List ℕ))) : PickAcc :=
  match b with
  | none => acc
  | some e => pickUpd acc e

/-- The input of a second-stage run: `Δ`, `S'' = subOfIdx hi j`, `([], g)`. -/
def row2In (y : (EnSt × List (List ℕ)) × ℕ) : Run2St :=
  (hcDl y.1.1.1, subOfIdx (hsHiL (hcDl y.1.1.1) y.1.2) y.2, ([], y.1.2))

/-- The test of `row2L` on the result of the second-stage run. -/
def row2Fin (q : ((EnSt × List (List ℕ)) × ℕ) × (List ℕ × List (List ℕ))) :
    Option (List ℕ × List (List ℕ)) :=
  let S'' := subOfIdx (hsHiL (hcDl q.1.1.1.1) q.1.1.2) q.1.2
  if q.2.1 = S'' ∧ [] ∉ outHL q.2 S'' then
    some (lunion ((enS q.1.1.1).filter (· < hcN q.1.1.1.1)) S'', outHL q.2 S'')
  else none

/-- The second stage for one `j`. -/
def row2M : Stepped ((EnSt × List (List ℕ)) × ℕ) (Option (List ℕ × List (List ℕ))) :=
  Stepped.bind (Stepped.mapIn row2In run2M) (Stepped.ofFun row2Fin)

/-- The loop over `j < 2^{|hi|}`, from the accumulator of the state. -/
def innerM : Stepped (EnSt × List (List ℕ)) PickAcc :=
  Stepped.foldRange (fun w : EnSt × List (List ℕ) => 2 ^ (hsHiL (hcDl w.1.1) w.2).length) row2M
    pickG fun w => w.1.2.2.2

/-- The test of `row1L` on the result of the first-stage run. -/
def row1Sel (q : EnSt × (List ℕ × List (List ℕ))) :
    (EnSt × List (List ℕ)) ⊕ PickAcc :=
  if q.2.1 = enS q.1 ∧ [] ∉ hsGL (hcN q.1.1) q.2 (enS q.1) then
    .inl (q.1, hsGL (hcN q.1.1) q.2 (enS q.1))
  else .inr q.1.2.2.2

/-- The input of the first-stage run of the current candidate. -/
def row1In (z : EnSt) : Run1St := (z.1, enS z, ([], z.2.1))

/-- The candidate: stage 1, then stage 2 for every subset of `hi`. -/
def rowM : Stepped EnSt PickAcc :=
  Stepped.bind (Stepped.mapIn row1In run1M)
    (Stepped.branch row1Sel innerM (Stepped.ofFun id))

/-- Skip candidates with more than `m₁` elements. -/
def enSel (z : EnSt) : EnSt ⊕ EnSt := if (enS z).length ≤ hcM z.1 then .inl z else .inr z

/-- The candidate's new accumulator. -/
def candM : Stepped EnSt PickAcc :=
  Stepped.branch enSel rowM (Stepped.ofFun fun z : EnSt => z.2.2.2)

/-- Go on with the next candidate, or stop with the accumulator. -/
def enAdv (p : EnSt × PickAcc) : EnSt ⊕ PickAcc :=
  match combNextR (hcC p.1.1) (max 1 (min (hcM p.1.1) (hcC p.1.1))) p.1.2.2.1 with
  | none => .inr p.2
  | some R => .inl (p.1.1, p.1.2.1, R, p.2)

/-- **The enumeration** on `(hc, hP, [], (i, 0, none))`. -/
def enumM : Stepped EnSt PickAcc :=
  whileM (Stepped.bind candM (Stepped.ofFun enAdv))

/-! ## The machine of `PropHypergraphSparsifyTM` -/

/-- The input `(N, k, s, i, H)`. -/
abbrev HsIn : Type := ℕ × ℕ × ℕ × ℕ × List (List ℕ)

/-- The start of the enumeration from the input and the pad. -/
def hsStart (q : HsIn × List Unit) : EnSt :=
  let hc := hcMk q.2 q.1.1 q.1.2.1 q.1.2.2.1
  (hc, hPlusL hc q.1.2.2.2.2, [], (q.1.2.2.2.1, 0, none))

/-- **The core machine**: `(hsListL N k s H)[i]?` on `(N, k, s, i, H)`. -/
def hsCoreM : Stepped HsIn (Option (List ℕ × List (List ℕ))) :=
  Stepped.bind (RingCSP.Cont.Pack.unaryM fun z : HsIn => hsPadLen z.1)
    (Stepped.mapOut (Stepped.mapIn hsStart enumM) fun acc => acc.2.2)

/-- Parse `hgNats H` (number of edges, then each edge length-prefixed). -/
def parseHG (l : List ℕ) : List (List ℕ) :=
  (l.tail.foldl (fun (st : ℕ × List ℕ × List (List ℕ)) x =>
      if st.1 = 0 then (if x = 0 then (0, [], st.2.2 ++ [[]]) else (x, [], st.2.2))
      else if st.1 = 1 then (0, [], st.2.2 ++ [st.2.1 ++ [x]])
      else (st.1 - 1, st.2.1 ++ [x], st.2.2))
    (0, [], [])).2.2

/-- Decode the input word. -/
def hsDec (x : List Bool) : HsIn :=
  let l := RingCSP.Group3.decNats x
  (l.headD 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, parseHG (l.drop 4))

/-- **The machine of `PropHypergraphSparsifyTM`.** -/
def hsTopM : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn hsDec hsCoreM)
    fun o => RingCSPSpecUniform.encNats (RingCSPSpecSparsify2.hsPairNats o)

end RingCSP.Sparse3
