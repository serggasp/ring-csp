module

public import RingCSP.ContSp.KSDefs
public import RingCSP.Sparse.Containers
public import RingCSP.Sparse3.HLDefs
public import QueryMachines.CombDefs

@[expose] public section

namespace RingCSP.Sparse3

open Finset Groundwork QueryMachines RingCSP.Cont RingCSP.ContSp RingCSP.Sparse RingCSP.Sparse2

/-! ## The loop with a body that may ask -/

/-- `whileM` for query machines: run `M`; `inl t'` = go on from `t'`, `inr c` = stop with `c`. -/
def qWhile {Q A τ γ : Type} [HasSize γ] (M : QueryMachine Q A τ (τ ⊕ γ)) : QueryMachine Q A τ γ :=
  { whileM M.toStepped with
    ask := fun (s : M.σ ⊕ γ) => match s with
      | .inl m => (match M.out m with | some _ => none | none => M.ask m)
      | .inr _ => none
    resume := fun (s : M.σ ⊕ γ) v => match s with
      | .inl m => (.inl (M.resume m v) : M.σ ⊕ γ)
      | .inr c => .inr c }

/-! ## The depth-first visitor and the count, with queries -/

variable {C γ : Type} [HasSize C] [HasSize γ]

/-- The membership query: ask the list. -/
def qO : QueryMachine (List ℕ) Bool (C × List ℕ) Bool := QueryMachine.query fun p => p.2

/-- An asking round (as `dvQuery`). -/
def dvQueryQ (V : QueryMachine (List ℕ) Bool (C × (List ℕ × γ)) γ) :
    QueryMachine (List ℕ) Bool (DVS C γ) (DVS C γ ⊕ γ) :=
  QueryMachine.bind (QueryMachine.mapIn dvAsk qO)
    (QueryMachine.branch dvAns
      (QueryMachine.bind (QueryMachine.mapIn dvVIn V) (QueryMachine.lift (Stepped.ofFun dvPush)))
      (QueryMachine.lift (Stepped.ofFun dvNo)))

/-- One round of the visitor loop (as `dvBody`). -/
def dvBodyQ (V : QueryMachine (List ℕ) Bool (C × (List ℕ × γ)) γ) :
    QueryMachine (List ℕ) Bool (DVS C γ) (DVS C γ ⊕ γ) :=
  QueryMachine.branch dvSel (QueryMachine.lift (Stepped.ofFun (Sum.inr : γ → DVS C γ ⊕ γ)))
    (QueryMachine.branch id (QueryMachine.lift (Stepped.ofFun (Sum.inl : DVS C γ → DVS C γ ⊕ γ)))
      (dvQueryQ V))

/-- **The depth-first visitor with queries** (as `dfsVisitM`). -/
def dfsVisitQ (V : QueryMachine (List ℕ) Bool (C × (List ℕ × γ)) γ) :
    QueryMachine (List ℕ) Bool (C × ((ℕ × ℕ) × γ)) γ :=
  QueryMachine.bind (QueryMachine.mapIn dvRootAsk qO)
    (QueryMachine.branch dvStart
      (QueryMachine.bind (QueryMachine.mapIn dvRootIn V)
        (QueryMachine.mapIn dvRootSt (qWhile (dvBodyQ V))))
      (QueryMachine.lift (Stepped.ofFun fun a : C × ((ℕ × ℕ) × γ) => a.2.2)))

/-- **The count with queries** (as `cntM`). -/
def cntQ : QueryMachine (List ℕ) Bool (C × ((ℕ × ℕ) × (List ℕ × List ℕ))) ℕ :=
  QueryMachine.mapOut
    (QueryMachine.mapIn cntIn (dfsVisitQ (QueryMachine.lift (Stepped.ofFun (cntUpd (C := C))))))
    Prod.snd

/-! ## The heavy-element containers -/

/-- The context `(u, ℓ, dn, dd)`. -/
abbrev CP : Type := ℕ × ℕ × ℕ × ℕ

/-- `|𝒜_F|` needs two counts iff `ℓ ≤ u` (else there is no member of size `ℓ`). -/
def aSel (a : CP × List ℕ) : (CP × List ℕ) ⊕ (CP × List ℕ) :=
  if a.1.2.1 ≤ a.1.1 then .inl a else .inr a

/-- The count of the members `⊇ F` of size `≤ ℓ`. -/
def aIn1 (a : CP × List ℕ) : CP × ((ℕ × ℕ) × (List ℕ × List ℕ)) := (a.1, ((a.1.1, a.1.2.1), (a.2, [])))

/-- The count of the members `⊇ F` of size `≤ ℓ − 1`. -/
def aIn2 (q : (CP × List ℕ) × ℕ) : CP × ((ℕ × ℕ) × (List ℕ × List ℕ)) :=
  (q.1.1, ((q.1.1.1, q.1.1.2.1 - 1), (q.1.2, [])))

/-- **`|𝒜_F|`** on `(ctx, F)`: the members of size exactly `ℓ` containing `F`. -/
def aCntQ : QueryMachine (List ℕ) Bool (CP × List ℕ) ℕ :=
  QueryMachine.branch aSel
    (QueryMachine.bind (QueryMachine.mapIn aIn1 cntQ)
      (QueryMachine.bind (QueryMachine.mapIn aIn2 cntQ)
        (QueryMachine.lift (Stepped.ofFun fun q : ((CP × List ℕ) × ℕ) × ℕ => q.1.2 - q.2))))
    (QueryMachine.lift (Stepped.ofFun fun _ : CP × List ℕ => (0 : ℕ)))

/-- The heavy test of `x` for `Y` with `a = |𝒜_Y|`: `|𝒜_{Y ∪ {x}}|`. -/
def hvIn (y : ((CP × List ℕ) × ℕ) × ℕ) : CP × List ℕ := (y.1.1.1, lins y.2 y.1.1.2)

/-- Keep `x` iff `a dd ≤ dn |𝒜_{Y ∪ {x}}|` (accumulator `((ctx, a), heavy so far)`). -/
def hvG (acc : (CP × ℕ) × List ℕ) (x : ℕ) (b : ℕ) : (CP × ℕ) × List ℕ :=
  (acc.1, if acc.1.2 * acc.1.1.2.2.2 ≤ acc.1.1.2.2.1 * b then acc.2 ++ [x] else acc.2)

/-- The heavy elements of `Y` (increasing), on `((ctx, Y), a)`: one round per `x < u`. -/
def heavyQ : QueryMachine (List ℕ) Bool ((CP × List ℕ) × ℕ) (List ℕ) :=
  QueryMachine.mapOut
    (QueryMachine.foldRange (fun q : (CP × List ℕ) × ℕ => q.1.1.1)
      (QueryMachine.mapIn hvIn aCntQ) hvG fun q => ((q.1.1, q.2), []))
    Prod.snd

/-- `Y` itself if `a = 0`, else the heavy elements. -/
def hcSel (q : (CP × List ℕ) × ℕ) : List ℕ ⊕ ((CP × List ℕ) × ℕ) :=
  if q.2 = 0 then .inl q.1.2 else .inr q

/-- **The container of `Y`** on `(ctx, Y)` (`Y` increasing): increasing, its `toFinset` is
`Containers_C (range u) 𝒮_{=ℓ} (dn/dd) Y`. -/
def hcontQ : QueryMachine (List ℕ) Bool (CP × List ℕ) (List ℕ) :=
  QueryMachine.bind aCntQ
    (QueryMachine.branch hcSel (QueryMachine.lift (Stepped.ofFun id)) heavyQ)

/-- The accumulator of the outer search: `(i, count, found)`. -/
abbrev CAcc : Type := ℕ × ℕ × Option (List ℕ)

/-- Members with `|Y| ≤ ℓ − 1` get a container; the others are skipped. -/
def cvSel (p : CP × (List ℕ × CAcc)) : (CP × (List ℕ × CAcc)) ⊕ CAcc :=
  if p.2.1.length ≤ p.1.2.1 - 1 then .inl p else .inr p.2.2

/-- **The visitor of the outer search**: the container of the member, counted by `pickUpd`. -/
def cvQ : QueryMachine (List ℕ) Bool (CP × (List ℕ × CAcc)) CAcc :=
  QueryMachine.branch cvSel
    (QueryMachine.bind (QueryMachine.mapIn (fun p : CP × (List ℕ × CAcc) => (p.1, p.2.1)) hcontQ)
      (QueryMachine.lift (Stepped.ofFun fun q : (CP × (List ℕ × CAcc)) × List ℕ =>
        pickUpd q.1.2.2 q.2)))
    (QueryMachine.lift (Stepped.ofFun (id : CAcc → CAcc)))

/-- The input of the outer search: context, `(u, min ℓ u)`, `(i, 0, none)`. -/
def clIn (z : ℕ × ℕ × ℕ × ℕ × ℕ) : CP × ((ℕ × ℕ) × CAcc) :=
  ((z.1, z.2.1, z.2.2.1, z.2.2.2.1), ((z.1, min z.2.1 z.1), (z.2.2.2.2, 0, none)))

/-- **The machine of `PropContainersListing`** on `(u, ℓ, dn, dd, i)`. -/
def contListQ : QueryMachine (List ℕ) Bool (ℕ × ℕ × ℕ × ℕ × ℕ) (Option (List ℕ)) :=
  QueryMachine.mapOut (QueryMachine.mapIn clIn (dfsVisitQ cvQ)) fun acc => acc.2.2

/-! ## The specification -/

/-- The membership function of `𝒮`. -/
def memOf (𝒮 : Finset (Finset ℕ)) (T : Finset ℕ) : Bool := decide (T ∈ 𝒮)

/-- **The containers in the order of the machine**: `Containers_C` of the members `Y` of
`𝒮_{≤ min ℓ u}` with `|Y| ≤ ℓ − 1`, in the order of `dfsList`. -/
noncomputable def contSpecL (u ℓ dn dd : ℕ) (𝒮 : Finset (Finset ℕ)) : List (Finset ℕ) :=
  ((dfsList u (min ℓ u) (memOf 𝒮)).filter fun X => decide (X.card ≤ ℓ - 1)).map
    (Containers_C (range u) (𝒮.filter fun S => S.card = ℓ) ((dn : ℝ) / dd))

/-- The oracle of `PropContainersListing`. -/
def contOracle (u ℓ : ℕ) (𝒮 : Finset (Finset ℕ)) (q : List ℕ) : Option Bool :=
  if q.length ≤ ℓ ∧ (∀ y ∈ q, y < u) then some (decide (q.toFinset ∈ 𝒮)) else none

end RingCSP.Sparse3
