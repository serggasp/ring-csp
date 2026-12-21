module

public import RingCSP.ContSp.WhileDefs
public import RingCSP.Cont.KMDefs
public import StepMachines.Prog.Comb

@[expose] public section

namespace RingCSP.ContSp

open Groundwork RingCSP.Cont

variable {C γ β : Type} [HasSize C] [HasSize γ] [HasSize β]

/-! ### The depth-first visitor -/

/-- A frame of the depth-first search: the member `S` (increasing) and the next candidate. -/
abbrev DFr : Type := List ℕ × ℕ

/-- The state of the visitor loop: context, `(u, ℓ)`, stack (head = top), accumulator. -/
abbrev DVS (C γ : Type) : Type := C × ((ℕ × ℕ) × List DFr × γ)

/-- The top frame (`([], 0)` on the empty stack). -/
def dvTop (s : DVS C γ) : DFr := s.2.2.1.headD ([], 0)

/-- The frames below the top. -/
def dvRest (s : DVS C γ) : List DFr := s.2.2.1.tail

/-- The kind of the next round: stop with the accumulator (empty stack), pop (pure), or ask. -/
def dvSel (s : DVS C γ) : γ ⊕ (DVS C γ ⊕ DVS C γ) :=
  match s.2.2.1 with
  | [] => .inl s.2.2.2
  | (S, x) :: rest =>
    if s.2.1.1 ≤ x ∨ s.2.1.2 ≤ S.length then .inr (.inl (s.1, (s.2.1, rest, s.2.2.2)))
    else .inr (.inr s)

/-- The query of an asking round: `S ++ [x]` for the top frame `(S, x)`. -/
def dvAsk (s : DVS C γ) : C × List ℕ := (s.1, (dvTop s).1 ++ [(dvTop s).2])

/-- Branch on the answer: a member (`inl`) or not (`inr`). -/
def dvAns (p : DVS C γ × Bool) : DVS C γ ⊕ DVS C γ := if p.2 then .inl p.1 else .inr p.1

/-- Not a member: the candidate advances. -/
def dvNo (s : DVS C γ) : DVS C γ ⊕ γ :=
  .inl (s.1, (s.2.1, ((dvTop s).1, (dvTop s).2 + 1) :: dvRest s, s.2.2.2))

/-- The visitor's input for the new member `S ++ [x]`. -/
def dvVIn (s : DVS C γ) : C × (List ℕ × γ) := (s.1, ((dvTop s).1 ++ [(dvTop s).2], s.2.2.2))

/-- After the visit: push the new member above the advanced frame, new accumulator. -/
def dvPush (p : DVS C γ × γ) : DVS C γ ⊕ γ :=
  .inl (p.1.1, (p.1.2.1,
    ((dvTop p.1).1 ++ [(dvTop p.1).2], (dvTop p.1).2 + 1) ::
      ((dvTop p.1).1, (dvTop p.1).2 + 1) :: dvRest p.1, p.2))

/-- An asking round. -/
def dvQuery (O : Stepped (C × List ℕ) Bool) (V : Stepped (C × (List ℕ × γ)) γ) :
    Stepped (DVS C γ) (DVS C γ ⊕ γ) :=
  Stepped.bind (Stepped.mapIn dvAsk O)
    (Stepped.branch dvAns (Stepped.bind (Stepped.mapIn dvVIn V) (Stepped.ofFun dvPush))
      (Stepped.ofFun dvNo))

/-- One round of the visitor loop. -/
def dvBody (O : Stepped (C × List ℕ) Bool) (V : Stepped (C × (List ℕ × γ)) γ) :
    Stepped (DVS C γ) (DVS C γ ⊕ γ) :=
  Stepped.branch dvSel (Stepped.ofFun (Sum.inr : γ → DVS C γ ⊕ γ))
    (Stepped.branch id (Stepped.ofFun (Sum.inl : DVS C γ → DVS C γ ⊕ γ)) (dvQuery O V))

/-- The visitor loop. -/
def dvLoop (O : Stepped (C × List ℕ) Bool) (V : Stepped (C × (List ℕ × γ)) γ) :
    Stepped (DVS C γ) γ :=
  whileM (dvBody O V)

/-- Is `∅` a member: the first query. -/
def dvRootAsk (a : C × ((ℕ × ℕ) × γ)) : C × List ℕ := (a.1, [])

/-- Branch on the answer for `∅`. -/
def dvStart (p : (C × ((ℕ × ℕ) × γ)) × Bool) :
    (C × ((ℕ × ℕ) × γ)) ⊕ (C × ((ℕ × ℕ) × γ)) :=
  if p.2 then .inl p.1 else .inr p.1

/-- The visitor's input for the member `∅`. -/
def dvRootIn (a : C × ((ℕ × ℕ) × γ)) : C × (List ℕ × γ) := (a.1, ([], a.2.2))

/-- The loop state after the visit of `∅`. -/
def dvRootSt (p : (C × ((ℕ × ℕ) × γ)) × γ) : DVS C γ := (p.1.1, (p.1.2.1, [([], 0)], p.2))

/-- **The depth-first visitor**: on `(ctx, ((u, ℓ), acc₀))`, the members of `𝒮_{≤ℓ}` in the order
of `dfsList` (as increasing lists), each handed with the accumulator to `V`. -/
def dfsVisitM (O : Stepped (C × List ℕ) Bool) (V : Stepped (C × (List ℕ × γ)) γ) :
    Stepped (C × ((ℕ × ℕ) × γ)) γ :=
  Stepped.bind (Stepped.mapIn dvRootAsk O)
    (Stepped.branch dvStart
      (Stepped.bind (Stepped.mapIn dvRootIn V) (Stepped.mapIn dvRootSt (dvLoop O V)))
      (Stepped.ofFun fun a : C × ((ℕ × ℕ) × γ) => a.2.2))

/-! ### Degrees: counting members -/

/-- The accumulator of a count: `(F, R)` and the count. -/
abbrev CntAcc : Type := (List ℕ × List ℕ) × ℕ

/-- Count the member `T` if `F ⊆ T` and `T ∩ R = ∅`. -/
def cntUpd (p : C × (List ℕ × CntAcc)) : CntAcc :=
  (p.2.2.1, p.2.2.2 +
    if p.2.2.1.1.all (fun y => p.2.1.contains y) && !p.2.1.any (fun y => p.2.2.1.2.contains y)
    then 1 else 0)

/-- The input of the count's search. -/
def cntIn (a : C × ((ℕ × ℕ) × (List ℕ × List ℕ))) : C × ((ℕ × ℕ) × CntAcc) :=
  (a.1, (a.2.1, (a.2.2, 0)))

/-- **Count**: on `(ctx, ((u, ℓ), (F, R)))` the number of members `T` of `𝒮_{≤ℓ}` with `F ⊆ T`,
`T ∩ R = ∅`. -/
def cntM (O : Stepped (C × List ℕ) Bool) : Stepped (C × ((ℕ × ℕ) × (List ℕ × List ℕ))) ℕ :=
  Stepped.mapOut (Stepped.mapIn cntIn (dfsVisitM O (Stepped.ofFun cntUpd))) Prod.snd

/-! ### The active elements -/

/-- The data of Algorithm 1's state: `(u, ℓ)`, `F` (increasing), `R`. -/
abbrev FRD : Type := (ℕ × ℕ) × List ℕ × List ℕ

/-- The state of the active-set loop: context, data, next candidate `x`, active elements so far. -/
abbrev AS (C : Type) : Type := C × (FRD × ℕ × List ℕ)

/-- Stop at `x ≥ u`; skip `x ∈ F ∪ R` (pure); else ask. -/
def actSel (s : AS C) : List ℕ ⊕ (AS C ⊕ AS C) :=
  if s.2.1.1.1 ≤ s.2.2.1 then .inl s.2.2.2
  else if s.2.1.2.1.contains s.2.2.1 || s.2.1.2.2.contains s.2.2.1 then
    .inr (.inl (s.1, (s.2.1, s.2.2.1 + 1, s.2.2.2)))
  else .inr (.inr s)

/-- The query `F ∪ {x}` (increasing). -/
def actAsk (s : AS C) : C × List ℕ := (s.1, s.2.1.2.1.orderedInsert (· ≤ ·) s.2.2.1)

/-- Record the answer and advance. -/
def actUpd (p : AS C × Bool) : AS C ⊕ List ℕ :=
  .inl (p.1.1, (p.1.2.1, p.1.2.2.1 + 1,
    if p.2 then p.1.2.2.2 ++ [p.1.2.2.1] else p.1.2.2.2))

/-- One round of the active-set loop. -/
def actBody (O : Stepped (C × List ℕ) Bool) : Stepped (AS C) (AS C ⊕ List ℕ) :=
  Stepped.branch actSel (Stepped.ofFun (Sum.inr : List ℕ → AS C ⊕ List ℕ))
    (Stepped.branch id (Stepped.ofFun (Sum.inl : AS C → AS C ⊕ List ℕ))
      (Stepped.bind (Stepped.mapIn actAsk O) (Stepped.ofFun actUpd)))

/-- **The active elements** `x < u`, `x ∉ F ∪ R`, `F ∪ {x}` a member, increasing. -/
def actM (O : Stepped (C × List ℕ) Bool) : Stepped (C × FRD) (List ℕ) :=
  Stepped.mapIn (fun a : C × FRD => (a.1, (a.2, 0, []))) (whileM (actBody O))

/-! ### The choice of Algorithm 1 -/

/-- The state of the choice loop: context, data, candidates left, best `(v, deg v)` so far. -/
abbrev CS (C : Type) : Type := C × (FRD × List ℕ × Option (ℕ × ℕ))

/-- Stop when no candidate is left; else count the degree of the first. -/
def chSel (s : CS C) : Option (ℕ × ℕ) ⊕ CS C :=
  match s.2.2.1 with
  | [] => .inl s.2.2.2
  | _ :: _ => .inr s

/-- The count for the first candidate `v`: `F.orderedInsert v`, `R`. -/
def chCnt (s : CS C) : C × ((ℕ × ℕ) × (List ℕ × List ℕ)) :=
  (s.1, (s.2.1.1, (s.2.1.2.1.orderedInsert (· ≤ ·) (s.2.2.1.headD 0), s.2.1.2.2)))

/-- Keep the first minimum (strict comparison). -/
def chBest (v dg : ℕ) : Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none => some (v, dg)
  | some (w, dw) => if dg < dw then some (v, dg) else some (w, dw)

/-- Record the degree of the first candidate and drop it. -/
def chUpd (p : CS C × ℕ) : CS C ⊕ Option (ℕ × ℕ) :=
  .inl (p.1.1, (p.1.2.1, p.1.2.2.1.tail, chBest (p.1.2.2.1.headD 0) p.2 p.1.2.2.2))

/-- One round of the choice loop. -/
def chBody (O : Stepped (C × List ℕ) Bool) : Stepped (CS C) (CS C ⊕ Option (ℕ × ℕ)) :=
  Stepped.branch chSel (Stepped.ofFun (Sum.inr : Option (ℕ × ℕ) → CS C ⊕ Option (ℕ × ℕ)))
    (Stepped.bind (Stepped.mapIn chCnt (cntM O)) (Stepped.ofFun chUpd))

/-- **The choice**: the first element of `A` of least degree (`none` for `A = []`). -/
def chooseM (O : Stepped (C × List ℕ) Bool) : Stepped (C × (FRD × List ℕ)) (Option ℕ) :=
  Stepped.mapOut
    (Stepped.mapIn (fun a : C × (FRD × List ℕ) => (a.1, (a.2.1, a.2.2, none))) (whileM (chBody O)))
    (Option.map Prod.fst)

/-! ### Algorithm 1 -/

/-- The state of Algorithm 1: context, `(u, ℓ, d)`, the input `X`, `F` (increasing), `R`. -/
abbrev RS (C : Type) : Type := C × ((ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ)

/-- The data `((u, ℓ), F, R)` of a state. -/
def rsFRD (s : RS C) : FRD := ((s.2.1.1, s.2.1.2.1), s.2.2.2.1, s.2.2.2.2)

/-- Go on choosing iff `ℓ d < |A|`. -/
def rSel (p : RS C × List ℕ) : (RS C × List ℕ) ⊕ (RS C × List ℕ) :=
  if p.1.2.1.2.1 * p.1.2.1.2.2 < p.2.length then .inl p else .inr p

/-- Accept (`v ∈ X`) or reject the chosen element; stop with `F ++ A` if there is none. -/
def rUpd (p : (RS C × List ℕ) × Option ℕ) : RS C ⊕ List ℕ :=
  match p.2 with
  | none => .inr (p.1.1.2.2.2.1 ++ p.1.2)
  | some v =>
    if p.1.1.2.2.1.contains v then
      .inl (p.1.1.1, (p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2.1.orderedInsert (· ≤ ·) v,
        p.1.1.2.2.2.2))
    else .inl (p.1.1.1, (p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2.1, v :: p.1.1.2.2.2.2))

/-- One round of Algorithm 1. -/
def roundBody (O : Stepped (C × List ℕ) Bool) : Stepped (RS C) (RS C ⊕ List ℕ) :=
  Stepped.bind (Stepped.mapIn (fun s : RS C => (s.1, rsFRD s)) (actM O))
    (Stepped.branch rSel
      (Stepped.bind (Stepped.mapIn (fun p : RS C × List ℕ => (p.1.1, (rsFRD p.1, p.2))) (chooseM O))
        (Stepped.ofFun rUpd))
      (Stepped.ofFun fun p : RS C × List ℕ => (Sum.inr (p.1.2.2.2.1 ++ p.2) : RS C ⊕ List ℕ)))

/-- **Algorithm 1** on `(ctx, ((u, ℓ, d), X))`: the container `F ++ A` (as a list; its `toFinset`
is `contOf u ℓ d mem X.toFinset`). -/
def algM (O : Stepped (C × List ℕ) Bool) : Stepped (C × ((ℕ × ℕ × ℕ) × List ℕ)) (List ℕ) :=
  Stepped.mapIn (fun a : C × ((ℕ × ℕ × ℕ) × List ℕ) => (a.1, (a.2.1, a.2.2, [], [])))
    (whileM (roundBody O))

/-! ### The fold over the containers -/

/-- The accumulator of the outer search: `(u, ℓ, d)` and the fold's accumulator. -/
abbrev OAcc (γ : Type) : Type := (ℕ × ℕ × ℕ) × γ

/-- Run Algorithm 1 and the body on a member `X` with `|X| ≤ ℓ − 1`; skip the others. -/
def outSel (p : C × (List ℕ × OAcc γ)) : (C × (List ℕ × OAcc γ)) ⊕ OAcc γ :=
  if p.2.1.length ≤ p.2.2.1.2.1 - 1 then .inl p else .inr p.2.2

/-- The input of Algorithm 1 for the member `X`. -/
def outAlgIn (p : C × (List ℕ × OAcc γ)) : C × ((ℕ × ℕ × ℕ) × List ℕ) := (p.1, (p.2.2.1, p.2.1))

/-- Fold the body's result into the accumulator. -/
def outFold (g : γ → β → γ) (r : ((C × (List ℕ × OAcc γ)) × List ℕ) × β) : OAcc γ :=
  (r.1.1.2.2.1, g r.1.1.2.2.2 r.2)

/-- The visitor of the outer search: Algorithm 1, then the body on `(ctx, container)`, then `g`. -/
def outV (O : Stepped (C × List ℕ) Bool) (B : Stepped (C × List ℕ) β) (g : γ → β → γ) :
    Stepped (C × (List ℕ × OAcc γ)) (OAcc γ) :=
  Stepped.branch outSel
    (Stepped.bind (Stepped.mapIn outAlgIn (algM O))
      (Stepped.bind (Stepped.mapIn (fun q : (C × (List ℕ × OAcc γ)) × List ℕ => (q.1.1, q.2)) B)
        (Stepped.ofFun (outFold g))))
    (Stepped.ofFun (id : OAcc γ → OAcc γ))

/-- The input of the outer search. -/
def contIn (c₀ : C → γ) (a : C × (ℕ × ℕ × ℕ)) : C × ((ℕ × ℕ) × OAcc γ) :=
  (a.1, ((a.2.1, a.2.2.1), (a.2, c₀ a.1)))

/-- **The containers, one at a time**: on `(ctx, (u, ℓ, d))`, the body `B` on every container (in
the order of `contsSpec`), the results folded by `g` from `c₀ ctx`. -/
def contFoldSM (O : Stepped (C × List ℕ) Bool) (B : Stepped (C × List ℕ) β) (g : γ → β → γ)
    (c₀ : C → γ) : Stepped (C × (ℕ × ℕ × ℕ)) γ :=
  Stepped.mapOut (Stepped.mapIn (contIn c₀) (dfsVisitM O (outV O B g))) Prod.snd

/-! ### Specification (pure) -/

/-- The result of the fold: `g` over the containers of `contsSpec`, body results `b`. -/
def contFoldSpec (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (b : Finset ℕ → β) (g : γ → β → γ)
    (c : γ) : γ :=
  (contsSpec u ℓ d mem).foldl (fun acc K => g acc (b K)) c

end RingCSP.ContSp
