module

public import RingCSP.Sparse2.LDefs

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

/-! ## Instances -/

/-- The tuple `(n, W, sets, wt)` of an `SPInst`. -/
abbrev PI : Type := ℕ × ℕ × List (List ℕ) × List ℕ

/-- `n`. -/
def piN (I : PI) : ℕ := I.1
/-- `W`. -/
def piW (I : PI) : ℕ := I.2.1
/-- The sets. -/
def piSets (I : PI) : List (List ℕ) := I.2.2.1
/-- The weights. -/
def piWt (I : PI) : List ℕ := I.2.2.2

/-- The instance of the tuple. -/
def toSP (I : PI) : SPInst := ⟨piN I, piW I, piSets I, piWt I⟩

/-- `2^{|l|}`, computed along `l`. -/
def pow2L {α : Type} (l : List α) : ℕ := l.foldl (fun a _ => 2 * a) 1

/-- `ω(F) = Σ_{i ∈ F} (2^m wt_i + 2^{m−1−i})` on a list of indices. -/
def omegaL (I : PI) (F : List ℕ) : ℕ :=
  (F.map fun i => pow2L (piSets I) * (piWt I).getD i 0 + pow2L ((piSets I).drop (i + 1))).sum

/-- Keep the larger `ω` (the old one on ties). -/
def better (I : PI) (o : Option (List ℕ)) (F : List ℕ) : Option (List ℕ) :=
  match o with
  | none => some F
  | some G => if omegaL I G < omegaL I F then some F else some G

/-- `ρ = 1`: the index `i` with `A_i ⊆ g` of largest `ω_i`. -/
def ppBase (I : PI) (g : List ℕ) : Option (List ℕ) :=
  (piSets I).zipIdx.foldl (fun o p => if p.1.all g.contains then better I o [p.2] else o) none

/-- The sorted union of two increasing lists. -/
def mergeL (F₁ F₂ : List ℕ) : List ℕ := F₂.foldl (fun l x => l.orderedInsert (· ≤ ·) x) F₁

/-! ## The recursion -/

/-- The context `(pad, I, d, P)`. -/
abbrev PCtx : Type := List Unit × PI × ℕ × ℕ

/-- The lopsided context of a frame `ρ` with field polynomial `fl`:
`(pad, n, d ⌊ρ/2⌋, d ⌈ρ/2⌉, P, fl)`. -/
def ppLc (ctx : PCtx) (ρ : ℕ) (fl : List Bool) : LCtx :=
  (ctx.1, piN ctx.2.1, ctx.2.2.1 * (ρ / 2), ctx.2.2.1 * ((ρ + 1) / 2), ctx.2.2.2, fl)

/-- `μ` of the frame `ρ`. -/
def ppMu (ctx : PCtx) (ρ : ℕ) : ℕ := lMu (piN ctx.2.1) (ctx.2.2.1 * (ρ / 2))

/-- The elements of `g` outside, inside `g'`. -/
def lOut (g g' : List ℕ) : List ℕ := g.filter fun v => !g'.contains v
/-- The elements of `g` inside `g'`. -/
def lIn (g g' : List ℕ) : List ℕ := g.filter fun v => g'.contains v

/-- The divide-and-colour recursion with fuel. -/
def ppRec (ctx : PCtx) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | k + 1, ρ, g =>
    if ρ ≤ 1 then ppBase ctx.2.1 g else
    (lopListC (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))).foldl (fun best g' =>
      match ppRec ctx k ((ρ + 1) / 2) (lOut g g') with
      | none => best
      | some F₁ => match ppRec ctx k (ρ / 2) (lIn g g') with
        | none => best
        | some F₂ => better ctx.2.1 best (mergeL F₁ F₂)) none

/-- The answer of the recursion on `(ρ, g)`. -/
def ppVal (ctx : PCtx) (ρ : ℕ) (g : List ℕ) : Option (List ℕ) := ppRec ctx ρ ρ g

/-! ## The machine -/

/-- A frame `(ρ, g, fl, idx, g', F₁, best, phase)`. -/
abbrev PFr : Type :=
  ℕ × List ℕ × List Bool × LIdx × List ℕ × Option (List ℕ) × Option (List ℕ) × ℕ

/-- The state: context, stack (head = top), the answer of the frame popped last. -/
abbrev PS : Type := PCtx × List PFr × Option (Option (List ℕ))

/-- `ρ` of a frame. -/
def frRho (f : PFr) : ℕ := f.1
/-- `g` of a frame. -/
def frG (f : PFr) : List ℕ := f.2.1
/-- The field polynomial of a frame. -/
def frFl (f : PFr) : List Bool := f.2.2.1
/-- The current index. -/
def frIdx (f : PFr) : LIdx := f.2.2.2.1
/-- The current entry `g'`. -/
def frCur (f : PFr) : List ℕ := f.2.2.2.2.1
/-- `F₁`. -/
def frF1 (f : PFr) : Option (List ℕ) := f.2.2.2.2.2.1
/-- The best candidate so far. -/
def frBest (f : PFr) : Option (List ℕ) := f.2.2.2.2.2.2.1
/-- The phase. -/
def frPh (f : PFr) : ℕ := f.2.2.2.2.2.2.2

/-- A new frame for `(ρ, g)`. -/
def frNew (ρ : ℕ) (g : List ℕ) : PFr := (ρ, g, [], (0, [], 0), [], none, none, 0)

/-- The frame at the index `i` (entry `g'`), waiting for `F₁`. -/
def frAt (f : PFr) (fl : List Bool) (i : LIdx) (g' : List ℕ) (best : Option (List ℕ)) : PFr :=
  (frRho f, frG f, fl, i, g', none, best, 1)

/-- The frame waiting for `F₂`. -/
def frWait2 (f : PFr) (F₁ : List ℕ) : PFr :=
  (frRho f, frG f, frFl f, frIdx f, frCur f, some F₁, frBest f, 2)

/-- Go to the index `i` (or pop with `best` if there is none). -/
def ppGo (ctx : PCtx) (f : PFr) (fl : List Bool) (best : Option (List ℕ)) (o : Option LIdx)
    (rest : List PFr) : PS :=
  match o with
  | none => (ctx, rest, some best)
  | some i =>
    let g' := lopEntry (ppLc ctx (frRho f) fl) i
    (ctx, frNew ((frRho f + 1) / 2) (lOut (frG f) g') :: frAt f fl i g' best :: rest, none)

/-- The round that needs the field: phase `0`, `ρ ≥ 2`; the sub-machine input `(pad, μ)`. -/
def ppSel (s : PS) : (PS × ℕ) ⊕ PS :=
  match s.2.1 with
  | f :: _ => if frPh f = 0 ∧ 2 ≤ frRho f then .inl (s, ppMu s.1 (frRho f)) else .inr s
  | [] => .inr s

/-- After the field search: the first index. -/
def ppAfterField (s : PS) (fl : List Bool) : PS :=
  match s.2.1 with
  | f :: rest => ppGo s.1 f fl none (lopStart (ppLc s.1 (frRho f) fl)) rest
  | [] => s

/-- The best candidate after the answer `F₂` (`r`) of phase `2`. -/
def ppCand (I : PI) (f : PFr) (r : Option (List ℕ)) : Option (List ℕ) :=
  match frF1 f, r with
  | some F₁, some F₂ => better I (frBest f) (mergeL F₁ F₂)
  | _, _ => frBest f

/-- A round without sub-machine. -/
def ppPure (s : PS) : PS ⊕ Option (List ℕ) :=
  match s.2.1, s.2.2 with
  | [], r => .inr (r.getD none)
  | f :: rest, none =>
    if frPh f = 0 then .inl (s.1, rest, some (ppBase s.1.2.1 (frG f))) else .inl (s.1, rest, some none)
  | f :: rest, some r =>
    if frPh f = 1 then
      match r with
      | none => .inl (ppGo s.1 f (frFl f) (frBest f) (lopNext (ppLc s.1 (frRho f) (frFl f)) (frIdx f)) rest)
      | some F₁ => .inl (s.1, frNew (frRho f / 2) (lIn (frG f) (frCur f)) :: frWait2 f F₁ :: rest, none)
    else if frPh f = 2 then
      .inl (ppGo s.1 f (frFl f) (ppCand s.1.2.1 f r)
        (lopNext (ppLc s.1 (frRho f) (frFl f)) (frIdx f)) rest)
    else .inl (s.1, rest, some none)

/-- One round. -/
def ppBody : Stepped PS (PS ⊕ Option (List ℕ)) :=
  Stepped.branch ppSel
    (Stepped.bind (Stepped.mapIn (fun p : PS × ℕ => (p.1.1.1, p.2)) fieldM)
      (Stepped.ofFun fun q : (PS × ℕ) × List Bool => (Sum.inl (ppAfterField q.1.1 q.2) :
        PS ⊕ Option (List ℕ))))
    (Stepped.ofFun ppPure)

/-- **The preferred-packing machine** on `(ctx, ρ, g)`. -/
def ppM : Stepped (PCtx × ℕ × List ℕ) (Option (List ℕ)) :=
  Stepped.mapIn (fun z : PCtx × ℕ × List ℕ => ((z.1, [frNew z.2.1 z.2.2], none) : PS)) (whileM ppBody)

/-! ## Measure and reachable contexts -/

/-- The measure of a run of `ppM` (fuel `k`). -/
def ppT (ctx : PCtx) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, ρ => if ρ ≤ 1 then 1 else
      fieldT (ppMu ctx ρ) + (lopIdxList (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))).length *
        (ppT ctx k ((ρ + 1) / 2) + ppT ctx k (ρ / 2) + 4) + 4

/-- The pad length for `(n, d, ρ)`: every level needs `lPadLen n (d ⌊ρ'/2⌋)`. -/
def ppPadLen (n d ρ : ℕ) : ℕ := n + 2 * (Nat.clog 2 n + d * ρ) + 1

/-- The instance has nonempty sets of at most `d` distinct elements inside `[n]`, one weight per
set (`SPInst.WellFormed` without the bound `W`). -/
def PIOK (I : PI) (d : ℕ) : Prop :=
  (piWt I).length = (piSets I).length ∧
    ∀ A ∈ piSets I, A ≠ [] ∧ A.toFinset.card ≤ d ∧ ∀ v ∈ A, 1 ≤ v ∧ v ≤ piN I

/-- The reachable contexts for `ρ`. -/
def PCtxOK (ctx : PCtx) (ρ : ℕ) : Prop :=
  PIOK ctx.2.1 ctx.2.2.1 ∧ 1 ≤ ctx.2.2.1 ∧ 1 ≤ ρ ∧ ρ ≤ piN ctx.2.1 ∧
    ppPadLen (piN ctx.2.1) ctx.2.2.1 ρ ≤ ctx.1.length ∧ ctx.2.2.2 = leastPrimeAbove (piN ctx.2.1)

/-! ## The machine of `LemPreferredPackingTM` -/

/-- The input `(d, ρ, g, I)` from the word `encNats (d :: ρ :: |g| :: g ++ I.nats)`. -/
def ppPre (x : List Bool) : ℕ × ℕ × List ℕ × PI :=
  let l := RingCSP.Group3.decNats x
  (l.headD 0, l.getD 1 0, (l.drop 3).take (l.getD 2 0), RingCSP.Cont.parseSC (l.drop (3 + l.getD 2 0)))

/-- `ρ > min(n, m)`: no `ρ`-packing. -/
def ppTriv (z : ℕ × ℕ × List ℕ × PI) : Unit ⊕ (ℕ × ℕ × List ℕ × PI) :=
  if min (piN z.2.2.2) (piSets z.2.2.2).length < z.2.1 then .inl () else .inr z

/-- The reduced `d' = min(d, n)`. -/
def ppD (z : ℕ × ℕ × List ℕ × PI) : ℕ := min z.1 (piN z.2.2.2)

/-- The core: pad, prime, `ppM`. -/
def ppCoreM : Stepped (ℕ × ℕ × List ℕ × PI) (Option (List ℕ)) :=
  Stepped.branch ppTriv (Stepped.ofFun fun _ : Unit => (none : Option (List ℕ)))
    (Stepped.bind
      (RingCSP.Cont.Pack.unaryM fun z : ℕ × ℕ × List ℕ × PI => ppPadLen (piN z.2.2.2) (ppD z) z.2.1)
      (Stepped.bind (Stepped.mapIn (fun q : (ℕ × ℕ × List ℕ × PI) × List Unit => piN q.1.2.2.2 + 1)
          primeFromM)
        (Stepped.mapIn (fun q : ((ℕ × ℕ × List ℕ × PI) × List Unit) × ℕ =>
            (((q.1.2, q.1.1.2.2.2, ppD q.1.1, q.2) : PCtx), q.1.1.2.1, q.1.1.2.2.1)) ppM)))

/-- **The machine of `LemPreferredPackingTM`.** -/
def ppTopM : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn ppPre ppCoreM) optListWord

end RingCSP.Sparse2
