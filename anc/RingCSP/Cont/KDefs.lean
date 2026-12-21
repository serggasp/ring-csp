module

public import Mathlib

@[expose] public section

namespace RingCSP.Cont

open Finset

/-- `𝒮_{≤ℓ}`: the members of the family of size at most `ℓ` (subsets of `U = range u`). -/
def famLe (u ℓ : ℕ) (mem : Finset ℕ → Bool) : Finset (Finset ℕ) :=
  (range u).powerset.filter fun T => T.card ≤ ℓ ∧ mem T = true

/-- The family is downward-closed (on subsets of `U`). -/
def DownClosed (u : ℕ) (mem : Finset ℕ → Bool) : Prop :=
  ∀ S T : Finset ℕ, S ⊆ range u → T ⊆ S → mem S = true → mem T = true

/-- The state of Algorithm 1: accepted and rejected elements. -/
structure FGState where
  F : Finset ℕ
  R : Finset ℕ

/-- The active elements `A = {x ∈ U \ (F ∪ R) : F ∪ {x} ∈ 𝒮}`. -/
def active (u : ℕ) (mem : Finset ℕ → Bool) (st : FGState) : Finset ℕ :=
  (range u).filter fun x => x ∉ st.F ∧ x ∉ st.R ∧ mem (insert x st.F) = true

/-- `deg(v)`: the members `T` of `𝒮_{≤ℓ}` with `F ∪ {v} ⊆ T` and `T ∩ R = ∅` (the candidates
containing `v`). -/
def degFR (u ℓ : ℕ) (mem : Finset ℕ → Bool) (st : FGState) (v : ℕ) : ℕ :=
  ((famLe u ℓ mem).filter fun T => insert v st.F ⊆ T ∧ Disjoint T st.R).card

/-- The candidates: members `T` of `𝒮_{≤ℓ}` with `F ⊆ T` and `T ∩ R = ∅`. -/
def candidates (u ℓ : ℕ) (mem : Finset ℕ → Bool) (st : FGState) : Finset (Finset ℕ) :=
  (famLe u ℓ mem).filter fun T => st.F ⊆ T ∧ Disjoint T st.R

/-- The element chosen in a round: the least active element of least degree (`none` if no
element is active). -/
def chooseV (u ℓ : ℕ) (mem : Finset ℕ → Bool) (st : FGState) : Option ℕ :=
  let A := active u mem st
  (List.range u).find? fun v => decide (v ∈ A ∧
      ∀ x ∈ A, degFR u ℓ mem st v ≤ degFR u ℓ mem st x)

/-- One round of Algorithm 1 on input `S`; nothing changes once `|A| ≤ ℓ d`. -/
def fgStep (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (S : Finset ℕ) (st : FGState) : FGState :=
  if ℓ * d < (active u mem st).card then
    match chooseV u ℓ mem st with
    | some v => if v ∈ S then ⟨insert v st.F, st.R⟩ else ⟨st.F, insert v st.R⟩
    | none => st
  else st

/-- The run of Algorithm 1 on input `S`: `u` rounds from `F = R = ∅`. -/
def fgRun (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (S : Finset ℕ) : FGState :=
  (fgStep u ℓ d mem S)^[u] ⟨∅, ∅⟩

/-- The fingerprint `f(S)`. -/
def fprint (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (S : Finset ℕ) : Finset ℕ :=
  (fgRun u ℓ d mem S).F

/-- The container `F ∪ A` returned by the run on `S` (`g(f(S))`). -/
def contOf (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (S : Finset ℕ) : Finset ℕ :=
  (fgRun u ℓ d mem S).F ∪ active u mem (fgRun u ℓ d mem S)

/-- The family of containers `{g(f(X)) : X ∈ 𝒮_{<ℓ}}`. -/
def containers (u ℓ d : ℕ) (mem : Finset ℕ → Bool) : Finset (Finset ℕ) :=
  (famLe u (ℓ - 1) mem).image (contOf u ℓ d mem)

/-! ## `lem:enum`: depth-first enumeration of a downward-closed family

The parent of a nonempty member `S` is `S \ {max S}`; the children of `S` are the members
`S ∪ {x}` with `max S < x < u`. `dfsFrom` lists, in depth-first order, the subtree below `S`
whose children are tried among the candidates `x ≥ lo`, with a fuel `f` (fuel `u + 1` suffices:
every level adds one element). -/

/-- Depth-first listing below `S`, children `S ∪ {x}` for `lo ≤ x < u` with `|S ∪ {x}| ≤ ℓ`
and `mem (S ∪ {x})`. -/
def dfsFrom (u ℓ : ℕ) (mem : Finset ℕ → Bool) : ℕ → Finset ℕ → ℕ → List (Finset ℕ)
  | 0, _, _ => []
  | f + 1, S, lo =>
    ((List.range u).filter fun x => lo ≤ x ∧ (insert x S).card ≤ ℓ ∧ x ∉ S ∧
        mem (insert x S) = true).flatMap
      fun x => insert x S :: dfsFrom u ℓ mem f (insert x S) (x + 1)

/-- The depth-first listing of `𝒮_{≤ℓ}` (the empty set first, if it is a member). -/
def dfsList (u ℓ : ℕ) (mem : Finset ℕ → Bool) : List (Finset ℕ) :=
  if mem ∅ = true then ∅ :: dfsFrom u ℓ mem (u + 1) ∅ 0 else []

end RingCSP.Cont
