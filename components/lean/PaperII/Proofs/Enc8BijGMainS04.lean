import PaperII.Proofs.Enc8BijGMainS03

/-! `enc:bijection` (Part G), vertex part: **the view as a function of the record data.** The
components of `viewG` (listed edges, fields, copy edges, membership in `T`, weights, ranks) as
functions of the record data `dd` that it reads (`vwOf`), so that `viewG S r = some (vwOf dd)`
when every word on `S` is a record (`viewG_eq`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

section Defs

variable (dd : (y : PV x C b) → Option (RecDG b y))

/-- The fields of the edge `{a, c}` read by the view. -/
def fldF (a c : PV x C b) : Option (ESlot × EI x C) :=
  if h : ∃ s, halfE dd a c s ∧ s.kind ≠ 0 ∧ (fieldsR dd a s).isSome then
    (fieldsR dd a h.choose).map fun ei => (h.choose, ei)
  else if h' : ∃ s, halfE dd c a s ∧ s.kind ≠ 0 ∧ (fieldsR dd c s).isSome then
    (fieldsR dd c h'.choose).map fun ei => (h'.choose.dual, ei)
  else none

/-- `{a, c}` is a listed copy edge. -/
def isCopyF (a c : PV x C b) : Prop :=
  (∃ s, halfE dd a c s ∧ s.kind = 0) ∨ (∃ s, halfE dd c a s ∧ s.kind = 0)

/-- `{a, c}` is listed. -/
def adjF (a c : PV x C b) : Prop := ∃ s, halfE dd a c s ∨ halfE dd c a s

/-- `{a, c}` is in `T`. -/
def inTF (a c : PV x C b) : Prop := isCopyF dd a c ∨ ∃ q, fldF dd a c = some q ∧ q.2.mb = true

/-- The weight read by the view. -/
def wtF (a c : PV x C b) : ℕ :=
  if (∃ s, halfE dd a c s ∧ s.kind = 0) ∨ (∃ s, halfE dd c a s ∧ s.kind = 0) then DG x C + 1
  else match fldF dd a c with
    | some (s, ei) => if s.kind = 1 then (ei.j : ℕ) + 1 else 0
    | none => 0

/-- The rank read by the view. -/
def rkF (a c : PV x C b) : ℕ :=
  if h : ∃ s, halfE dd a c s then (repE a c h.choose : ℕ)
  else if h' : ∃ s, halfE dd c a s then (repE c a h'.choose : ℕ) else 0

/-- The pins read by the view. -/
def pinsF (y : PV x C b) : Finset (ℕ × Bool) :=
  match dd y with
  | some d => if pKind y = 0 then anchorPins (b := b) (pTask y) d.bdm d.bdp
    else ((d.fieldsAt .item).map fun ei => {((ei.j : ℕ) + 1, pinBit y ei)}).getD ∅
  | none => ∅

/-- **The view of the record data `dd`.** -/
def vwOf : ViewG x C b where
  gr := SimpleGraph.fromRel (adjF dd)
  grT := SimpleGraph.fromRel fun a c => adjF dd a c ∧ inTF dd a c
  fr :=
    { mass := pMass
      prio := fun e => Sym2.lift ⟨fun a c => toLex (min (wtF dd a c) (wtF dd c a),
        min (rkF dd a c) (rkF dd c a)), fun a c => by
          simp only [min_comm (wtF dd a c), min_comm (rkF dd a c)]⟩ e
      pins := pinsF dd }
  code := fun a c => (fldF dd a c).bind fun q => if q.2.mb then none else q.2.code

end Defs

/-- **`viewG` is the view of the record data it reads.** -/
theorem viewG_eq (S : Finset (PV x C b)) (rw : PV x C b → List Bool)
    (h : ∀ y ∈ S, (decRecG y (rw y)).isSome) :
    viewG S rw = some (vwOf (fun y => if y ∈ S then decRecG y (rw y) else none)) := by
  unfold viewG
  rw [if_pos h]
  rfl

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.viewG_eq
