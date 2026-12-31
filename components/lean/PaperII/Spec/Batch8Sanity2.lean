/-
Sanity checks for the batch-8 statements of parts f to h (`PaperII/Spec/Batch8f.lean` to
`Batch8h.lean`): evaluations of small computable pieces, and the types and shapes of the
statements. Nothing here proves a statement of the paper.
-/
import PaperII.Spec.Batch8h

namespace PaperII.Batch8.Sanity2

open PaperII.Batch5.Enc PaperII.Batch8.G

/-! ### Potential vertices: side keys -/

/-- Owner arcs and guards have the issuer at the head (side key `1` at the issuer's end); listed
and threshold arcs have it at the tail. -/
example : hostSide 0 3 3 = 1 ∧ hostSide 0 3 5 = 0 ∧ hostSide 2 3 3 = 1 ∧ hostSide 1 3 3 = 0 ∧
    hostSide 1 3 5 = 1 ∧ hostSide 3 3 3 = 0 := by decide

/-- The keys order anchors before permanent ports before hosted ports. -/
example : potKey (0, 4, 0, 0, 0, 0) < potKey (1, 0, 0, 0, 0, 0) ∧
    potKey (1, 9, 0, 0, 0, 0) < potKey (2, 0, 0, 1, 1, 1) := by decide

/-! ### Instructions -/

/-- A scalar read of the length of `list_1` at home `(tl, 2)` with claimed value `3`. -/
example : serOb (.sread (.tl, 2) (.len 1) 3) = [0, 0, 2, 3, 1, 3] := by decide

/-- A prefix test with one operand with home gives one instruction, carrying the code of the
test; one without any home gives none; one with two homes gives two. -/
example : (instrsC [Oblig.pref ⟨some (.tl, 1), .self 0⟩ ⟨none, .pos 0⟩ 5] [⟨1, true, []⟩]) =
    [(⟨.tl, 1, .pref ⟨some (.tl, 1), .self 0⟩ ⟨none, .pos 0⟩ 5⟩, some ⟨1, true, []⟩)] := by decide
example : instrsC [Oblig.pref ⟨none, .pos 0⟩ ⟨none, .pos 1⟩ 5] [⟨1, true, []⟩] = [] := by decide
example : (instrsC [Oblig.pref ⟨some (.tl, 1), .self 0⟩ ⟨some (.hd, 0), .keyB⟩ 5]
    [⟨1, true, []⟩]).length = 2 := by decide

/-- The second prefix test gets the second code. -/
example : ((instrsC [Oblig.pref ⟨some (.tl, 1), .self 0⟩ ⟨none, .pos 0⟩ 5,
    Oblig.pref ⟨some (.hd, 2), .self 0⟩ ⟨none, .pos 0⟩ 7] [⟨1, true, []⟩, ⟨2, true, []⟩]).map
      Prod.snd) = [some ⟨1, true, []⟩, some ⟨2, true, []⟩] := by decide

/-! ### Signs of kept outer indices -/

example : sgnPar 4 = 1 ∧ sgnPar 3 = -1 ∧ sgnPar (-3) = -1 := by decide

/-! ### The statements -/

#check (NamingPotM : Prop)
#check (FinalSumNuM : Prop)
#check (PotEmbedM : Prop)
#check (EncPayloadGM : Prop)
#check (EncBijectionGM : Prop)
#check (EncParametersGM : Prop)
#check (ProofClassesGM : Prop)
#check (RedG.EncReductionExplicit : Prop)

/-- The local systems have the interface of Batch 6, with `U` the outputs of `ℒ_{𝔟,F,𝔛}` and none
for the trial system. -/
noncomputable example (x : RedInput) (C : ℕ) (b : ExtBranch (keyData x C))
    (S : List (Row (keyData x C))) (X : PaperII.Batch6.Expo.Cand (nPV x C b)) :
    PaperII.Batch6.Loc.LocalSystem x.U.card := Lsys b S X
noncomputable example (x : RedInput) (C : ℕ) (b : ExtBranch (keyData x C))
    (S : List (Row (keyData x C))) : PaperII.Batch6.Loc.LocalSystem 0 := Ltr b S

/-- The final statement is the frozen interface `GenSpec` for the explicit decoder and reduction,
for every large enough `N_*`. -/
example : RedG.EncReductionExplicit ↔ ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ N0 : ℕ, ∀ Nstar : ℕ,
    N0 ≤ Nstar → GenSpec B C (RedG.decG B C) (RedG.redG B C Nstar) := Iff.rfl

end PaperII.Batch8.Sanity2
