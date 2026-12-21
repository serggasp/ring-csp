module

public import RingCSP.TM.T09Main
public import Algolean.Problems.SingleTapeTM.Encodings.SAT
public import RingCSP.Spec

@[expose] public section

namespace RingCSP.TM

open Cslib.Turing (SingleTapeTM)
open Algolean.Problems.SAT Algolean.Algorithms.Alphabet

/-- The block code of `encodingOver`: one code symbol, written over `Γ`. -/
noncomputable def overBlk (Γ : Type) [Nontrivial Γ] (s : CodeSymbol) : List Γ :=
  (finiteWordsOver CodeSymbol Γ).encode [s]

theorem card_codeSymbol : Fintype.card CodeSymbol = 8 := by
  simp [CodeSymbol, Algolean.Algorithms.Alphabet.Extended]

theorem length_overBlk (Γ : Type) [Nontrivial Γ] (s : CodeSymbol) :
    (overBlk Γ s).length = 8 := by
  simp [overBlk]

theorem overBlk_injective (Γ : Type) [Nontrivial Γ] : Function.Injective (overBlk Γ) := by
  intro s s' h
  have := (finiteWordsOver CodeSymbol Γ).encode_injective h
  simpa using this

theorem encodingOver_encode_eq_flatMap (Γ : Type) [Nontrivial Γ] (F : CNF Variable) :
    (encodingOver (Γ := Γ)).encode F = (encoding.encode F).flatMap (overBlk Γ) := by
  rw [encodingOver_encode_eq_formulaPrefix, encoding_encode_eq_formulaPrefix, List.flatMap_append]
  simp only [List.flatMap_singleton]
  rfl

/-- **Phase T for `encodingOver`.** The machine reads `encodingOver.encode F` and simulates the
TM2 on the code `(encoding.encode F).flatMap code`. -/
theorem tm2_single_tape_encodingOver (tm : Turing.FinTM2) (hfin : ∀ k, Finite (tm.Γ k))
    (code : CodeSymbol → List (tm.Γ tm.k₀)) (hcode : ∀ s, (code s).length = 8) :
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : SingleTapeTM Γ) (outΓ : tm.Γ tm.k₁ → Γ) (C : ℕ), Function.Injective outΓ ∧
      ∀ (F : CNF Variable) (l : List (tm.Γ tm.k₁)) (t : ℕ),
        Nonempty (Turing.TM2OutputsInTime tm ((encoding.encode F).flatMap code) (some l) t) →
        M.OutputsWithinTime ((encodingOver (Γ := Γ)).encode F) (l.map outΓ)
          (C * (t + ((encodingOver (Γ := Γ)).encode F).length + 1) ^ 2) := by
  obtain ⟨Γ, i₁, i₂, i₃, i₄, outΓ, hout, H⟩ := tm2_single_tape tm hfin
  obtain ⟨M, C, hM⟩ := H CodeSymbol (overBlk Γ) code 8 (length_overBlk Γ) hcode
    (overBlk_injective Γ)
  refine ⟨Γ, i₁, i₂, i₃, i₄, M, outΓ, C, hout, fun F l t h => ?_⟩
  rw [encodingOver_encode_eq_flatMap]
  exact hM _ l t h

/-- The shape needed by `RingCSPSpec.CountsWithin` (K04): a TM2 on Bool words (Mathlib's
`TM2ComputableAux Bool Bool`) that outputs `natWord (countSat F)` on a width-8 Bool code of
`encoding.encode F` within `τ F` steps gives a Cslib machine counting within
`C (τ F + |encodingOver.encode F| + 1)^2` (then use `RelatesWithinSteps.mono` for
`RingCSPSpec.timeBound`). -/
theorem countsWithin_of_tm2 (N : Turing.TM2ComputableAux Bool Bool)
    (hfin : ∀ k, Finite (N.tm.Γ k)) (code : CodeSymbol → List Bool)
    (hcode : ∀ s, (code s).length = 8) (k : ℕ) (τ : CNF Variable → ℕ)
    (hrun : ∀ F, RingCSPSpec.IsKCNF k F →
      Nonempty (Turing.TM2OutputsInTime N.tm
        (((encoding.encode F).flatMap code).map N.inputAlphabet.symm)
        (some ((RingCSPSpec.natWord (RingCSPSpec.countSat F)).map N.outputAlphabet.symm)) (τ F))) :
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : SingleTapeTM Γ) (out : Bool → Γ) (C : ℕ), Function.Injective out ∧
      RingCSPSpec.CountsWithin M k out
        (fun F => C * (τ F + ((encodingOver (Γ := Γ)).encode F).length + 1) ^ 2) := by
  obtain ⟨Γ, i₁, i₂, i₃, i₄, M, outΓ, C, hout, hM⟩ := tm2_single_tape_encodingOver N.tm hfin
    (fun s => (code s).map N.inputAlphabet.symm) (by simpa using hcode)
  refine ⟨Γ, i₁, i₂, i₃, i₄, M, outΓ ∘ N.outputAlphabet.symm, C,
    hout.comp N.outputAlphabet.symm.injective, fun F hF => ?_⟩
  have h := hM F _ (τ F) (by simpa [List.map_flatMap] using hrun F hF)
  simpa [List.map_map] using h

end RingCSP.TM
