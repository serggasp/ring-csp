/-
Sanity checks for the draft statements of batch 7 (`Batch7.lean`): the bit formats and the encoding
helpers compute as intended on small cases, and the statements elaborate with the expected types.
-/
import PaperII.Spec.Batch7

namespace PaperII.Batch7.Sanity

open PF RedF

/-! Bit formats. -/

example : natBits 4 5 = [false, true, false, true] := by decide
example : natBits 0 7 = [] := by decide
example : relOfWord (relWord .lt) = some .lt := by decide
example : relOfWord (relWord .eq) = some .eq := by decide
example : relOfWord (relWord .gt) = some .gt := by decide
example : relOfWord [true, true] = none := by decide

/-! Encoding helpers. -/

example : gamma 0 = [true] := by decide
example : gamma 2 = [false, true, true] := by decide
example : gamma 3 = [false, false, true, false, false] := by decide
example : zig 0 = 0 ∧ zig (-1) = 1 ∧ zig 1 = 2 ∧ zig (-2) = 3 := by decide
example : st4 0 = .none ∧ st4 3 = .conflict := by decide

/-! The statements elaborate as propositions; the final statement has the interface of batch 5. -/

example : Prop := EncCopyGraphM
example : Prop := EncKruskalM
example : Prop := EncCountM
example : Prop := EncRecordFixedM
example : Prop := EncRoundingFixedM
example : Prop := EncTreePartM
example : Prop := EncBijectionFixedM
example : Prop := EncPayloadFixedM
example : Prop := EncParametersFixedM
example : Prop := ProofClassesM

example (h : EncReductionFixedExplicit) (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) :
    ∃ N0 : ℕ, ∀ Nstar : ℕ, N0 ≤ Nstar → PaperII.Batch5.Enc.FixedSpec B C (decF B C) (redF B C Nstar) :=
  h B C hB hC

end PaperII.Batch7.Sanity
