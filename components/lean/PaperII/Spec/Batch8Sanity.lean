/-
Sanity checks for the batch-8 statements (`PaperII/Spec/Batch8a.lean` to `Batch8d.lean`):
evaluations of the computable constructions on tiny inputs and the types of the statements.
Nothing here proves a statement of the paper.
-/
import PaperII.Spec.Batch8e

namespace PaperII.Batch8.Sanity

open PaperII.Batch8.G

/-! ### Parameters -/

/-- `t_0 = 4`, `t_1 = 2^{2+1+1} = 16`, `t_2 = 2^{4+2+1} = 128`; `P_0 = 1`, `P_1 = 4`, `P_2 = 64`. -/
example : tStd 0 = 4 ∧ tStd 1 = 16 ∧ tStd 2 = 128 := by decide
example : PStd 0 = 1 ∧ PStd 1 = 4 ∧ PStd 2 = 64 := by decide

/-- `h = min{i : P_i ≥ ℓ²}`: `ℓ = 1` gives `h = 0`; `ℓ = 2` gives `h = 1` (`P_1 = 4`); `ℓ = 3`
gives `h = 2` (`P_1 = 4 < 9 ≤ 64`); `ℓ = 12` gives `h = 3` (`P_2 = 64 < 144`). -/
example : hStd 1 = 0 ∧ hStd 2 = 1 ∧ hStd 3 = 2 := by decide
example : hStd 12 = 3 := by decide

/-- The standard parameters with `ℓ = 3`, `N = 10`: `Δ_s = 9`, `k_* = ⌈10/3⌉ = 4`, `B_e = 9`. -/
example : (GParams.std 3 10).Δs = 9 ∧ (GParams.std 3 10).kstar = 4 ∧ (GParams.std 3 10).Be = 9 ∧
    (GParams.std 3 10).h = 2 := by decide

/-! ### Words and the parity coefficients -/

/-- `natBits` writes the most significant bit first. -/
example : natBits 3 5 = [true, false, true] ∧ natBits 4 1 = [false, false, false, true] := by decide

/-- `c(Y)`: `1`, `-1`, `2`, `-4` for `|Y| = 0, 1, 2, 3`. -/
example : parC 0 = 1 ∧ parC 1 = -1 ∧ parC 2 = 2 ∧ parC 3 = -4 := by decide

/-! ### The statements -/

#check (StripM : Prop)
#check (ScanExactM : Prop)
#check (CheckProgM : Prop)
#check (TranscriptM : Prop)
#check (RowsM : Prop)
#check (MarksM : Prop)
#check (ParityM : Prop)
#check (TrialSumM : Prop)
#check (RecordIdentityM : Prop)
#check (LocalityM : Prop)
#check (FinalSumM : Prop)
#check (PathsM : Prop)
#check (AssemblyPotM : Prop)
#check (BlocksM : Prop)
#check (RoutingM : Prop)

end PaperII.Batch8.Sanity
