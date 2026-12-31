module

public import RingCSP.Steps.ChkDefs
public import VariableBound.Field.Defs

@[expose] public section

namespace RingCSP.Steps

open PaddedDescent.F RingCSPSpecSteps

/-- The least `r̄ < 3β + 4` with `3^r̄ 2^β < 4^r̄` (`0` if there is none). -/
def rbF (β : ℕ) : ℕ :=
  ((List.range (3 * β + 4)).find? fun r => decide (3 ^ r * 2 ^ β < 4 ^ r)).getD 0

/-- The least `t̄ < m + r̄ + 2` with `m (1 + p(n̄))^r̄ ≤ 2^t̄` (`0` if there is none). -/
def tbF (m nb rb : ℕ) : ℕ :=
  ((List.range (m + rb + 2)).find? fun c =>
    decide ((m : ℚ) * (1 + AppVariables.pp nb) ^ rb ≤ 2 ^ c)).getD 0

instance (m nb rb tb : ℕ) (L : List (List ℕ)) : Decidable (VariableBound.StructD m nb rb tb L) := by
  unfold VariableBound.StructD; infer_instance

/-- `StructD` as a Boolean. -/
def structB (m nb rb tb : ℕ) (L : List (List ℕ)) : Bool := decide (VariableBound.StructD m nb rb tb L)

/-- The oracle, asked only on lists with `StructD`. -/
def evW (ev : List (List ℕ) → ℤ) (m nb rb tb : ℕ) (L : List (List ℕ)) : ℤ :=
  if structB m nb rb tb L then ev L else 0

/-- The parameters `(m, β, r̄, t̄)` of the search for `n`, `n̄` and `F`. -/
def parA (n nb : ℕ) (F : FmlS) : ℕ × ℕ × ℕ × ℕ :=
  let m := F.length
  let β := AppVariables.beta n m nb
  let rb := rbF β
  (m, β, rb, tbF m nb rb)

/-- The search of `PropChecksA`. -/
def srchA (pad : List Unit) (ev : List (List ℕ) → ℤ) (n nb : ℕ) (F : FmlS) : List (List ℕ) :=
  VariableBound.searchD pad
    (evW ev (parA n nb F).1 nb (parA n nb F).2.2.1 (parA n nb F).2.2.2)
    (VariableBound.Fld.famD (parA n nb F).1 (Nat.log 2 nb)) (parA n nb F).1 nb (parA n nb F).2.1
    (parA n nb F).2.2.1 (parA n nb F).2.2.2

/-- The clauses of `F` violated by `φ`, by index. -/
def violIdx (n : ℕ) (F : FmlS) (φ : Asg n) : Finset (Fin F.length) :=
  Finset.univ.filter fun i => Viol φ (toCl n (F.get i))

end RingCSP.Steps
