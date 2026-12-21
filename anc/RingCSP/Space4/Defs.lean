module

public import RingCSP.SpecSpace4
public import RingCSP.Space2.RDefs
public import RingCSP.Costs.LinBitDefs

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecCosts RingCSP.Space2
  RingCSP.Group2.Mps RingCSP.Costs.Lin

/-! ### Renaming queries -/

/-- Rename the query of a register instruction. -/
def RInstr.mapQ {Q Q' : Type} (g : Q → Q') : RInstr Q → RInstr Q'
  | .zero d => .zero d
  | .one d => .one d
  | .neg d i => .neg d i
  | .add d i j => .add d i j
  | .mul d i j => .mul d i j
  | .query d q => .query d (g q)

/-! ### Register algorithm → straight-line algorithm -/

/-- A straight-line instruction with shape queries as an instruction of `RingCSPSpec`. -/
def oToInstr (S : Shape) : OInstr (SQuery S) → Instr S
  | .zero => .zero
  | .one => .one
  | .neg i => .neg i
  | .add i j => .add i j
  | .mul i j => .mul i j
  | .query q => .eval q.1 q.2

/-- The straight-line algorithm of a register algorithm: `toOProg`, read as `RingCSPSpec`
instructions. Its last result is register `0` of the register program. -/
def toSLPAlg (A : RAlg) : Alg := fun S => (toOProg (A S)).map (oToInstr S)

/-! ### The coefficient subprograms of `it:linear-sparse` as register programs -/

/-- The value of the subprogram for the coefficient query `q`, as a function of the oracle of
polarities and columns (the case split of `subQ`). -/
noncomputable def rsubQV (n s D : ℕ) (sh : List (List ℕ)) (q : CoefIdx (lP n sh) s D) :
    RingCSP.WR.OVal (LQ n s) := fun R _ h => by
  classical
  exact match toQuery (lM n sh) (lM_p_pos n sh) q.1 q.2.1 with
    | ⟨c, i, ℓ, y, ℓ'⟩ =>
      if hc : (c : ℕ) < n then
        (if (y : ℕ) = 1 then h (.inr (⟨c, hc⟩, fun j => (q.2.2 j : ℕ)))
          else if q.2.2 = 0 then 1 else 0)
      else if q.2.2 ≠ 0 then 0
      else if (ℓ : ℕ) = 1 then
        (if ((i : ℕ) + 1 = (lM n sh).arity c ∨ (ℓ' : ℕ) = 1) then 1 else 0)
      else if (((i : ℕ) + 1 = (lM n sh).arity c ∨ (ℓ' : ℕ) = 1) ↔ (y : ℕ) = 1) then
        h (.inl (c - n, i))
      else 1 - h (.inl (c - n, i))

/-- The subprogram for the coefficient query `q` as a register program at base `r` (result in
register `r`; scratch register `r + 1`). -/
noncomputable def rsubQ (n s D : ℕ) (sh : List (List ℕ)) (q : CoefIdx (lP n sh) s D) :
    RP (LQ n s) := fun r => by
  classical
  exact match toQuery (lM n sh) (lM_p_pos n sh) q.1 q.2.1 with
    | ⟨c, i, ℓ, y, ℓ'⟩ =>
      if hc : (c : ℕ) < n then
        (if (y : ℕ) = 1 then [.query r (.inr (⟨c, hc⟩, fun j => (q.2.2 j : ℕ)))]
          else if q.2.2 = 0 then [.one r] else [.zero r])
      else if q.2.2 ≠ 0 then [.zero r]
      else if (ℓ : ℕ) = 1 then
        (if ((i : ℕ) + 1 = (lM n sh).arity c ∨ (ℓ' : ℕ) = 1) then [.one r] else [.zero r])
      else if (((i : ℕ) + 1 = (lM n sh).arity c ∨ (ℓ' : ℕ) = 1) ↔ (y : ℕ) = 1) then
        [.query r (.inl (c - n, i))]
      else [.one (r + 1), .query r (.inl (c - n, i)), .neg r r, .add r r (r + 1)]

end RingCSP.Space4
