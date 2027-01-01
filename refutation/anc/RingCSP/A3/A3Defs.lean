module

public import RingCSP.SpecA3
public import RingCSP.Prog.BitDefs
public import RingCSP.Rcsp.PiecesDefs

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3

/-! ### Oracle renaming -/

/-- Rename the oracle queries of an instruction. -/
def mapQI {Q Q' : Type} (φ : Q → Q') : OInstr Q → OInstr Q'
  | .zero => .zero
  | .one => .one
  | .neg i => .neg i
  | .add i j => .add i j
  | .mul i j => .mul i j
  | .query q => .query (φ q)

/-- Rename the oracle queries of a program. -/
def mapQ {Q Q' : Type} (φ : Q → Q') (P : List (OInstr Q)) : List (OInstr Q') := P.map (mapQI φ)

/-! ### Ring operations as compiled programs -/

/-- No variable, two constraints with empty scope (the two operands). -/
def opShape : Shape where
  n := 0
  m := 2
  dom := fun x => x.elim0
  dom_pos := fun x => x.elim0
  scope := fun _ => ∅

/-- The unique assignment of an empty scope. -/
def opY (c : Fin opShape.m) : opShape.Assign (opShape.scope c) := fun x => x.1.elim0

/-- The source instruction of a ring operation on the results 0 and 1. -/
def opInstr : ROp → Instr opShape
  | .zero => .zero
  | .one => .one
  | .neg => .neg 0
  | .add => .add 0 1
  | .mul => .mul 0 1

/-- The source program: read the two operands, then apply the operation. -/
def opSrc (op : ROp) : List (Instr opShape) :=
  [.eval ⟨0, by decide⟩ (opY _), .eval ⟨1, by decide⟩ (opY _), opInstr op]

/-- Coefficient queries of `opShape` as operand queries. -/
def opIdxOf {s D : ℕ} (q : CoefIdx opShape s D) : OpIdx s D := (q.1, q.2.2)

/-! ### Balanced maps -/

/-- The maps `ι → Fin K` whose classes all have `|ι| / K` elements. -/
def balMaps (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℕ) : Finset (ι → Fin K) :=
  Finset.univ.filter fun π => ∀ A, (Finset.univ.filter fun a => π a = A).card = Fintype.card ι / K

/-! ### Quartic forms of the pieces -/

/-- `Σ_{x,y,u,v < 2^λ} A(x,y,u,v) · X_x Y_y Y_u X_v`. -/
noncomputable def quadForm (lam : ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℤ) :
    MvPolynomial (Fin (2 ^ lam) ⊕ Fin (2 ^ lam)) ℤ :=
  ∑ x : Fin (2 ^ lam), ∑ y : Fin (2 ^ lam), ∑ u : Fin (2 ^ lam), ∑ v : Fin (2 ^ lam),
    MvPolynomial.C (A x y u v) * MvPolynomial.X (Sum.inl x) * MvPolynomial.X (Sum.inr y) *
      MvPolynomial.X (Sum.inr u) * MvPolynomial.X (Sum.inl v)

open RingCSP.Rcsp.Pc in
/-- The number of labels of piece `θ` across the cut with fewer labels:
`min(R^row_θ, R^col_θ)` (the exact index sets `RowIdx`, `ColIdx` of `PiecesDefs`). -/
noncomputable def kPc (lam θ : ℕ) : ℕ :=
  min (Fintype.card (RowIdx (hch lam) (sθ lam θ))) (Fintype.card (ColIdx (hch lam) (sθ lam θ)))

end RingCSP.A3
