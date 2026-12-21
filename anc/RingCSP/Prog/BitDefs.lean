module

public import RingCSP.SpecProg

@[expose] public section

namespace RingCSP.Prog.Bit

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg

/-- The coefficient table of an element of the truncated ring: the coefficient of `t^e` of a
representative (independent of the representative, `TruncCoef.lean`). -/
noncomputable def tcoef {s N D : ℕ} (x : TruncRing s N D) (e : Exps s D) : ZMod (2 ^ N) :=
  (Classical.choose (Ideal.Quotient.mk_surjective x)).coeff (expOf e)

/-- The number of exponent vectors. -/
abbrev KK (s D : ℕ) : ℕ := Fintype.card (Exps s D)

/-- An enumeration of the exponent vectors. -/
noncomputable def eix (s D : ℕ) : Exps s D ≃ Fin (KK s D) := Fintype.equivFin _

/-- Sub-block length. -/
abbrev sb (s D : ℕ) : ℕ := 2 * KK s D + 1

/-- Block length. -/
abbrev bl (s D : ℕ) : ℕ := KK s D * sb s D

/-- Where block `k` reads coefficient `e` of source register `i`. -/
noncomputable def loc (s D k i : ℕ) (e : Exps s D) : ℕ :=
  if i < k then 1 + i * bl s D + (eix s D e : ℕ) * sb s D + 2 * KK s D else 0

/-- `a ≤ e` in every coordinate. -/
def leE {s D : ℕ} (a e : Exps s D) : Prop := ∀ i, (a i : ℕ) ≤ e i

instance {s D : ℕ} (a e : Exps s D) : Decidable (leE a e) := by unfold leE; infer_instance

/-- `e - a` (truncated in every coordinate). -/
def subE {s D : ℕ} (e a : Exps s D) : Exps s D :=
  fun i => ⟨(e i : ℕ) - a i, by omega⟩

/-- The single instruction for coefficient `e` of a non-product instruction. -/
noncomputable def single {S : Shape} {s D : ℕ} (k : ℕ) (e : Exps s D) :
    Instr S → OInstr (CoefIdx S s D)
  | .zero => .zero
  | .one => if e = 0 then .one else .zero
  | .neg i => .neg (loc s D k i e)
  | .add i j => .add (loc s D k i e) (loc s D k j e)
  | .mul _ _ => .zero
  | .eval c y => .query ⟨c, y, e⟩

/-- The sub-block for coefficient `e` of source instruction `k`, starting at index `n`. -/
noncomputable def subBlock {S : Shape} {s D : ℕ} (k : ℕ) (ins : Instr S) (n : ℕ)
    (e : Exps s D) : List (OInstr (CoefIdx S s D)) :=
  match ins with
  | .mul i j => .zero :: (List.finRange (KK s D)).flatMap (fun (t : Fin (KK s D)) =>
      let a := (eix s D).symm t
      [if leE a e then .mul (loc s D k i a) (loc s D k j (subE e a)) else .zero,
        .add (n + 2 * (t : ℕ)) (n + 2 * (t : ℕ) + 1)])
  | ins => List.replicate (2 * KK s D) .zero ++ [single k e ins]

/-- The block of source instruction `k`. -/
noncomputable def block {S : Shape} (s D k : ℕ) (ins : Instr S) : List (OInstr (CoefIdx S s D)) :=
  (List.finRange (KK s D)).flatMap (fun (t : Fin (KK s D)) =>
    subBlock k ins (1 + k * bl s D + (t : ℕ) * sb s D) ((eix s D).symm t))

/-- The blocks of the instructions `P`, the first being source instruction `k`. -/
noncomputable def compAux {S : Shape} (s D : ℕ) : ℕ → List (Instr S) → List (OInstr (CoefIdx S s D))
  | _, [] => []
  | k, ins :: P => block s D k ins ++ compAux s D (k + 1) P

/-- The compiled program. -/
noncomputable def compile {S : Shape} (s D : ℕ) (P : List (Instr S)) :
    List (OInstr (CoefIdx S s D)) :=
  .zero :: compAux s D 0 P

end RingCSP.Prog.Bit
