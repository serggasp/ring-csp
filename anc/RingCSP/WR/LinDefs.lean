module

public import RingCSP.SpecWRate
public import RingCSP.Prog.BitDefs

@[expose] public section

namespace RingCSP.WR.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSP.Prog.Bit

/-- One unary constraint `{i}` on every variable `i`. -/
def linI (n : ℕ) (F : Clauses n) : WRInst := ⟨n, F, n, fun i => {i}⟩

/-- The Part A shape with Boolean domains and the scopes `{i}`. -/
def linShape (n : ℕ) : Shape := ⟨n, n, fun _ => 2, fun _ => by norm_num, fun i => {i}⟩

/-- A query of `linI` as an evaluation of `linShape`. -/
def toIns {n : ℕ} {F : Clauses n} : OInstr (linI n F).Query → Instr (linShape n)
  | .zero => .zero
  | .one => .one
  | .neg i => .neg i
  | .add i j => .add i j
  | .mul i j => .mul i j
  | .query q => .eval q.1 (fun x => (if q.2 x then (1 : Fin 2) else 0 : Fin 2))

/-- Coefficient queries of the compiled program as instructions over `linOracle`. -/
def postQ (n s W : ℕ) : OInstr (CoefIdx (linShape n) s (n * W)) → OInstr (LinQuery n s W)
  | .zero => .zero
  | .one => .one
  | .neg i => .neg i
  | .add i j => .add i j
  | .mul i j => .mul i j
  | .query q =>
    if ((q.2.1 ⟨q.1, Finset.mem_singleton_self q.1⟩ : Fin 2) : ℕ) = 1 then
      (if he : ∀ j, (q.2.2 j : ℕ) ≤ W then .query (q.1, fun j => ⟨q.2.2 j, Nat.lt_succ_of_le (he j)⟩)
        else .zero)
    else (if q.2.2 = 0 then .one else .zero)

/-- The program over `ℤ/2^{n+1}` built from an algorithm `A` of `ThmWeightedRate`. -/
noncomputable def linProg (A : WRAlg) (n s W : ℕ) (F : Clauses n) : List (OInstr (LinQuery n s W)) :=
  (compile s (n * W) ((A (linI n F) (n + 1)).map toIns)).map (postQ n s W)

/-- Where coefficient `v` of the result sits. -/
noncomputable def linOut (A : WRAlg) (n s W : ℕ) (F : Clauses n) (v : Exps s (n * W)) : ℕ :=
  loc s (n * W) (A (linI n F) (n + 1)).length ((A (linI n F) (n + 1)).length - 1) v

/-- `t^{a_{·,c}}` in `ℤ[t_1, …, t_s]`. -/
noncomputable def tPow {n s W : ℕ} (a : Fin s → Fin n → Fin (W + 1)) (c : Fin n) :
    MvPolynomial (Fin s) ℤ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (a j c : ℕ)) 1

/-- The constraint values over the truncated ring: `t^{a_{·,c}}` at `x_c = 1`, `1` at `x_c = 0`. -/
noncomputable def linG {n s W : ℕ} (a : Fin s → Fin n → Fin (W + 1)) :
    Fns (linShape n) (TruncRing s (n + 1) (n * W)) :=
  fun c y => if ((y ⟨c, Finset.mem_singleton_self c⟩ : Fin 2) : ℕ) = 1 then
    truncMap s (n + 1) (n * W) (tPow a c) else 1

end RingCSP.WR.Lin
