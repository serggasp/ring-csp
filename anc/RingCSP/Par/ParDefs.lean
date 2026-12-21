module

public import RingCSP.SpecParity

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

/-! ## Parameters -/

/-- The block length `2n² + 1`. -/
def Bp (n : ℕ) : ℕ := 2 * n ^ 2 + 1

/-- The ring size `D = (2n² + 1)(nW + 1)`. -/
def Dp (n W : ℕ) : ℕ := Bp n * (n * W + 1)

/-- The exponent of `v`: `(2n²+1) w(v) + ω(v)`. -/
def eExp (n : ℕ) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) (v : Fin n) : ℕ :=
  Bp n * w v + (ω v : ℕ)

/-- `e(X) = Σ_{v ∈ X} e(v)`. -/
def eSum {n : ℕ} (e : Fin n → ℕ) (X : Finset (Fin n)) : ℕ := ∑ v ∈ X, e v

/-! ## Isolation -/

/-- `ω(X) = Σ_{v ∈ X} ω(v)` for `ω : Fin n → Fin K`. -/
def osum {n K : ℕ} (ω : Fin n → Fin K) (X : Finset (Fin n)) : ℕ := ∑ v ∈ X, (ω v : ℕ)

/-- `𝓕` has a unique member of least `ω`. -/
def IsoUnique {n K : ℕ} (𝓕 : Finset (Finset (Fin n))) (ω : Fin n → Fin K) : Prop :=
  ∃ X ∈ 𝓕, ∀ Y ∈ 𝓕, Y ≠ X → osum ω X < osum ω Y

/-- `v` is singular: two members of `𝓕` of least `ω`, one containing `v` and one not. -/
def Singular {n K : ℕ} (𝓕 : Finset (Finset (Fin n))) (ω : Fin n → Fin K) (v : Fin n) : Prop :=
  ∃ X ∈ 𝓕, ∃ Y ∈ 𝓕, v ∈ X ∧ v ∉ Y ∧ osum ω X = osum ω Y ∧ ∀ Z ∈ 𝓕, osum ω X ≤ osum ω Z

/-- The members of `𝓕` of least weight. -/
noncomputable def minFam {n : ℕ} (𝓕 : Finset (Finset (Fin n))) (w : Fin n → ℕ) :
    Finset (Finset (Fin n)) := by
  classical
  exact 𝓕.filter fun X => ((wsum w X : ℕ) : WithTop ℕ) = wStar 𝓕 w

/-! ## Programs: prefix and substitution -/

/-- What a query of the inner program becomes. -/
inductive QRef where
  | zero
  | one
  | reg (i : ℕ)

/-- Shift the operands of a program by `off` and replace a query `q` by `σ q`: a constant, or a
copy `reg r + reg z` of register `r` (`z` the index of a zero register). -/
def substI {Q Q' : Type} (off z : ℕ) (σ : Q → QRef) : OInstr Q → OInstr Q'
  | .zero => .zero
  | .one => .one
  | .neg i => .neg (i + off)
  | .add i j => .add (i + off) (j + off)
  | .mul i j => .mul (i + off) (j + off)
  | .query q => match σ q with
    | .zero => .zero
    | .one => .one
    | .reg r => .add r z

/-- `substI` on a whole program. -/
def substQ {Q Q' : Type} (off z : ℕ) (σ : Q → QRef) (P : List (OInstr Q)) : List (OInstr Q') :=
  P.map (substI off z σ)

/-- The value of a reference, given the prefix registers. -/
def QRef.val {R : Type} [CommRing R] (regs : List R) : QRef → R
  | .zero => 0
  | .one => 1
  | .reg r => regs.getD r 0

/-- The block of `v` at offset `o`: `t^{w(v)}`, then `B − 1` multiplications by it (giving
`t^{B w(v)}` at `o + B − 1`), `t^{ω(v)}` at `o + B`, and their product at `o + B + 1`. -/
def blockV {n : ℕ} (B o : ℕ) (v : Fin n) : List (OInstr (DQ n)) :=
  [.query (.tw v)] ++ (List.range (B - 1)).map (fun j => .mul (o + j) o) ++
    [.query (.tr v), .mul (o + B - 1) (o + B)]

/-- The prefix: `0` (index 0), `1` (index 1), then the blocks of all `v`, each of length
`Bp n + 2`. -/
def pre (n : ℕ) : List (OInstr (DQ n)) :=
  [.zero, .one] ++ (List.finRange n).flatMap fun v : Fin n => blockV (Bp n) (2 + (v : ℕ) * (Bp n + 2)) v

/-- The index of `u_v = t^{e(v)}` in the results of `pre n`. -/
def uIdx (n : ℕ) (v : Fin n) : ℕ := 2 + v * (Bp n + 2) + Bp n + 1

/-! ## Route 1: `cor:weighted-rate` -/

/-- The formula of `I` with one unary constraint on `x_v` for every `v`. -/
def toWR {n : ℕ} (I : PInst n) : WRInst where
  n := I.N
  F := I.F
  m := n
  scope v := {I.xv v}

/-- The constraint values `u_v` at `x_v = 1` and `1` at `x_v = 0`. -/
def uVals {n : ℕ} (I : PInst n) {R : Type} [CommRing R] (u : Fin n → R) : (toWR I).Vals R :=
  fun v a => if a ⟨I.xv v, Finset.mem_singleton_self _⟩ then u v else 1

/-- The queries of route 1 as references into `pre n`. -/
def sigWR {n : ℕ} (I : PInst n) : (toWR I).Query → QRef :=
  fun q => if q.2 ⟨I.xv q.1, Finset.mem_singleton_self _⟩ then .reg (uIdx n q.1) else .one

/-- The program of route 1. -/
def progWR (AW : WRAlg) {n : ℕ} (I : PInst n) : List (OInstr (DQ n)) :=
  pre n ++ substQ (pre n).length 0 (sigWR I) (AW (toWR I) 1)

/-! ## Route 2: `thm:rcsp-sqrt` -/

/-- The shape of route 2: Boolean variables `Fin N`; constraints: the clauses (scope: their
variables), then one on `{x_v}` for each `v`, then one on `{x}` for each variable `x`. -/
def rShape {n : ℕ} (I : PInst n) : Shape where
  n := I.N
  m := I.F.length + n + I.N
  dom _ := 2
  dom_pos _ := by norm_num
  scope := Fin.addCases (Fin.addCases (fun c => ((I.F.get c).map Prod.fst).toFinset)
    (fun v => {I.xv v})) (fun x => {x})

/-- The queries of route 2 as references into `pre n`: a clause gives `1` if satisfied and `0`
otherwise, the constraint of `x_v` gives `u_v` or `1`, the others `1`. -/
noncomputable def sigS {n : ℕ} (I : PInst n) : EvalIdx (rShape I) → QRef := by
  classical
  exact fun q => Fin.addCases (motive := fun c : Fin ((rShape I).m) =>
      (rShape I).Assign ((rShape I).scope c) → QRef)
    (Fin.addCases (motive := fun c : Fin (I.F.length + n) =>
        (rShape I).Assign ((rShape I).scope (Fin.castAdd I.N c)) → QRef)
      (fun c y => if ∃ x : ((rShape I).scope (Fin.castAdd I.N (Fin.castAdd n c))),
          (x.val, decide ((y x : ℕ) = 1)) ∈ I.F.get c then .one else .zero)
      (fun v y => if ∃ x : ((rShape I).scope (Fin.castAdd I.N (Fin.natAdd I.F.length v))),
          x.val = I.xv v ∧ (y x : ℕ) = 1 then .reg (uIdx n v) else .one))
    (fun _ _ => .one) q.1 q.2

/-- The program of route 2. -/
noncomputable def progS (AS : Alg) {n : ℕ} (I : PInst n) : List (OInstr (DQ n)) :=
  pre n ++ substQ (pre n).length 0 (sigS I) ((AS (rShape I)).map (RingCSPSpecProg.ofInstr _))

/-! ## The algorithm -/

/-- The algorithm: a constant run if a clause is empty (then `Z = 0`); otherwise route 2 if its
shape is reduced and its program is shorter, else route 1. -/
noncomputable def parAlg (AW : WRAlg) (AS : Alg) (n W : ℕ) (I : PInst n) : PAlg n := by
  classical
  exact if [] ∈ I.F then [⟨Dp n W, Bp n, [.zero]⟩]
    else if (rShape I).Reduced ∧ (progS AS I).length < (progWR AW I).length
      then [⟨Dp n W, Bp n, progS AS I⟩]
      else [⟨Dp n W, Bp n, progWR AW I⟩]

end RingCSP.Par
