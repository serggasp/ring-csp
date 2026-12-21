module

public import RingCSP.SpecSpace2
public import RingCSP.Space.SpaceDefs
public import RingCSP.WR.WRDefs
public import RingCSP.WR.LinDefs
public import RingCSP.Par.ConnDefs

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecSpace RingCSPSpecSpace2 RingCSP.Space Finset
open RingCSP.WR

variable {Q Q' : Type}

/-! ## Base-register programs -/

/-- A program at a base register: `P r` writes its result into `r`. -/
abbrev RP (Q : Type) : Type := ℕ → List (RInstr Q)

/-- `P r` names only the registers `r, …, r + k − 1`, for every `r`. -/
def RRegsIn (P : RP Q) (k : ℕ) : Prop :=
  ∀ r, ∀ ins ∈ P r, ∀ i ∈ ins.regs, r ≤ i ∧ i < r + k

/-- `P r` leaves `v` in register `r`, from every start contents of the registers, over every
commutative ring with property `C`. -/
def RCorrectAt (P : RP Q) (C : (R : Type) → [CommRing R] → Prop) (v : OVal Q) : Prop :=
  ∀ (r : ℕ) (R : Type) [CommRing R], C R → ∀ (h : Q → R) (regs : ℕ → R),
    rrunFrom h regs (P r) r = v R h

/-- The sum of the `P i`, `i ∈ l`. -/
def rsumL {ι : Type} (P : ι → RP Q) (l : List ι) : RP Q :=
  fun r => .zero r :: l.flatMap fun i => P i (r + 1) ++ [.add r r (r + 1)]

/-- The product of the `P i`, `i ∈ l`. -/
def rprodL {ι : Type} (P : ι → RP Q) (l : List ι) : RP Q :=
  fun r => .one r :: l.flatMap fun i => P i (r + 1) ++ [.mul r r (r + 1)]

/-- The product of two programs. -/
def rmulP (P P' : RP Q) : RP Q := fun r => P r ++ P' (r + 1) ++ [.mul r r (r + 1)]

/-- An integer constant (`rConst`, uses `r` and `r + 1`). -/
def rconstP (z : ℤ) : RP Q := fun r => rConst z r

/-- The one-instruction program of a weight. -/
def rWE : WE Q → RP Q
  | .zero => fun r => [.zero r]
  | .one => fun r => [.one r]
  | .q x => fun r => [.query r x]

/-- Shift every register of an instruction by `o`. -/
def rshiftI (o : ℕ) : RInstr Q → RInstr Q
  | .zero d => .zero (d + o)
  | .one d => .one (d + o)
  | .neg d i => .neg (d + o) (i + o)
  | .add d i j => .add (d + o) (i + o) (j + o)
  | .mul d i j => .mul (d + o) (i + o) (j + o)
  | .query d q => .query (d + o) q

/-- Shift every register of a program by `o`. -/
def rshift (o : ℕ) (P : List (RInstr Q)) : List (RInstr Q) := P.map (rshiftI o)

/-- Substitute one instruction: a query `q` with destination `d` becomes `σ q B` and the copy of
register `B` into `d`. -/
def rSubstI (σ : Q' → RP Q) (B : ℕ) : RInstr Q' → List (RInstr Q)
  | .zero d => [.zero d]
  | .one d => [.one d]
  | .neg d i => [.neg d i]
  | .add d i j => [.add d i j]
  | .mul d i j => [.mul d i j]
  | .query d q => σ q B ++ [.neg d B, .neg d d]

/-- Substitute the programs `σ q` (run at base `B`) for the queries of `P`. -/
def rSubst (σ : Q' → RP Q) (B : ℕ) (P : List (RInstr Q')) : List (RInstr Q) :=
  P.flatMap (rSubstI σ B)

/-- `P` at base `r` with its queries substituted: first the registers `r, …, r + rNumRegs P` are
zeroed (`P` is only known to be correct from zero registers), then `P` shifted to `r` runs with
the query programs at base `r + rNumRegs P + 1`, above `P`'s registers. -/
def rSubstAt (σ : Q' → RP Q) (P : List (RInstr Q')) : RP Q :=
  fun r => (List.range (rNumRegs P + 1)).map (fun i => .zero (r + i)) ++
    rSubst σ (r + rNumRegs P + 1) (rshift r P)

/-! ## Mirrors of the WR programs -/

section WR

open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv)

/-- Mirror of `nodeProg`. -/
noncomputable def rnodeProg (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n)
    (q : EvalIdx (netShape g n D y)) : RP Q :=
  rsumL (fun z => rmulP (rconstP (WD g n D y true q.1 z))
      (rprodL (fun i : ℕ => if hi : q.1.val * qv g n + i < n then
          rWE (w ⟨_, hi⟩ (z.getD i false)) else fun r => [.one r]) (List.range (qv g n))))
    (agreeZ g n D y q.1 q.2).toList

/-- Mirror of `profProg`: the register program `A₀` of `SpaceRcspSqrt` for `netShape`, its
queries replaced by the node programs (recomputed at each use). -/
noncomputable def rprofProg (A₀ : RAlg) (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n) : RP Q :=
  rSubstAt (rnodeProg g n D y w) (A₀ (netShape g n D y))

/-- Mirror of `sparseProg`. -/
noncomputable def rsparseProg (A₀ : RAlg) (k n Δ ν : ℕ) (Φ : Fml) (w : Wts Q n) : RP Q :=
  rsumL (fun y => rprofProg A₀ (gW n) n (Φ, chk n Δ Φ) y w)
    (admList k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ))

/-- Mirror of `bruteProg`. -/
noncomputable def rbruteProg (n : ℕ) (ψ : Fml) (w : Wts Q n) : RP Q :=
  rsumL (fun σ : Fin n → Bool => rprodL (fun v => rWE (w v (σ v))) (List.finRange n))
    (univ.filter fun σ : Fin n → Bool => SatF ψ σ).toList

/-- Mirror of `coreProg`. -/
noncomputable def rcoreProg (A₀ : RAlg) (k n ν : ℕ) (ψ : Fml) (w : Wts Q n) : RP Q :=
  rsumL (fun y => rsumL (fun α =>
      if [] ∈ restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y) then
        fun r => [.zero r]
      else rsparseProg A₀ k n (ΔW k n) ν
        (restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y))
        (wR w (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α))
      (hAsg (heavy n (ΔW k n) (RingCSP.Main.leafG y))).toList)
    (RingCSP.Main.spLeaves k (sW k n) n ψ)

/-- The cost of one profile with inlined node programs, for the constants `c₀` (time) and `a, d`
(registers `a (L+1)^d`) of `SpaceRcspSqrt`: the zeroing prefix (`≤ a (L+1)^d + 2`), and every
instruction of the Ring CSP program may be a query, replaced by at most `2·nodeCost + 2`
instructions. -/
noncomputable def rprofCost (c₀ : ℝ) (a d k n Δ ν : ℕ) : ℝ :=
  a * (((UW k n Δ ν + gW n ^ 2 : ℕ) : ℝ) + 1) ^ d + 2 +
    (2 : ℝ) ^ (c₀ * RingCSP.Group2.rate ((UW k n Δ ν + gW n ^ 2 : ℕ) : ℝ) ((PW n Δ + gW n : ℕ) : ℝ)) *
      (2 * nodeCost k n Δ ν + 4)

/-- The cost of a sparse formula: all profiles. -/
noncomputable def rsparseCost (c₀ : ℝ) (a d k n Δ ν : ℕ) : ℝ :=
  nPrW n Δ * (rprofCost c₀ a d k n Δ ν + 1) + 1

/-- The cost of `rcoreProg` (as `coreCost`). -/
noncomputable def rcoreCost (c₀ : ℝ) (a d k n ν : ℕ) : ℝ :=
  (2 : ℝ) ^ (n / 2 ^ sW k n + 1) *
    ((2 : ℝ) ^ (k * n / (Nat.log 2 n + 1)) * (rsparseCost c₀ a d k n (ΔW k n) ν + 1) + 1) + 1

/-- The product of the constraints with empty scope (mirror of the private `WRT2_cProg` of
`ThmWeightedRate.lean`). -/
noncomputable def rcProg (I : RingCSPSpecWRate.WRInst) : RP I.Query :=
  rprodL (fun c => if I.scope c = ∅ then fun r => [.query r ⟨c, fun _ => false⟩]
    else fun r => [.one r]) (List.finRange I.m)

end WR

/-! ## `cor:linear-constraints`(b) -/

section Lin

open RingCSP.Prog.Bit RingCSP.WR.Lin

/-- A query of `linI` as a query of `linShape` (as `Lin.toIns`). -/
def toRIns {n : ℕ} {F : Clauses n} : RInstr (linI n F).Query → RInstr (SQuery (linShape n))
  | .zero d => .zero d
  | .one d => .one d
  | .neg d i => .neg d i
  | .add d i j => .add d i j
  | .mul d i j => .mul d i j
  | .query d q => .query d ⟨q.1, fun x => (if q.2 x then (1 : Fin 2) else 0 : Fin 2)⟩

/-- All exponent vectors. -/
noncomputable def allE (s D : ℕ) : List (Exps s D) := (Finset.univ : Finset (Exps s D)).toList

/-- The coefficient register of `e` in the block of register `d`. -/
noncomputable def rb (s D d : ℕ) (e : Exps s D) : ℕ := d * KK s D + (eix s D e : ℕ)

/-- Compile one register instruction over the truncated ring into coefficient instructions;
`tb` is the base of the temporary block. -/
noncomputable def rcompileI {S : Shape} (s D tb : ℕ) :
    RInstr (SQuery S) → List (RInstr (CoefIdx S s D))
  | .zero d => (allE s D).map fun e => .zero (rb s D d e)
  | .one d => (allE s D).map fun e => if e = 0 then .one (rb s D d e) else .zero (rb s D d e)
  | .neg d i => (allE s D).map fun e => .neg (rb s D d e) (rb s D i e)
  | .add d i j => (allE s D).map fun e => .add (rb s D d e) (rb s D i e) (rb s D j e)
  | .mul d i j => by
    classical
    exact ((allE s D).flatMap fun e =>
        .zero (tb + KK s D) :: (((allE s D).filter fun a => decide (leE a e)).flatMap fun a =>
          [.mul (tb + KK s D + 1) (rb s D i a) (rb s D j (subE e a)),
            .add (tb + KK s D) (tb + KK s D) (tb + KK s D + 1)]) ++
        [.neg (tb + eix s D e) (tb + KK s D), .neg (tb + eix s D e) (tb + eix s D e)]) ++
      (allE s D).flatMap fun e =>
        [.neg (rb s D d e) (tb + eix s D e), .neg (rb s D d e) (rb s D d e)]
  | .query d q => (allE s D).map fun e => .query (rb s D d e) ⟨q.1, q.2, e⟩

/-- Compile a register program over the truncated ring. -/
noncomputable def rcompile {S : Shape} (s D tb : ℕ) (P : List (RInstr (SQuery S))) :
    List (RInstr (CoefIdx S s D)) :=
  P.flatMap (rcompileI s D tb)

/-- Coefficient queries as `linOracle` queries (as `Lin.postQ`). -/
def rpostQ (n s W : ℕ) : RInstr (CoefIdx (linShape n) s (n * W)) → RInstr (LinQuery n s W)
  | .zero d => .zero d
  | .one d => .one d
  | .neg d i => .neg d i
  | .add d i j => .add d i j
  | .mul d i j => .mul d i j
  | .query d q =>
    if ((q.2.1 ⟨q.1, Finset.mem_singleton_self q.1⟩ : Fin 2) : ℕ) = 1 then
      (if he : ∀ j, (q.2.2 j : ℕ) ≤ W then
          .query d (q.1, fun j => ⟨q.2.2 j, Nat.lt_succ_of_le (he j)⟩)
        else .zero d)
    else (if q.2.2 = 0 then .one d else .zero d)

/-- The register program of `cor:linear-constraints`(b) built from a register algorithm `A` of
`ThmWeightedRateSpace`. -/
noncomputable def rlinProg (A : WRRAlg) (n s W : ℕ) (F : Clauses n) :
    List (RInstr (LinQuery n s W)) :=
  let P := (A (linI n F) (n + 1)).map toRIns
  (rcompile s (n * W) (KK s (n * W) * (rNumRegs P + 1)) P).map (rpostQ n s W)

/-- Where coefficient `v` of the result sits: the block of register `0`. -/
noncomputable def rlinOut (n s W : ℕ) (v : Exps s (n * W)) : ℕ := eix s (n * W) v

end Lin

/-! ## `cor:parity-isolation`, `cor:connected` -/

section Par

open RingCSPSpecParity RingCSP.Par

/-- The prefix: `u_v = t^{Bp n · w(v) + ω(v)}` into register `v`, scratch register `n`. -/
def rpre (n : ℕ) : List (RInstr (DQ n)) :=
  (List.finRange n).flatMap fun v : Fin n =>
    [.query v (.tw v), .query n (.tw v)] ++ List.replicate (Bp n - 1) (.mul v v n) ++
      [.query n (.tr v), .mul v v n]

/-- The value of a reference, given the registers (the register version of `QRef.val`). -/
def qrefVal {R : Type} [CommRing R] (regs : ℕ → R) : QRef → R
  | .zero => 0
  | .one => 1
  | .reg u => regs u

/-- Shift by `off` and replace a query by a constant or a copy of a prefix register. -/
def rsubstQI {Q₁ Q₂ : Type} (off : ℕ) (σ : Q₁ → QRef) : RInstr Q₁ → List (RInstr Q₂)
  | .zero d => [.zero (d + off)]
  | .one d => [.one (d + off)]
  | .neg d i => [.neg (d + off) (i + off)]
  | .add d i j => [.add (d + off) (i + off) (j + off)]
  | .mul d i j => [.mul (d + off) (i + off) (j + off)]
  | .query d q => match σ q with
    | .zero => [.zero (d + off)]
    | .one => [.one (d + off)]
    | .reg u => [.neg (d + off) u, .neg (d + off) (d + off)]

/-- `rsubstQI` on a whole program. -/
def rsubstQ {Q₁ Q₂ : Type} (off : ℕ) (σ : Q₁ → QRef) (P : List (RInstr Q₁)) : List (RInstr Q₂) :=
  P.flatMap (rsubstQI off σ)

/-- The queries of route 1 as references into `rpre n` (as `sigWR`, register `v` for `u_v`). -/
def rsigWR {n : ℕ} (I : PInst n) : (toWR I).Query → QRef :=
  fun q => if q.2 ⟨I.xv q.1, Finset.mem_singleton_self _⟩ then .reg q.1 else .one

/-- The queries of route 2 as references into `rpre n` (as `sigS`, register `v` for `u_v`). -/
noncomputable def rsigS {n : ℕ} (I : PInst n) : EvalIdx (rShape I) → QRef := by
  classical
  exact fun q => Fin.addCases (motive := fun c : Fin ((rShape I).m) =>
      (rShape I).Assign ((rShape I).scope c) → QRef)
    (Fin.addCases (motive := fun c : Fin (I.F.length + n) =>
        (rShape I).Assign ((rShape I).scope (Fin.castAdd I.N c)) → QRef)
      (fun c y => if ∃ x : ((rShape I).scope (Fin.castAdd I.N (Fin.castAdd n c))),
          (x.val, decide ((y x : ℕ) = 1)) ∈ I.F.get c then .one else .zero)
      (fun v y => if ∃ x : ((rShape I).scope (Fin.castAdd I.N (Fin.natAdd I.F.length v))),
          x.val = I.xv v ∧ (y x : ℕ) = 1 then .reg (v : ℕ) else .one))
    (fun _ _ => .one) q.1 q.2

/-- Route 1: `rpre`, the register WR program at offset `n + 1`, its result copied to `0`. -/
def rprogWR (AW : WRRAlg) {n : ℕ} (I : PInst n) : List (RInstr (DQ n)) :=
  rpre n ++ rsubstQ (n + 1) (rsigWR I) (AW (toWR I) 1) ++ [.neg 0 (n + 1), .neg 0 0]

/-- Route 2: `rpre`, the register program of `SpaceRcspSqrt` at offset `n + 1`, copied to `0`. -/
noncomputable def rprogS (AS : RAlg) {n : ℕ} (I : PInst n) : List (RInstr (DQ n)) :=
  rpre n ++ rsubstQ (n + 1) (rsigS I) (AS (rShape I)) ++ [.neg 0 (n + 1), .neg 0 0]

/-- Mirror of `parAlg`, with one more guard for route 2: the total width of its shape is at most
`(n + 1)^2` (so that its registers, `≤ a (L + 1)^d` by `SpaceRcspSqrt`, are polynomial in `n`; a
formula with many repeated clauses takes route 1). When `|F| ≤ b' n`, the guard holds for
`n ≥ k b' + b + 1`. -/
noncomputable def rparAlg (AW : WRRAlg) (AS : RAlg) (n W : ℕ) (I : PInst n) : RPAlg n := by
  classical
  exact if [] ∈ I.F then [⟨Dp n W, Bp n, [.zero 0]⟩]
    else if (rShape I).Reduced ∧ (rprogS AS I).length < (rprogWR AW I).length ∧
        (rShape I).totalWidth ≤ (n + 1) ^ 2
      then [⟨Dp n W, Bp n, rprogS AS I⟩]
      else [⟨Dp n W, Bp n, rprogWR AW I⟩]

/-- Mirror of `connAlg`. -/
noncomputable def rconnAlg (AP : (n W : ℕ) → PInst n → RPAlg n) (n W : ℕ)
    (G : SimpleGraph (Fin n)) (p : ConnProb n) : RPAlg n := by
  classical
  exact if IsSolution G p ∅ then [⟨0, 1, [.one 0]⟩]
    else (List.finRange n).flatMap fun r => AP n W (kForm G r p)

end Par

/-! ## Register program → straight-line program -/

/-- One step of the translation: the last write of every register (`none`: not written), the
position, the program so far. An unwritten register reads as the current position, which `runO`
reads as `0`. -/
def toOStep (p : (ℕ → Option ℕ) × ℕ × List (OInstr Q)) (ins : RInstr Q) :
    (ℕ → Option ℕ) × ℕ × List (OInstr Q) :=
  let g : ℕ → ℕ := fun r => (p.1 r).getD p.2.1
  (Function.update p.1 ins.dest (some p.2.1), p.2.1 + 1, p.2.2 ++ [match ins with
    | .zero _ => .zero
    | .one _ => .one
    | .neg _ a => .neg (g a)
    | .add _ a b => .add (g a) (g b)
    | .mul _ a b => .mul (g a) (g b)
    | .query _ q => .query q])

/-- The translation state after `P`. -/
def toOState (P : List (RInstr Q)) : (ℕ → Option ℕ) × ℕ × List (OInstr Q) :=
  P.foldl toOStep (fun _ => none, 0, [])

/-- The index holding register `r` at the end of `P` (out of range if `r` was never written). -/
def toOLoc (P : List (RInstr Q)) (r : ℕ) : ℕ := ((toOState P).1 r).getD (toOState P).2.1

/-- The straight-line program of `P`, one instruction for each instruction of `P`. -/
def toOBody (P : List (RInstr Q)) : List (OInstr Q) := (toOState P).2.2

/-- `toOBody P`, followed by a copy of register `0` (so that it is the last result). -/
def toOProg (P : List (RInstr Q)) : List (OInstr Q) :=
  toOBody P ++ [.add (toOLoc P 0) P.length]

end RingCSP.Space2
