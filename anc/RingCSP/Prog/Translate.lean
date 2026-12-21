module

public import RingCSP.SpecProg
public import RingCSP.Rcsp.ThmRcsp
public import RingCSP.Rcsp.ThmRcspRate
public import RingCSP.Rcsp.ThmRcspSqrt
public import RingCSP.Group2

/-!
# Straight-line programs as Algolean programs with ring queries

`toProg` turns a straight-line program into an Algolean program with one query per instruction.
Run with `oModel`, it returns the results of the straight-line program (`runO`), and its time is
the sum of the instruction costs. With unit costs the time is the length, so the ring-query
statements of `RingCSPSpecProg.lean` follow from the straight-line ones.
-/

@[expose] public section

namespace RingCSP.Prog

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg Algolean.Algorithms

/-- One step of `runO`. -/
def oStep {Q R : Type} [CommRing R] (h : Q → R) (regs : List R) (ins : OInstr Q) : List R :=
  regs ++ [match ins with
    | .zero => 0
    | .one => 1
    | .neg i => -(regs.getD i 0)
    | .add i j => regs.getD i 0 + regs.getD j 0
    | .mul i j => regs.getD i 0 * regs.getD j 0
    | .query q => h q]

/-- The cost of one instruction. -/
def iCost {Q : Type} (cm co : ℕ) : OInstr Q → ℕ
  | .mul _ _ => cm
  | _ => co

theorem runO_eq_foldl {Q R : Type} [CommRing R] (h : Q → R) (P : List (OInstr Q)) :
    runO R h P = P.foldl (oStep h) [] := rfl

theorem eval_instrQ {Q R : Type} [CommRing R] (h : Q → R) (cm co : ℕ) (regs : List R)
    (ins : OInstr Q) :
    regs ++ [(oModel Q R h cm co).evalQuery (instrQ regs ins)] = oStep h regs ins := by
  cases ins <;> rfl

theorem cost_instrQ {Q R : Type} [CommRing R] (h : Q → R) (cm co : ℕ) (regs : List R)
    (ins : OInstr Q) :
    (oModel Q R h cm co).cost (instrQ regs ins) = iCost cm co ins := by
  cases ins <;> rfl

theorem toProgFrom_eval {Q R : Type} [CommRing R] (h : Q → R) (cm co : ℕ) :
    ∀ (P : List (OInstr Q)) (regs : List R),
      (toProgFrom regs P).eval (oModel Q R h cm co) = P.foldl (oStep h) regs
  | [], regs => rfl
  | ins :: P, regs => by
    rw [toProgFrom, Prog.eval_liftBind, eval_instrQ, toProgFrom_eval h cm co P]
    rfl

theorem toProgFrom_time {Q R : Type} [CommRing R] (h : Q → R) (cm co : ℕ) :
    ∀ (P : List (OInstr Q)) (regs : List R),
      (toProgFrom regs P).time (oModel Q R h cm co) = (P.map (iCost cm co)).sum
  | [], regs => rfl
  | ins :: P, regs => by
    rw [toProgFrom, Prog.time_liftBind, cost_instrQ, toProgFrom_time h cm co P]
    simp

/-- `toProg` computes `runO`. -/
theorem toProg_eval {Q R : Type} [CommRing R] (h : Q → R) (cm co : ℕ) (P : List (OInstr Q)) :
    (toProg P : Prog (OQ Q R) (List R)).eval (oModel Q R h cm co) = runO R h P :=
  toProgFrom_eval h cm co P []

/-- The time of `toProg` is the sum of the instruction costs. -/
theorem toProg_time {Q R : Type} [CommRing R] (h : Q → R) (cm co : ℕ) (P : List (OInstr Q)) :
    (toProg P : Prog (OQ Q R) (List R)).time (oModel Q R h cm co) = (P.map (iCost cm co)).sum :=
  toProgFrom_time h cm co P []

/-- With unit costs the time is the number of instructions. -/
theorem toProg_time_one {Q R : Type} [CommRing R] (h : Q → R) (P : List (OInstr Q)) :
    (toProg P : Prog (OQ Q R) (List R)).time (oModel Q R h 1 1) = P.length := by
  rw [toProg_time]
  induction P with
  | nil => rfl
  | cons ins P ih => cases ins <;> simp_all [iCost] <;> omega

/-- `ofInstr` turns the run of a Part A program into `runO`. -/
theorem runO_map_ofInstr (S : Shape) (R : Type) [CommRing R] (f : Fns S R) (P : List (Instr S)) :
    runO R (fun q : EvalIdx S => f q.1 q.2) (P.map (ofInstr S)) = runSLP S R f P := by
  unfold runO runSLP
  rw [List.foldl_map]
  congr 1
  funext regs ins
  cases ins <;> rfl

theorem pComputesWithin_of (A : Alg) (S : Shape) (T : ℝ) (h : ComputesWithin A S T) :
    PComputesWithin A S T := by
  intro R _ f
  refine ⟨?_, ?_⟩
  · rw [toProg_eval, runO_map_ofInstr]; exact h.2 R f
  · rw [toProg_time_one, List.length_map]; exact h.1

theorem thm_rcsp_p : ThmRcspP := by
  intro ε hε
  obtain ⟨C, hC, A, hA⟩ := RingCSP.Rcsp.thm_rcsp ε hε
  exact ⟨C, hC, A, fun S hS => pComputesWithin_of A S _ (hA S hS)⟩

theorem thm_rcsp_rate_p : ThmRcspRateP := by
  obtain ⟨c, hc, A, hA⟩ := RingCSP.Rcsp.thm_rcsp_rate
  exact ⟨c, hc, A, fun S hS => pComputesWithin_of A S _ (hA S hS)⟩

theorem thm_rcsp_sqrt_p : ThmRcspSqrtP := by
  obtain ⟨c, hc, A, hA⟩ := RingCSP.Rcsp.thm_rcsp_sqrt
  exact ⟨c, hc, A, fun S hS => pComputesWithin_of A S _ (hA S hS)⟩

theorem cor_bounded_p : CorBoundedP := by
  obtain ⟨c, hc, A, hA⟩ := RingCSP.Group2.cor_bounded
  exact ⟨c, hc, A, fun r d hr hd S hS h1 h2 => pComputesWithin_of A S _ (hA r d hr hd S hS h1 h2)⟩

theorem cor_tensor_p : CorTensorP := by
  obtain ⟨c, hc, A, hA⟩ := RingCSP.Group2.cor_tensor
  exact ⟨c, hc, A, fun S hS hT => pComputesWithin_of A S _ (hA S hS hT)⟩

theorem cor_structured_p : CorStructuredP := by
  obtain ⟨c, hc, A, hA⟩ := RingCSP.Group2.cor_structured
  refine ⟨c, hc, A, fun M d hp hd hS hdom R _ h => ?_⟩
  obtain ⟨hlen, hrun⟩ := hA M d hp hd hS hdom
  refine ⟨?_, ?_⟩
  · rw [toProg_eval]; exact hrun R h
  · rw [toProg_time_one]; exact hlen

end RingCSP.Prog
