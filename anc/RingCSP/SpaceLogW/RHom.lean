module

public import RingCSP.SpaceLogW.RDefs

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpace RingCSPSpecSpace2

variable {Q Q' : Type}

/-- One step commutes with a ring homomorphism applied to the registers. -/
private theorem RHom_rstep_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (env : Q → R) (regs : ℕ → R) (ins : RInstr Q) :
    rstep (fun q => φ (env q)) (fun i => φ (regs i)) ins = fun i => φ (rstep env regs ins i) := by
  funext i
  cases ins <;> simp only [rstep, Function.update_apply] <;> split_ifs <;> simp

/-- Running from a mapped start is the mapped run. -/
private theorem RHom_foldl_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (env : Q → R) (P : List (RInstr Q)) (regs : ℕ → R) :
    P.foldl (rstep (fun q => φ (env q))) (fun i => φ (regs i)) =
      fun i => φ (P.foldl (rstep env) regs i) := by
  induction P generalizing regs with
  | nil => rfl
  | cons ins P ih =>
    rw [List.foldl_cons, List.foldl_cons, RHom_rstep_map φ env regs ins]
    exact ih _

/-- The renamed instruction. -/
private def RHom_ins {Q Q' : Type} (g : Q → Q') : RInstr Q → RInstr Q'
  | .zero d => .zero d
  | .one d => .one d
  | .neg d i => .neg d i
  | .add d i j => .add d i j
  | .mul d i j => .mul d i j
  | .query d q => .query d (g q)

private theorem RHom_rMapQ_eq {Q Q' : Type} (g : Q → Q') (P : List (RInstr Q)) :
    rMapQ g P = P.map (RHom_ins g) := rfl

private theorem RHom_step_ins {Q Q' R : Type} [CommRing R] (g : Q → Q') (env : Q' → R)
    (regs : ℕ → R) (ins : RInstr Q) :
    rstep env regs (RHom_ins g ins) = rstep (fun q => env (g q)) regs ins := by
  cases ins <;> rfl

private theorem RHom_regs_ins {Q Q' : Type} (g : Q → Q') (ins : RInstr Q) :
    (RHom_ins g ins).regs = ins.regs := by
  cases ins <;> rfl

private theorem RHom_flatMap_regs {Q Q' : Type} (g : Q → Q') (P : List (RInstr Q)) :
    (P.map (RHom_ins g)).flatMap RInstr.regs = P.flatMap RInstr.regs := by
  induction P with
  | nil => rfl
  | cons ins P ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih, RHom_regs_ins]

private theorem RHom_foldr_max (L : List ℕ) (b : ℕ) :
    L.foldr max b = max (L.foldr max 0) b := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.foldr_cons, List.foldr_cons, ih, max_assoc]

/-- **R0.** A ring homomorphism commutes with running a program. -/
theorem rrun_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (env : Q → R)
    (P : List (RInstr Q)) (d : ℕ) :
    rrun (fun q => φ (env q)) P d = φ (rrun env P d) := by
  have h := RHom_foldl_map φ env P (fun _ => 0)
  simp only [map_zero] at h
  unfold rrun
  rw [h]

/-- **R0.** Running a program with renamed queries. -/
theorem rrun_rMapQ {R : Type} [CommRing R] (g : Q → Q') (env : Q' → R) (P : List (RInstr Q))
    (d : ℕ) : rrun env (rMapQ g P) d = rrun (fun q => env (g q)) P d := by
  have key : ∀ regs : ℕ → R, (P.map (RHom_ins g)).foldl (rstep env) regs =
      P.foldl (rstep (fun q => env (g q))) regs := by
    intro regs
    induction P generalizing regs with
    | nil => rfl
    | cons ins P ih =>
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, RHom_step_ins]
      exact ih _
  unfold rrun
  rw [RHom_rMapQ_eq, key]

/-- **R0.** Renaming queries keeps the registers. -/
theorem rNumRegs_rMapQ (g : Q → Q') (P : List (RInstr Q)) : rNumRegs (rMapQ g P) = rNumRegs P := by
  unfold rNumRegs
  rw [RHom_rMapQ_eq, RHom_flatMap_regs]

/-- **R0.** Renaming queries keeps the cost. -/
theorem rBitCost_rMapQ (g : Q → Q') (cm co : ℕ) (P : List (RInstr Q)) :
    rBitCost cm co (rMapQ g P) = rBitCost cm co P := by
  rw [RHom_rMapQ_eq]
  unfold rBitCost
  induction P with
  | nil => rfl
  | cons ins P ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases ins <;> rfl

/-- **R0.** Registers of a concatenation. -/
theorem rNumRegs_append (P P' : List (RInstr Q)) :
    rNumRegs (P ++ P') = max (rNumRegs P) (rNumRegs P') := by
  unfold rNumRegs
  rw [List.flatMap_append, List.map_append, List.foldr_append]
  exact RHom_foldr_max _ _

/-- **R0.** Cost of a concatenation. -/
theorem rBitCost_append (cm co : ℕ) (P P' : List (RInstr Q)) :
    rBitCost cm co (P ++ P') = rBitCost cm co P + rBitCost cm co P' := by
  unfold rBitCost
  rw [List.map_append, List.sum_append]

end RingCSP.SpaceLogW
