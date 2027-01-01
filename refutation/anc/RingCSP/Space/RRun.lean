module

public import RingCSP.Space.SpaceDefs

@[expose] public section

namespace RingCSP.Space

open RingCSPSpec RingCSPSpecSpace

variable {Q R : Type} [CommRing R] (env : Q → R)

theorem rrun_eq_rrunFrom (P : List (RInstr Q)) : rrun env P = rrunFrom env (fun _ => 0) P := by
  rfl

@[simp] theorem rrunFrom_nil (regs : ℕ → R) : rrunFrom env regs ([] : List (RInstr Q)) = regs := by
  rfl

@[simp] theorem rrunFrom_cons (regs : ℕ → R) (ins : RInstr Q) (P : List (RInstr Q)) :
    rrunFrom env regs (ins :: P) = rrunFrom env (rstep env regs ins) P := by
  rfl

theorem rrunFrom_append (regs : ℕ → R) (P P' : List (RInstr Q)) :
    rrunFrom env regs (P ++ P') = rrunFrom env (rrunFrom env regs P) P' := by
  unfold rrunFrom
  rw [List.foldl_append]

/-- One step writes only its destination register. -/
theorem rstep_of_ne (regs : ℕ → R) (ins : RInstr Q) (i : ℕ) (h : ins.dest ≠ i) :
    rstep env regs ins i = regs i := by
  have h' : i ≠ ins.dest := Ne.symm h
  cases ins <;> simp_all [rstep, RInstr.dest]

/-- Frame: a register that no instruction writes keeps its value. -/
theorem rrunFrom_of_ne (regs : ℕ → R) (P : List (RInstr Q)) (i : ℕ)
    (h : ∀ ins ∈ P, ins.dest ≠ i) : rrunFrom env regs P i = regs i := by
  induction P generalizing regs with
  | nil => rfl
  | cons ins P ih =>
    rw [rrunFrom_cons, ih (rstep env regs ins) (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      rstep_of_ne env regs ins i (h ins (by simp))]

theorem dest_mem_regs (ins : RInstr Q) : ins.dest ∈ ins.regs := by
  cases ins <;> simp [RInstr.regs, RInstr.dest]

/-- Monotonicity in the time and space bounds. -/
theorem RProgWithin.mono {P : List (RInstr Q)} {v : (R : Type) → [CommRing R] → (Q → R) → R}
    {T T' Sp Sp' : ℝ} (h : RProgWithin P v T Sp) (hT : T ≤ T') (hSp : Sp ≤ Sp') :
    RProgWithin P v T' Sp' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨le_trans h1 hT, fun ins hins i hi => lt_of_lt_of_le (h2 ins hins i hi) hSp, h3⟩

theorem RComputesWithin.mono {A : RAlg} {S : Shape} {T T' Sp Sp' : ℝ}
    (h : RComputesWithin A S T Sp) (hT : T ≤ T') (hSp : Sp ≤ Sp') :
    RComputesWithin A S T' Sp' := by
  unfold RComputesWithin at *
  exact RProgWithin.mono h hT hSp

end RingCSP.Space
