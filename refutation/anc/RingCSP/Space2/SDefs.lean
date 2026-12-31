module

public import RingCSP.SpecSpace2
public import RingCSP.TM.T09Main
public import ToTuring.TM.Frag

@[expose] public section

namespace RingCSP.Space2

open Turing

/-! ## TM2: configurations along a run and their stack lengths -/

/-- The configuration after `i` steps of the TM2 run on `l` (`none` after halting). -/
def tm2At (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (i : ℕ) : Option tm.Cfg :=
  (flip bind tm.step)^[i] (some (initList tm l))

/-- Every stack of every configuration of the TM2 run on `l` has length at most `s`. -/
def TM2RunsInSpace (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (s : ℕ) : Prop :=
  ∀ (i : ℕ) (c : tm.Cfg), tm2At tm l i = some c → ∀ k, (c.stk k).length ≤ s

/-- The number of pushes on the longest path of a TM2 statement. -/
def stmtOps {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtOps q + 1
  | .peek _ _ q => stmtOps q
  | .pop _ _ q => stmtOps q
  | .load _ q => stmtOps q
  | .branch _ q₁ q₂ => max (stmtOps q₁) (stmtOps q₂)
  | .goto _ => 0
  | .halt => 0

/-! ## Runs with a bounded measure -/

/-- `n` steps of `f` lead from `a` to `b`, and every configuration on the way has `μ ≤ s`. -/
def RunSp {C : Type} (f : C → Option C) (μ : C → ℕ) (a : C) (n : ℕ) (b : C) (s : ℕ) : Prop :=
  Groundwork.TM.Run f a n b ∧
    ∀ j ≤ n, ∀ c, (flip bind f)^[j] (some a) = some c → μ c ≤ s

/-! ## Algolean programs of the simulation: reaching with a window -/

section Prog

open RingCSP.TM Algolean.Algorithms TMQuery

variable (tm : FinTM2) [∀ k, Fintype (tm.Γ k)]

/-- `Reaches` with a window: the final allocated cells lie in the start's ones or in `A`. -/
def ReachesA (p : P tm) (s : St tm) (lab : Option (Label tm) → Prop)
    (T : Cslib.Turing.BiTape (Sym tm)) (pos : ℤ) (time : ℕ) (A : Finset ℤ) : Prop :=
  ∃ cost final, Completes p s cost final ∧ lab final.config.state ∧
    final.config.BiTape = T ∧ final.headPos = pos ∧ cost.steps ≤ time ∧
    final.cellsAllocated ⊆ s.cellsAllocated ∪ A

end Prog

/-! ## Fragments of the port with a stack bound -/

section Frag

variable {K : Type} [DecidableEq K] {Γ : K → Type} {τ : Type}

/-- The largest number of pushes of one step of a fragment. -/
def fragOps (P : Groundwork.TM.Frag Γ (Option τ)) : ℕ :=
  Finset.univ.sup fun l => stmtOps (P.m l)

/-- `P.Within S t S'` (local state `none` before and after) along a run all of whose
configurations have stacks of length `≤ s`. -/
def FragWithinSp (P : Groundwork.TM.Frag Γ (Option τ)) (S : ∀ k, List (Γ k)) (t : ℕ)
    (S' : ∀ k, List (Γ k)) (s : ℕ) : Prop :=
  ∃ n ≤ t, P.Runs none S n S' ∧
    ∀ j ≤ n, ∀ c, (flip bind (TM2.step P.m))^[j] (some ⟨some P.entry, none, S⟩) = some c →
      ∀ k, (c.stk k).length ≤ s

end Frag

end RingCSP.Space2
