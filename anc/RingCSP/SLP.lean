module

public import RingCSP.Spec

/-!
# Straight-line programs: execution lemmas and combinators

Infrastructure for Part A of `RingCSPSpec`. Everything here is stated for every commutative ring
`R : Type` and every choice of constraint functions `f`.

## Main definitions

* `step f regs ins`: the value of one instruction given the earlier results `regs`.
* `runFrom f regs P`: run `P` after the results `regs`; `runSLP S R f P = runFrom f [] P`.
* `shift k P`: add `k` to every operand index of `P`, so that `P` can run after `k` results.
* `Computes P v`: the last result of `P` is `v R f`, for every ring and every `f`.
* `unop`, `binop`, `sumProg`, `prodProg`: negation, binary operations, and sums and products of
  lists of subprograms.
* `Expr S V`: ring expressions in variables `V` (standing for earlier results) and constraint
  evaluations; `Expr.compile` turns one into instructions.

## Main results

* `runFrom_append`, `length_runFrom`, `getD_runFrom`: execution of concatenations, the number of
  results, and stability of earlier results.
* `runFrom_shift`: a shifted program run after `regs` appends exactly its own results.
* `Computes.binop_add`, `Computes.binop_mul`, `Computes.unop_neg`, `computes_sumProg`,
  `computes_prodProg`, together with exact length lemmas.
* `Expr.compile_spec`, `Computes.append_expr`: correctness and exact length of compiled
  expressions.
-/

@[expose] public section

namespace RingCSP

open RingCSPSpec

namespace SLP

variable {S : Shape}

/-! ### Execution -/

/-- The value of one instruction, given the earlier results `regs`. -/
def step {R : Type} [CommRing R] (f : Fns S R) (regs : List R) : Instr S → R
  | .zero => 0
  | .one => 1
  | .neg i => -(regs.getD i 0)
  | .add i j => regs.getD i 0 + regs.getD j 0
  | .mul i j => regs.getD i 0 * regs.getD j 0
  | .eval c y => f c y

/-- Run `P` after the results `regs`; returns `regs` followed by the results of `P`. -/
def runFrom {R : Type} [CommRing R] (f : Fns S R) (regs : List R) (P : List (Instr S)) :
    List R :=
  P.foldl (fun regs ins => regs ++ [step f regs ins]) regs

section Run

variable {R : Type} [CommRing R] (f : Fns S R)

theorem runSLP_eq_runFrom (P : List (Instr S)) : runSLP S R f P = runFrom f [] P := by
  rfl

@[simp] theorem runFrom_nil (regs : List R) : runFrom f regs [] = regs := rfl

@[simp] theorem runFrom_cons (regs : List R) (ins : Instr S) (P : List (Instr S)) :
    runFrom f regs (ins :: P) = runFrom f (regs ++ [step f regs ins]) P := rfl

theorem runFrom_append (regs : List R) (P Q : List (Instr S)) :
    runFrom f regs (P ++ Q) = runFrom f (runFrom f regs P) Q := by
  simp [runFrom, List.foldl_append]

@[simp] theorem runFrom_singleton (regs : List R) (ins : Instr S) :
    runFrom f regs [ins] = regs ++ [step f regs ins] := rfl

@[simp] theorem length_runFrom (regs : List R) (P : List (Instr S)) :
    (runFrom f regs P).length = regs.length + P.length := by
  induction P generalizing regs with
  | nil => simp
  | cons ins P ih => simp [ih]; omega

@[simp] theorem length_runSLP (P : List (Instr S)) : (runSLP S R f P).length = P.length := by
  simp [runSLP_eq_runFrom]

theorem prefix_runFrom (regs : List R) (P : List (Instr S)) : regs <+: runFrom f regs P := by
  induction P generalizing regs with
  | nil => exact List.prefix_refl _
  | cons ins P ih => exact (List.prefix_append _ _).trans (ih _)

/-- Earlier results are never changed. -/
theorem getD_runFrom (regs : List R) (P : List (Instr S)) {i : ℕ} (h : i < regs.length)
    (d : R) : (runFrom f regs P).getD i d = regs.getD i d := by
  obtain ⟨t, ht⟩ := prefix_runFrom f regs P
  rw [← ht, List.getD_append _ _ _ _ h]

theorem runSLP_append (P Q : List (Instr S)) :
    runSLP S R f (P ++ Q) = runFrom f (runSLP S R f P) Q := by
  simp [runSLP_eq_runFrom, runFrom_append]

end Run

/-! ### Shifting operand indices -/

/-- Add `k` to every operand index of an instruction. -/
def shiftInstr (k : ℕ) : Instr S → Instr S
  | .zero => .zero
  | .one => .one
  | .neg i => .neg (i + k)
  | .add i j => .add (i + k) (j + k)
  | .mul i j => .mul (i + k) (j + k)
  | .eval c y => .eval c y

/-- Add `k` to every operand index of a program. -/
def shift (k : ℕ) (P : List (Instr S)) : List (Instr S) := P.map (shiftInstr k)

@[simp] theorem length_shift (k : ℕ) (P : List (Instr S)) : (shift k P).length = P.length := by
  simp [shift]

section Shift

variable {R : Type} [CommRing R] (f : Fns S R)

theorem step_shiftInstr (regs acc : List R) (ins : Instr S) :
    step f (regs ++ acc) (shiftInstr regs.length ins) = step f acc ins := by
  have key : ∀ i, (regs ++ acc).getD (i + regs.length) (0 : R) = acc.getD i 0 := by
    intro i
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel]
  cases ins <;> simp only [step, shiftInstr, key]

theorem runFrom_shift_append (regs acc : List R) (Q : List (Instr S)) :
    runFrom f (regs ++ acc) (shift regs.length Q) = regs ++ runFrom f acc Q := by
  induction Q generalizing acc with
  | nil => simp [shift]
  | cons ins Q ih =>
    have h := ih (acc ++ [step f acc ins])
    simp only [shift, List.map_cons, runFrom_cons, step_shiftInstr] at h ⊢
    rw [List.append_assoc]
    exact h

/-- A program shifted by the number of earlier results appends exactly its own results. -/
theorem runFrom_shift (regs : List R) (Q : List (Instr S)) :
    runFrom f regs (shift regs.length Q) = regs ++ runSLP S R f Q := by
  have h := runFrom_shift_append f regs [] Q
  simpa [runSLP_eq_runFrom] using h

/-- Running `P ++ shift |P| Q` gives the results of `P` followed by those of `Q`. -/
theorem runSLP_append_shift (P Q : List (Instr S)) :
    runSLP S R f (P ++ shift P.length Q) = runSLP S R f P ++ runSLP S R f Q := by
  rw [runSLP_append]
  have h := runFrom_shift f (runSLP S R f P) Q
  rwa [length_runSLP] at h

end Shift

/-! ### Programs that compute a value -/

/-- A value defined uniformly over all commutative rings and constraint functions. -/
abbrev Val (S : Shape) : Type 1 := (R : Type) → [CommRing R] → Fns S R → R

/-- The last result of `P` is `v`, over every commutative ring and every `f`. -/
def Computes (P : List (Instr S)) (v : Val S) : Prop :=
  ∀ (R : Type) [CommRing R] (f : Fns S R), (runSLP S R f P).getLast? = some (v R f)

theorem getLast?_eq_some_iff_getD {α : Type} {l : List α} (hl : l ≠ []) (a d : α) :
    l.getLast? = some a ↔ l.getD (l.length - 1) d = a := by
  have hlen : l.length - 1 < l.length := by
    have := List.length_pos_of_ne_nil hl; omega
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp

theorem Computes.ne_nil {P : List (Instr S)} {v : Val S} (h : Computes P v) : P ≠ [] := by
  rintro rfl
  have := h ℤ (fun _ _ => 0)
  simp [runSLP_eq_runFrom] at this

theorem Computes.getD_last {P : List (Instr S)} {v : Val S} (h : Computes P v)
    (R : Type) [CommRing R] (f : Fns S R) (d : R) :
    (runSLP S R f P).getD (P.length - 1) d = v R f := by
  have hne : runSLP S R f P ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp only [length_runSLP, List.length_nil] at this
    exact h.ne_nil (List.eq_nil_of_length_eq_zero this)
  have := (getLast?_eq_some_iff_getD hne (v R f) d).1 (h R f)
  rwa [length_runSLP] at this

theorem Computes.of_getD {P : List (Instr S)} {v : Val S} (hP : P ≠ [])
    (h : ∀ (R : Type) [CommRing R] (f : Fns S R),
      (runSLP S R f P).getD (P.length - 1) 0 = v R f) : Computes P v := by
  intro R _ f
  have hne : runSLP S R f P ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp only [length_runSLP, List.length_nil] at this
    exact hP (List.eq_nil_of_length_eq_zero this)
  rw [getLast?_eq_some_iff_getD hne (v R f) 0, length_runSLP]
  exact h R f

/-- The value of a subprogram is still readable after more results are appended. -/
theorem Computes.getD_append_left {P : List (Instr S)} {v : Val S} (h : Computes P v)
    {R : Type} [CommRing R] (f : Fns S R) (l : List R) :
    (runSLP S R f P ++ l).getD (P.length - 1) 0 = v R f := by
  have hlt : P.length - 1 < (runSLP S R f P).length := by
    have := List.length_pos_of_ne_nil h.ne_nil
    simp; omega
  rw [List.getD_append _ _ _ _ hlt]
  exact h.getD_last R f 0

/-- The value of a subprogram placed after `n` earlier results sits at index `n + |Q| - 1`. -/
theorem Computes.getD_append_right {Q : List (Instr S)} {v : Val S} (h : Computes Q v)
    {R : Type} [CommRing R] (f : Fns S R) (l : List R) :
    (l ++ runSLP S R f Q).getD (l.length + Q.length - 1) 0 = v R f := by
  have := List.length_pos_of_ne_nil h.ne_nil
  rw [List.getD_append_right _ _ _ _ (by omega)]
  have e : l.length + Q.length - 1 - l.length = Q.length - 1 := by omega
  rw [e]
  exact h.getD_last R f 0

/-! ### Basic programs -/

theorem computes_zero : Computes ([.zero] : List (Instr S)) (fun _ _ _ => 0) := by
  intro R _ f; simp [runSLP_eq_runFrom, step]

theorem computes_one : Computes ([.one] : List (Instr S)) (fun _ _ _ => 1) := by
  intro R _ f; simp [runSLP_eq_runFrom, step]

theorem computes_eval (c : Fin S.m) (y : S.Assign (S.scope c)) :
    Computes ([.eval c y] : List (Instr S)) (fun _ _ f => f c y) := by
  intro R _ f; simp [runSLP_eq_runFrom, step]

/-! ### Unary and binary combinators -/

/-- Negate the result of `P`. -/
def unop (op : ℕ → Instr S) (P : List (Instr S)) : List (Instr S) :=
  P ++ [op (P.length - 1)]

@[simp] theorem length_unop (op : ℕ → Instr S) (P : List (Instr S)) :
    (unop op P).length = P.length + 1 := by simp [unop]

theorem Computes.unop_neg {P : List (Instr S)} {a : Val S} (hP : Computes P a) :
    Computes (unop .neg P) (fun R _ f => -a R f) := by
  intro R _ f
  rw [unop, runSLP_append]
  simp only [runFrom_singleton, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, step]
  have := hP.getD_last R f 0
  rw [this]

/-- Combine the results of `P` and `Q` with a binary instruction: `P`, then `Q` shifted, then
`op` applied to the two results. -/
def binop (op : ℕ → ℕ → Instr S) (P Q : List (Instr S)) : List (Instr S) :=
  P ++ shift P.length Q ++ [op (P.length - 1) (P.length + Q.length - 1)]

@[simp] theorem length_binop (op : ℕ → ℕ → Instr S) (P Q : List (Instr S)) :
    (binop op P Q).length = P.length + Q.length + 1 := by
  simp [binop]; omega

theorem runSLP_binop {R : Type} [CommRing R] (f : Fns S R) (op : ℕ → ℕ → Instr S)
    (P Q : List (Instr S)) :
    runSLP S R f (binop op P Q) =
      (runSLP S R f P ++ runSLP S R f Q) ++
        [step f (runSLP S R f P ++ runSLP S R f Q)
          (op (P.length - 1) (P.length + Q.length - 1))] := by
  rw [binop, runSLP_append, runSLP_append_shift, runFrom_singleton]

theorem Computes.binop_add {P Q : List (Instr S)} {a b : Val S} (hP : Computes P a)
    (hQ : Computes Q b) : Computes (binop .add P Q) (fun R _ f => a R f + b R f) := by
  intro R _ f
  rw [runSLP_binop]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, step]
  have h2 := hQ.getD_append_right f (runSLP S R f P)
  rw [length_runSLP] at h2
  rw [hP.getD_append_left, h2]

theorem Computes.binop_mul {P Q : List (Instr S)} {a b : Val S} (hP : Computes P a)
    (hQ : Computes Q b) : Computes (binop .mul P Q) (fun R _ f => a R f * b R f) := by
  intro R _ f
  rw [runSLP_binop]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, step]
  have h2 := hQ.getD_append_right f (runSLP S R f P)
  rw [length_runSLP] at h2
  rw [hP.getD_append_left, h2]

/-! ### Sums and products of lists of subprograms -/

section Lists

variable {ι : Type} (P : ι → List (Instr S))

/-- The sum of the results of `P i` for `i` in a list: `P i₁ + (P i₂ + (… + 0))`. -/
def sumProg : List ι → List (Instr S)
  | [] => [.zero]
  | i :: l => binop .add (P i) (sumProg l)

/-- The product of the results of `P i` for `i` in a list: `P i₁ * (P i₂ * (… * 1))`. -/
def prodProg : List ι → List (Instr S)
  | [] => [.one]
  | i :: l => binop .mul (P i) (prodProg l)

@[simp] theorem length_sumProg (l : List ι) :
    (sumProg P l).length = (l.map fun i => (P i).length).sum + l.length + 1 := by
  induction l with
  | nil => simp [sumProg]
  | cons i l ih => simp [sumProg, ih]; omega

@[simp] theorem length_prodProg (l : List ι) :
    (prodProg P l).length = (l.map fun i => (P i).length).sum + l.length + 1 := by
  induction l with
  | nil => simp [prodProg]
  | cons i l ih => simp [prodProg, ih]; omega

variable {P} {v : ι → Val S}

theorem computes_sumProg (l : List ι) (h : ∀ i ∈ l, Computes (P i) (v i)) :
    Computes (sumProg P l) (fun R _ f => (l.map fun i => v i R f).sum) := by
  induction l with
  | nil => simpa [sumProg] using (computes_zero (S := S))
  | cons i l ih =>
    have hi := h i (by simp)
    have hl := ih (fun j hj => h j (by simp [hj]))
    simpa [sumProg] using hi.binop_add hl

theorem computes_prodProg (l : List ι) (h : ∀ i ∈ l, Computes (P i) (v i)) :
    Computes (prodProg P l) (fun R _ f => (l.map fun i => v i R f).prod) := by
  induction l with
  | nil => simpa [prodProg] using (computes_one (S := S))
  | cons i l ih =>
    have hi := h i (by simp)
    have hl := ih (fun j hj => h j (by simp [hj]))
    simpa [prodProg] using hi.binop_mul hl

end Lists

/-! ### Ring expressions in earlier results -/

/-- Ring expressions whose variables `V` stand for earlier results, with constraint evaluations
as constants. This describes any polynomial with integer coefficients in earlier results. -/
inductive Expr (S : Shape) (V : Type) where
  | var (x : V)
  | zero
  | one
  | neg (e : Expr S V)
  | add (e₁ e₂ : Expr S V)
  | mul (e₁ e₂ : Expr S V)
  | eval (c : Fin S.m) (y : S.Assign (S.scope c))

namespace Expr

variable {V : Type}

/-- The value of an expression, given values `env` of the variables. -/
def val {R : Type} [CommRing R] (f : Fns S R) (env : V → R) : Expr S V → R
  | var x => env x
  | zero => 0
  | one => 1
  | neg e => -e.val f env
  | add e₁ e₂ => e₁.val f env + e₂.val f env
  | mul e₁ e₂ => e₁.val f env * e₂.val f env
  | eval c y => f c y

/-- The number of instructions an expression compiles to (variables cost nothing). -/
def size : Expr S V → ℕ
  | var _ => 0
  | zero => 1
  | one => 1
  | neg e => e.size + 1
  | add e₁ e₂ => e₁.size + e₂.size + 1
  | mul e₁ e₂ => e₁.size + e₂.size + 1
  | eval _ _ => 1

/-- Compile an expression to run after `base` earlier results, with variable `x` read from
index `σ x`. Returns the instructions and the index of the result. -/
def compile (σ : V → ℕ) : ℕ → Expr S V → List (Instr S) × ℕ
  | _, var x => ([], σ x)
  | base, zero => ([.zero], base)
  | base, one => ([.one], base)
  | base, neg e =>
    let r := compile σ base e
    (r.1 ++ [.neg r.2], base + r.1.length)
  | base, add e₁ e₂ =>
    let r := compile σ base e₁
    let s := compile σ (base + r.1.length) e₂
    (r.1 ++ s.1 ++ [.add r.2 s.2], base + r.1.length + s.1.length)
  | base, mul e₁ e₂ =>
    let r := compile σ base e₁
    let s := compile σ (base + r.1.length) e₂
    (r.1 ++ s.1 ++ [.mul r.2 s.2], base + r.1.length + s.1.length)
  | base, eval c y => ([.eval c y], base)

@[simp] theorem length_compile (σ : V → ℕ) (base : ℕ) (e : Expr S V) :
    (compile σ base e).1.length = e.size := by
  induction e generalizing base with
  | var => rfl
  | zero => rfl
  | one => rfl
  | eval => rfl
  | neg e ih => simp [compile, size, ih]
  | add e₁ e₂ ih₁ ih₂ => simp [compile, size, ih₁, ih₂]; omega
  | mul e₁ e₂ ih₁ ih₂ => simp [compile, size, ih₁, ih₂]; omega

/-- Correctness of `compile`: if `regs` holds `base` results and the value of each variable
`x` at index `σ x < base`, then the result index is in range and holds the value of `e`. -/
theorem compile_spec {R : Type} [CommRing R] (f : Fns S R) (env : V → R) (σ : V → ℕ)
    (e : Expr S V) (regs : List R) (hσ : ∀ x, σ x < regs.length ∧ regs.getD (σ x) 0 = env x) :
    (compile σ regs.length e).2 < regs.length + e.size ∧
      (runFrom f regs (compile σ regs.length e).1).getD (compile σ regs.length e).2 0 =
        e.val f env := by
  induction e generalizing regs with
  | var x => simpa [compile, size, val] using hσ x
  | zero => simp [compile, size, val, step]
  | one => simp [compile, size, val, step]
  | eval c y => simp [compile, size, val, step]
  | neg e ih =>
    obtain ⟨hlt, hv⟩ := ih regs hσ
    simp only [compile, size, val, runFrom_append, runFrom_singleton, length_compile]
    refine ⟨by omega, ?_⟩
    rw [List.getD_append_right _ _ _ _ (by simp), length_runFrom, length_compile, Nat.sub_self]
    simp only [List.getD_cons_zero, step, hv]
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨hlt₁, hv₁⟩ := ih₁ regs hσ
    set regs₁ := runFrom f regs (compile σ regs.length e₁).1 with hregs₁
    have hlen₁ : regs₁.length = regs.length + e₁.size := by simp [regs₁]
    have hσ₁ : ∀ x, σ x < regs₁.length ∧ regs₁.getD (σ x) 0 = env x := by
      intro x
      obtain ⟨h1, h2⟩ := hσ x
      exact ⟨by omega, by rw [hregs₁, getD_runFrom f _ _ h1, h2]⟩
    obtain ⟨hlt₂, hv₂⟩ := ih₂ regs₁ hσ₁
    rw [hlen₁] at hlt₂ hv₂
    simp only [compile, size, val, runFrom_append, runFrom_singleton, length_compile]
    refine ⟨by omega, ?_⟩
    rw [← hregs₁, List.getD_append_right _ _ _ _ (by simp [hlen₁])]
    simp only [length_runFrom, length_compile, hlen₁, Nat.add_assoc, Nat.sub_self,
      List.getD_cons_zero, step]
    rw [hv₂, getD_runFrom f _ _ (by omega), hv₁]
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨hlt₁, hv₁⟩ := ih₁ regs hσ
    set regs₁ := runFrom f regs (compile σ regs.length e₁).1 with hregs₁
    have hlen₁ : regs₁.length = regs.length + e₁.size := by simp [regs₁]
    have hσ₁ : ∀ x, σ x < regs₁.length ∧ regs₁.getD (σ x) 0 = env x := by
      intro x
      obtain ⟨h1, h2⟩ := hσ x
      exact ⟨by omega, by rw [hregs₁, getD_runFrom f _ _ h1, h2]⟩
    obtain ⟨hlt₂, hv₂⟩ := ih₂ regs₁ hσ₁
    rw [hlen₁] at hlt₂ hv₂
    simp only [compile, size, val, runFrom_append, runFrom_singleton, length_compile]
    refine ⟨by omega, ?_⟩
    rw [← hregs₁, List.getD_append_right _ _ _ _ (by simp [hlen₁])]
    simp only [length_runFrom, length_compile, hlen₁, Nat.add_assoc, Nat.sub_self,
      List.getD_cons_zero, step]
    rw [hv₂, getD_runFrom f _ _ (by omega), hv₁]

/-- An expression that is not a variable compiles to code whose last result is its value. -/
def IsVar : Expr S V → Prop
  | var _ => True
  | _ => False

theorem compile_idx_of_not_isVar (σ : V → ℕ) (base : ℕ) (e : Expr S V) (he : ¬ e.IsVar) :
    (compile σ base e).2 + 1 = base + e.size := by
  cases e with
  | var x => exact absurd trivial he
  | zero => rfl
  | one => rfl
  | eval => rfl
  | neg e => simp [compile, size]; omega
  | add e₁ e₂ => simp [compile, size]; omega
  | mul e₁ e₂ => simp [compile, size]; omega

end Expr

/-- Append the code of a ring expression in earlier results of `P`. If variable `x` is read
from index `σ x < |P|` where `P` holds `env x`, the extended program computes `e`, and it has
exactly `|P| + e.size` instructions. -/
theorem Computes.append_expr {V : Type} (P : List (Instr S)) (σ : V → ℕ) (env : V → Val S)
    (e : Expr S V) (he : ¬ e.IsVar)
    (hσ : ∀ x, σ x < P.length ∧
      ∀ (R : Type) [CommRing R] (f : Fns S R), (runSLP S R f P).getD (σ x) 0 = env x R f) :
    Computes (P ++ (e.compile σ P.length).1) (fun R _ f => e.val f (fun x => env x R f)) := by
  have hsize : 0 < e.size := by
    cases e <;> simp_all [Expr.IsVar, Expr.size]
  refine Computes.of_getD (fun h => by
    have := congrArg List.length h
    simp only [List.length_append, Expr.length_compile, List.length_nil] at this
    omega) ?_
  intro R _ f
  have hσ' : ∀ x, σ x < (runSLP S R f P).length ∧
      (runSLP S R f P).getD (σ x) 0 = env x R f := fun x =>
    ⟨by simpa using (hσ x).1, (hσ x).2 R f⟩
  have h := (Expr.compile_spec f (fun x => env x R f) σ e (runSLP S R f P) hσ').2
  rw [length_runSLP] at h
  have hidx := Expr.compile_idx_of_not_isVar σ P.length e he
  rw [runSLP_append, List.length_append, Expr.length_compile]
  convert h using 2
  omega

@[simp] theorem length_append_expr {V : Type} (P : List (Instr S)) (σ : V → ℕ) (e : Expr S V) :
    (P ++ (e.compile σ P.length).1).length = P.length + e.size := by simp

end SLP

end RingCSP
