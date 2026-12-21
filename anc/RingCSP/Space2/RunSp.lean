module

public import RingCSP.Space2.SDefs

@[expose] public section

namespace RingCSP.Space2

section generic

variable {C : Type} {f : C → Option C} {μ : C → ℕ}

theorem S08_iter {D : ℕ} (hstep : ∀ c c', f c = some c' → μ c' ≤ μ c + D) :
    ∀ {n : ℕ} {a b : C}, Groundwork.TM.Run f a n b →
      ∀ j ≤ n, ∀ c, (flip bind f)^[j] (some a) = some c → μ c ≤ μ a + D * j
  | 0, a, b, h, j, hj, c, hc => by
    have hj0 : j = 0 := by omega
    subst hj0
    have hab : a = b := h
    subst hab
    simp only [Function.iterate_zero, id] at hc
    cases hc
    simp
  | n + 1, a, b, h, j, hj, c, hc => by
    obtain ⟨c', hc', h'⟩ := h
    cases j with
    | zero =>
      simp only [Function.iterate_zero, id] at hc
      cases hc
      simp
    | succ j' =>
      rw [Function.iterate_succ_apply] at hc
      have h1 : (flip bind f) (some a) = some c' := hc'
      rw [h1] at hc
      have ih := S08_iter hstep h' j' (by omega) c hc
      have h2 := hstep a c' hc'
      rw [mul_add, mul_one]
      omega

theorem RunSp.of_run {D : ℕ} (hstep : ∀ c c', f c = some c' → μ c' ≤ μ c + D) {a b : C} {n : ℕ}
    (h : Groundwork.TM.Run f a n b) : RunSp f μ a n b (μ a + D * n) :=
  ⟨h, fun j hj c hc => le_trans (S08_iter hstep h j hj c hc) (by
    have : D * j ≤ D * n := Nat.mul_le_mul_left D hj
    omega)⟩

theorem RunSp.trans {a b c : C} {m n s s' : ℕ} (h₁ : RunSp f μ a m b s)
    (h₂ : RunSp f μ b n c s') : RunSp f μ a (m + n) c (max s s') := by
  refine ⟨Groundwork.TM.Run.trans h₁.1 h₂.1, fun j hj c0 hc0 => ?_⟩
  by_cases hjm : j ≤ m
  · exact le_trans (h₁.2 j hjm c0 hc0) (le_max_left _ _)
  · have hb : (flip bind f)^[m] (some a) = some b := h₁.1.iterate
    have hsplit : (flip bind f)^[j] (some a) = (flip bind f)^[j - m] (some b) := by
      have : j = (j - m) + m := by omega
      rw [this, Function.iterate_add_apply, hb]
      congr 1
      omega
    rw [hsplit] at hc0
    exact le_trans (h₂.2 (j - m) (by omega) c0 hc0) (le_max_right _ _)

theorem RunSp.mono {a b : C} {n s s' : ℕ} (h : RunSp f μ a n b s) (hs : s ≤ s') :
    RunSp f μ a n b s' :=
  ⟨h.1, fun j hj c hc => le_trans (h.2 j hj c hc) hs⟩

end generic

section TM2

open Turing

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- One statement lengthens every stack by at most `stmtOps q`. -/
theorem stepAux_stk_le (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtOps q := by
  induction q generalizing v S with
  | push k' f q ih =>
    have hS : ((Function.update S k' (f v :: S k')) k).length ≤ (S k).length + 1 := by
      by_cases hkk : k' = k
      · subst hkk
        simp only [Function.update_self, List.length_cons]
        omega
      · rw [Function.update_of_ne (Ne.symm hkk)]
        omega
    have := ih v (Function.update S k' (f v :: S k'))
    simp only [TM2.stepAux, stmtOps]
    omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtOps]
    exact ih _ _
  | pop k' f q ih =>
    have hS : ((Function.update S k' (S k').tail) k).length ≤ (S k).length := by
      by_cases hkk : k' = k
      · subst hkk
        simp only [Function.update_self, List.length_tail]
        omega
      · rw [Function.update_of_ne (Ne.symm hkk)]
    have := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    simp only [TM2.stepAux, stmtOps]
    omega
  | load a q ih =>
    simp only [TM2.stepAux, stmtOps]
    exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    have h1 := ih₁ v S
    have h2 := ih₂ v S
    simp only [stmtOps]
    show ((cond (p v) (TM2.stepAux q₁ v S) (TM2.stepAux q₂ v S)).stk k).length ≤ _
    cases p v
    · simp only [Bool.cond_false]
      omega
    · simp only [Bool.cond_true]
      omega
  | goto f =>
    simp [TM2.stepAux, stmtOps]
  | halt =>
    simp [TM2.stepAux, stmtOps]

/-- One step of a TM2 lengthens every stack by at most `D` if no label has more pushes. -/
theorem step_stk_le (M : Λ → TM2.Stmt Γ Λ σ) (D : ℕ) (hD : ∀ l, stmtOps (M l) ≤ D)
    (c c' : TM2.Cfg Γ Λ σ) (h : TM2.step M c = some c') (k : K) :
    (c'.stk k).length ≤ (c.stk k).length + D := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    have h1 := stepAux_stk_le (M l) v S k
    have h2 := hD l
    show ((TM2.stepAux (M l) v S).stk k).length ≤ (S k).length + D
    omega

omit [DecidableEq K] in
/-- Placing a statement in a larger machine keeps its pushes. -/
theorem stmtOps_place {Λ' : Type} (ι : Λ → Λ') (e : Option Λ') (q : TM2.Stmt Γ Λ σ) :
    stmtOps (Groundwork.TM.place ι e q) = stmtOps q := by
  induction q with
  | push k f q ih => simp [Groundwork.TM.place, stmtOps, ih]
  | peek k f q ih => simp [Groundwork.TM.place, stmtOps, ih]
  | pop k f q ih => simp [Groundwork.TM.place, stmtOps, ih]
  | load f q ih => simp [Groundwork.TM.place, stmtOps, ih]
  | branch p q₁ q₂ ih₁ ih₂ => simp [Groundwork.TM.place, stmtOps, ih₁, ih₂]
  | goto l => simp [Groundwork.TM.place, stmtOps]
  | halt => cases e <;> simp [Groundwork.TM.place, stmtOps]

end TM2

end RingCSP.Space2
