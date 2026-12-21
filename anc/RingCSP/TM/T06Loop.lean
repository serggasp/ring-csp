module

public import RingCSP.TM.T05Stmt

@[expose] public section

namespace RingCSP.TM

open Cslib.Turing (BiTape StackTape)
open Algolean.Algorithms TMQuery

variable {tm : Turing.FinTM2} [∀ k, Fintype (tm.Γ k)]

theorem opCount_le_maxOps (l : tm.Λ) : opCount tm (tm.m l) ≤ maxOps tm := by
  exact Finset.le_sup (f := fun l => opCount tm (tm.m l)) (Finset.mem_univ l)

/-- One TM2 step. -/
theorem stepBody_reaches (l : tm.Λ) (v : tm.σ) {R : ℕ} {stk : ∀ k, List (tm.Γ k)}
    (hfit : Fits tm R stk) (s : St tm) (hlab : s.config.state = some (.run l v))
    (htape : s.config.BiTape = simTape tm R stk) (hpos : s.headPos = 0) :
    ∃ R', R ≤ R' ∧ R' ≤ R + maxOps tm ∧ Fits tm R' (Turing.TM2.stepAux (tm.m l) v stk).stk ∧
      Reaches tm (stepBody tm) s
        (· = cfgLabel tm (Turing.TM2.stepAux (tm.m l) v stk).l
          (Turing.TM2.stepAux (tm.m l) v stk).var)
        (simTape tm R' (Turing.TM2.stepAux (tm.m l) v stk).stk) 0
        (maxOps tm * (2 * (R + maxOps tm) + 2)) := by
  obtain ⟨R', h1, h2, h3, h4⟩ := stmtProg_reaches (tm.m l) v hfit s htape hpos
  have hop := opCount_le_maxOps (tm := tm) l
  refine ⟨R', h1, by omega, h3, ?_⟩
  refine Reaches.select (allRuns tm) (fun p => labelIs tm (.run p.1 p.2))
    (fun p => stmtProg tm (tm.m p.1) p.2) (l, v) ?_ ?_ ?_
  · simp [allRuns]
  · intro a
    rw [eval_labelIs, hlab]
    obtain ⟨a1, a2⟩ := a
    constructor
    · intro h; cases h; rfl
    · intro h; cases h; rfl
  · refine Reaches.mono h4 (fun _ h => h) ?_
    exact Nat.mul_le_mul hop (by omega)

/-- `n` TM2 steps ending in a halted configuration `c'`. -/
theorem mainLoop_reaches (n : ℕ) (c c' : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : (flip bind (Turing.TM2.step tm.m))^[n] (some c) = some c') (hc' : c'.l = none)
    {R : ℕ} (hfit : Fits tm R c.stk) (s : St tm) (hlab : s.config.state = cfgLabel tm c.l c.var)
    (htape : s.config.BiTape = simTape tm R c.stk) (hpos : s.headPos = 0) :
    ∃ R', R' ≤ R + n * maxOps tm ∧ Fits tm R' c'.stk ∧
      Reaches tm (mainLoop tm) s (· = some .done) (simTape tm R' c'.stk) 0
        (n * (maxOps tm * (2 * (R + n * maxOps tm) + 2))) := by
  induction n generalizing c R s with
  | zero =>
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h
    refine ⟨R, by omega, hfit, ?_⟩
    have hs : s.config.state = some .done := by rw [hlab, hc']; rfl
    have := Reaches.while_false (tm := tm) (body := stepBody tm)
      (c := .not (labelIs tm .done)) (s := s) (by
        rw [eval_not]; simp [(eval_labelIs _ _).2 hs])
    rw [hs, htape, hpos] at this
    simp only [zero_mul]
    exact this
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    rcases hl : c.l with _ | l
    · exfalso
      have hnone : flip bind (Turing.TM2.step tm.m) (some c) = none := by
        obtain ⟨cl, cv, cs⟩ := c
        simp only at hl
        subst hl
        rfl
      rw [hnone] at h
      have : ∀ m, (flip bind (Turing.TM2.step tm.m))^[m] none = none := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
      rw [this] at h
      cases h
    · have hstep : flip bind (Turing.TM2.step tm.m) (some c) =
          some (Turing.TM2.stepAux (tm.m l) c.var c.stk) := by
        obtain ⟨cl, cv, cs⟩ := c
        simp only at hl
        subst hl
        rfl
      rw [hstep] at h
      have hlab' : s.config.state = some (.run l c.var) := by rw [hlab, hl]; rfl
      obtain ⟨R1, hR1a, hR1b, hfit1, hreach1⟩ := stepBody_reaches l c.var hfit s hlab' htape hpos
      have key : ∀ s' : St tm,
          s'.config.state = cfgLabel tm (Turing.TM2.stepAux (tm.m l) c.var c.stk).l
            (Turing.TM2.stepAux (tm.m l) c.var c.stk).var →
          s'.config.BiTape = simTape tm R1 (Turing.TM2.stepAux (tm.m l) c.var c.stk).stk →
          s'.headPos = 0 →
          ∃ R', R' ≤ R1 + n * maxOps tm ∧ Fits tm R' c'.stk ∧
            Reaches tm (mainLoop tm) s' (· = some .done) (simTape tm R' c'.stk) 0
              (n * (maxOps tm * (2 * (R1 + n * maxOps tm) + 2))) :=
        fun s' a b d => ih _ h hfit1 s' a b d
      -- choose R' via the state reached by stepBody
      obtain ⟨cost, fin, hc1, hf1, hf2, hf3, hf4⟩ := hreach1
      obtain ⟨R', hR', hfit', hrest⟩ := key fin hf1 hf2 hf3
      obtain ⟨cost2, fin2, hc2, hg1, hg2, hg3, hg4⟩ := hrest
      refine ⟨R', ?_, hfit', ?_⟩
      · nlinarith
      · have htest : (TMCondition.not (labelIs tm .done)).eval s.config = true := by
          rw [eval_not]
          have hf : (labelIs tm .done).eval s.config = false := by
            rw [Bool.eq_false_iff]; intro hh; rw [eval_labelIs, hlab'] at hh; cases hh
          simp [hf]
        have hstepR : Reaches tm (mainLoop tm) s (· = some .done) (simTape tm R' c'.stk) 0
            (maxOps tm * (2 * (R + maxOps tm) + 2) +
              n * (maxOps tm * (2 * (R1 + n * maxOps tm) + 2))) := by
          refine ⟨cost + cost2, fin2, ?_, hg1, hg2, hg3, ?_⟩
          · exact Completes.while_step htest hc1 hc2
          · simp only [TMCost.add_steps]; omega
        refine Reaches.mono hstepR (fun _ h => h) ?_
        have hA : R + maxOps tm ≤ R + (n + 1) * maxOps tm := by nlinarith
        have hB : R1 + n * maxOps tm ≤ R + (n + 1) * maxOps tm := by nlinarith
        have e1 := Nat.mul_le_mul_left (maxOps tm) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hA) 2)
        have e2 := Nat.mul_le_mul_left n
          (Nat.mul_le_mul_left (maxOps tm) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hB) 2))
        nlinarith

end RingCSP.TM
