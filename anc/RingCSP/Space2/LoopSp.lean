module

public import RingCSP.Space2.StmtSp
public import RingCSP.Space2.ReachesA

@[expose] public section

namespace RingCSP.Space2

open RingCSP.TM Algolean.Algorithms TMQuery
variable {tm : Turing.FinTM2} [∀ k, Fintype (tm.Γ k)]

/-- The window of one simulated step when all stacks stay below `M`. -/
def loopB (tm : Turing.FinTM2) [∀ k, Fintype (tm.Γ k)] (M : ℕ) : ℕ :=
  maxOps tm * (2 * (M + 2 * maxOps tm) + 2)

/-- **S05.** `mainLoop_reaches` with a window `[-B, B]` and the region `≤ M + maxOps`, when the
stacks of all configurations of the run stay below `M`. -/
theorem mainLoop_reachesA (n : ℕ) (c c' : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : (flip bind (Turing.TM2.step tm.m))^[n] (some c) = some c') (hc' : c'.l = none)
    {R M : ℕ} (hR : R ≤ M + maxOps tm) (hfit : Fits tm R c.stk)
    (hM : ∀ j ≤ n, ∀ d, (flip bind (Turing.TM2.step tm.m))^[j] (some c) = some d →
      ∀ k, (d.stk k).length ≤ M)
    (s : St tm) (hlab : s.config.state = cfgLabel tm c.l c.var)
    (htape : s.config.BiTape = simTape tm R c.stk) (hpos : s.headPos = 0) :
    ∃ R', R' ≤ R + n * maxOps tm ∧ R' ≤ M + maxOps tm ∧ Fits tm R' c'.stk ∧
      ReachesA tm (mainLoop tm) s (· = some .done) (simTape tm R' c'.stk) 0
        (n * (maxOps tm * (2 * (R + n * maxOps tm) + 2)))
        (Finset.Icc (-(loopB tm M : ℤ)) (loopB tm M : ℤ)) := by
  induction n generalizing c R s with
  | zero =>
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h
    refine ⟨R, by omega, hR, hfit, ?_⟩
    have hs : s.config.state = some .done := by rw [hlab, hc']; rfl
    have := Reaches.while_false (tm := tm) (body := stepBody tm)
      (c := .not (labelIs tm .done)) (s := s) (by
        rw [eval_not]; simp [(eval_labelIs _ _).2 hs])
    rw [hs, htape, hpos] at this
    have hA := Reaches.toA this
    refine ReachesA.mono hA (fun _ h => h) (by simp) ?_
    rw [hpos]
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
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
      have hM0 : ∀ k, (c.stk k).length ≤ M := hM 0 (by omega) c rfl
      have hM' : ∀ j ≤ n, ∀ d, (flip bind (Turing.TM2.step tm.m))^[j]
          (some (Turing.TM2.stepAux (tm.m l) c.var c.stk)) = some d →
          ∀ k, (d.stk k).length ≤ M := by
        intro j hj d hd
        refine hM (j + 1) (by omega) d ?_
        rw [Function.iterate_succ_apply, hstep]; exact hd
      obtain ⟨R1, hR1a, hR1b, hR1c, hfit1, hreach1⟩ :=
        stepBody_reaches_le l c.var hfit hM0 s hlab' htape hpos
      have hR1 : R1 ≤ M + maxOps tm := by
        have := le_max_iff.1 hR1c
        omega
      have hreachA := Reaches.toA hreach1
      rw [hpos] at hreachA
      obtain ⟨cost, fin, hc1, hf1, hf2, hf3, hf4, hf5⟩ := hreachA
      obtain ⟨R', hR'a, hR'b, hfit', hrest⟩ := ih _ h hR1 hfit1 hM' fin hf1 hf2 hf3
      obtain ⟨cost2, fin2, hc2, hg1, hg2, hg3, hg4, hg5⟩ := hrest
      refine ⟨R', ?_, hR'b, hfit', ?_⟩
      · nlinarith
      have htest : (TMCondition.not (labelIs tm .done)).eval s.config = true := by
        rw [eval_not]
        have hf : (labelIs tm .done).eval s.config = false := by
          rw [Bool.eq_false_iff]; intro hh; rw [eval_labelIs, hlab'] at hh; cases hh
        simp [hf]
      have ht1 : maxOps tm * (2 * (R + maxOps tm) + 2) ≤ loopB tm M := by
        unfold loopB
        exact Nat.mul_le_mul_left _ (by omega)
      refine ⟨cost + cost2, fin2, Completes.while_step htest hc1 hc2, hg1, hg2, hg3, ?_, ?_⟩
      · simp only [TMCost.add_steps]
        have hA : R + maxOps tm ≤ R + (n + 1) * maxOps tm := by nlinarith
        have hB : R1 + n * maxOps tm ≤ R + (n + 1) * maxOps tm := by nlinarith
        have e1 := Nat.mul_le_mul_left (maxOps tm)
          (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hA) 2)
        have e2 := Nat.mul_le_mul_left n
          (Nat.mul_le_mul_left (maxOps tm) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hB) 2))
        nlinarith
      · intro x hx
        have hx' := hg5 hx
        rcases Finset.mem_union.1 hx' with hx1 | hx1
        · rcases Finset.mem_union.1 (hf5 hx1) with hx2 | hx2
          · exact Finset.mem_union_left _ hx2
          · refine Finset.mem_union_right _ ?_
            simp only [Finset.mem_Icc] at hx2 ⊢
            omega
        · exact Finset.mem_union_right _ hx1

end RingCSP.Space2
