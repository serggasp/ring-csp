module

public import RingCSP.Space2.SDefs

@[expose] public section

namespace RingCSP.Space2

open RingCSP.TM Algolean.Algorithms TMQuery
variable {tm : Turing.FinTM2} [∀ k, Fintype (tm.Γ k)]

private theorem S04_aux (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) : ∀ (v : tm.σ) {R M : ℕ}
    {stk : ∀ k, List (tm.Γ k)} (_hfit : Fits tm R stk) (_hM : ∀ k, (stk k).length ≤ M),
    ∃ R', R ≤ R' ∧ R' ≤ R + opCount tm q ∧ R' ≤ max R (M + opCount tm q) ∧
      Fits tm R' (Turing.TM2.stepAux q v stk).stk ∧
      ∀ s : St tm, s.config.BiTape = simTape tm R stk → s.headPos = 0 →
      Reaches tm (stmtProg tm q v) s
        (· = cfgLabel tm (Turing.TM2.stepAux q v stk).l (Turing.TM2.stepAux q v stk).var)
        (simTape tm R' (Turing.TM2.stepAux q v stk).stk) 0
        (opCount tm q * (2 * (R + opCount tm q) + 2)) := by
  induction q with
  | push k f q ih =>
    intro v R M stk hfit hM
    simp only [stmtProg, Turing.TM2.stepAux, opCount]
    have hR1 : max R ((stk k).length + 1) ≤ R + 1 := max_le (by omega) (by have := hfit k; omega)
    have hM1 : ∀ k', (Function.update stk k (f v :: stk k) k').length ≤ M + 1 := by
      intro k'
      have := Fits.push (tm := tm) (R := M) hM k (f v) k'
      have := hM k
      omega
    obtain ⟨R', h1, h2, h2', h3, h4⟩ := ih v (Fits.push (tm := tm) hfit k (f v)) hM1
    have hlen := hM k
    refine ⟨R', le_trans (le_max_left _ _) h1, by omega, ?_, h3, fun s htape hpos => ?_⟩
    · have : max R ((stk k).length + 1) ≤ max R (M + 1) := max_le_max le_rfl (by omega)
      omega
    refine (Reaches.seq (pushProg_reaches k (f v) hfit s htape hpos)
      fun s' _ ht hp => h4 s' ht hp).mono (fun _ h => h) ?_
    have : opCount tm q * (2 * (max R ((stk k).length + 1) + opCount tm q) + 2) ≤
        opCount tm q * (2 * (R + 1 + opCount tm q) + 2) := by
      apply Nat.mul_le_mul_left; omega
    nlinarith
  | peek k f q ih =>
    intro v R M stk hfit hM
    simp only [stmtProg, Turing.TM2.stepAux, opCount]
    obtain ⟨R', h1, h2, h2', h3, h4⟩ := ih (f v (stk k).head?) hfit hM
    exact ⟨R', h1, h2, h2', h3, fun s htape hpos =>
      readCell_reaches (cont := fun x => stmtProg tm q (f v (x k))) hfit s htape
        (h4 s htape hpos)⟩
  | pop k f q ih =>
    intro v R M stk hfit hM
    simp only [stmtProg, Turing.TM2.stepAux, opCount]
    obtain ⟨R', h1, h2, h2', h3, h4⟩ :=
      ih (f v (stk k).head?) (Fits.pop (tm := tm) hfit k) (Fits.pop (tm := tm) (R := M) hM k)
    refine ⟨R', h1, by omega, by omega, h3, fun s htape hpos => ?_⟩
    refine readCell_reaches (cont := fun x => do popProg tm k; stmtProg tm q (f v (x k)))
      hfit s htape ?_
    refine (Reaches.seq (popProg_reaches k hfit s htape hpos)
      fun s' _ ht hp => h4 s' ht hp).mono (fun _ h => h) ?_
    have : opCount tm q * (2 * (R + opCount tm q) + 2) ≤
        opCount tm q * (2 * (R + (opCount tm q + 1)) + 2) := by
      apply Nat.mul_le_mul_left; omega
    nlinarith
  | load a q ih =>
    intro v R M stk hfit hM
    simpa only [stmtProg, Turing.TM2.stepAux, opCount] using ih (a v) hfit hM
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v R M stk hfit hM
    simp only [stmtProg, Turing.TM2.stepAux, opCount]
    cases f v
    · obtain ⟨R', h1, h2, h2', h3, h4⟩ := ih₂ v hfit hM
      have hm := le_max_right (opCount tm q₁) (opCount tm q₂)
      refine ⟨R', h1, by omega, by omega, h3,
        fun s htape hpos => (h4 s htape hpos).mono (fun _ h => h) ?_⟩
      apply Nat.mul_le_mul hm; omega
    · obtain ⟨R', h1, h2, h2', h3, h4⟩ := ih₁ v hfit hM
      have hm := le_max_left (opCount tm q₁) (opCount tm q₂)
      refine ⟨R', h1, by omega, by omega, h3,
        fun s htape hpos => (h4 s htape hpos).mono (fun _ h => h) ?_⟩
      apply Nat.mul_le_mul hm; omega
  | goto f =>
    intro v R M stk hfit hM
    refine ⟨R, le_rfl, by simp [opCount], le_max_left _ _, hfit, fun s htape hpos => ?_⟩
    have := reaches_upd s (.run (f v) v)
    rw [htape, hpos] at this
    exact this.mono (fun q hq => hq) (Nat.zero_le _)
  | halt =>
    intro v R M stk hfit hM
    refine ⟨R, le_rfl, by simp [opCount], le_max_left _ _, hfit, fun s htape hpos => ?_⟩
    have := reaches_upd s .done
    rw [htape, hpos] at this
    exact this.mono (fun q hq => hq) (Nat.zero_le _)

/-- `stmtProg_reaches` with the sharper region bound `R' ≤ max R (M + opCount q)`. -/
theorem stmtProg_reaches_le (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) {R M : ℕ}
    {stk : ∀ k, List (tm.Γ k)} (hfit : Fits tm R stk) (hM : ∀ k, (stk k).length ≤ M)
    (s : St tm) (htape : s.config.BiTape = simTape tm R stk) (hpos : s.headPos = 0) :
    ∃ R', R ≤ R' ∧ R' ≤ R + opCount tm q ∧ R' ≤ max R (M + opCount tm q) ∧
      Fits tm R' (Turing.TM2.stepAux q v stk).stk ∧
      Reaches tm (stmtProg tm q v) s
        (· = cfgLabel tm (Turing.TM2.stepAux q v stk).l (Turing.TM2.stepAux q v stk).var)
        (simTape tm R' (Turing.TM2.stepAux q v stk).stk) 0
        (opCount tm q * (2 * (R + opCount tm q) + 2)) := by
  obtain ⟨R', h1, h2, h2', h3, h4⟩ := S04_aux q v hfit hM
  exact ⟨R', h1, h2, h2', h3, h4 s htape hpos⟩

/-- `stepBody_reaches` with the sharper region bound. -/
theorem stepBody_reaches_le (l : tm.Λ) (v : tm.σ) {R M : ℕ} {stk : ∀ k, List (tm.Γ k)}
    (hfit : Fits tm R stk) (hM : ∀ k, (stk k).length ≤ M) (s : St tm)
    (hlab : s.config.state = some (.run l v))
    (htape : s.config.BiTape = simTape tm R stk) (hpos : s.headPos = 0) :
    ∃ R', R ≤ R' ∧ R' ≤ R + maxOps tm ∧ R' ≤ max R (M + maxOps tm) ∧
      Fits tm R' (Turing.TM2.stepAux (tm.m l) v stk).stk ∧
      Reaches tm (stepBody tm) s
        (· = cfgLabel tm (Turing.TM2.stepAux (tm.m l) v stk).l
          (Turing.TM2.stepAux (tm.m l) v stk).var)
        (simTape tm R' (Turing.TM2.stepAux (tm.m l) v stk).stk) 0
        (maxOps tm * (2 * (R + maxOps tm) + 2)) := by
  obtain ⟨R', h1, h2, h2', h3, h4⟩ := stmtProg_reaches_le (tm.m l) v hfit hM s htape hpos
  have hop := opCount_le_maxOps (tm := tm) l
  have hmx : max R (M + opCount tm (tm.m l)) ≤ max R (M + maxOps tm) :=
    max_le_max le_rfl (by omega)
  refine ⟨R', h1, by omega, le_trans h2' hmx, h3, ?_⟩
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

end RingCSP.Space2
