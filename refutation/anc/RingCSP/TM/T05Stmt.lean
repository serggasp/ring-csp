module

public import RingCSP.TM.T03bPush
public import RingCSP.TM.T03cPop

@[expose] public section

namespace RingCSP.TM

open Cslib.Turing (BiTape StackTape)
open Algolean.Algorithms TMQuery

variable {tm : Turing.FinTM2} [∀ k, Fintype (tm.Γ k)]

/-- Reading cell 0 gives the tops of all stacks (a blank, when `R = 0`, reads as
`emptyCell`, which also consists of the tops since all stacks are empty). -/
theorem readCell_reaches {cont : Cell tm → P tm} {R : ℕ} {stk : ∀ k, List (tm.Γ k)}
    (hfit : Fits tm R stk) (s : St tm) (htape : s.config.BiTape = simTape tm R stk)
    {lab : Option (Label tm) → Prop} {T : BiTape (Sym tm)} {pos : ℤ} {t : ℕ}
    (h : Reaches tm (cont fun k => (stk k).head?) s lab T pos t) :
    Reaches tm (readCell tm cont) s lab T pos t := by
  unfold readCell
  apply Reaches.branch
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    have hev : (symIs tm none).eval s.config = true := by
      rw [eval_symIs, htape, simTape_head_zero]
    rw [hev]; simp only [↓reduceIte]
    have he : emptyCell tm = fun k => (stk k).head? := by
      funext k; exact (Fits.head?_eq_none (tm := tm) hfit k).symm
    rw [he]; exact h
  · have hhead := simTape_head_of_pos tm R stk hR
    have hev : (symIs tm none).eval s.config = false := by
      rw [Bool.eq_false_iff]; intro h'
      rw [eval_symIs, htape, hhead] at h'; cases h'
    rw [hev]
    simp only [Bool.false_eq_true, ite_false]
    refine Reaches.select _ _ _ (fun k => (stk k).head?) ?_ ?_ h
    · simp [allCells]
    · intro a
      rw [eval_symIs, htape, hhead]
      constructor
      · intro h'; cases h'; rfl
      · intro h'; rw [h']

private theorem T05Stmt_aux (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) : ∀ (v : tm.σ) {R : ℕ}
    {stk : ∀ k, List (tm.Γ k)} (_hfit : Fits tm R stk),
    ∃ R', R ≤ R' ∧ R' ≤ R + opCount tm q ∧ Fits tm R' (Turing.TM2.stepAux q v stk).stk ∧
      ∀ s : St tm, s.config.BiTape = simTape tm R stk → s.headPos = 0 →
      Reaches tm (stmtProg tm q v) s
        (· = cfgLabel tm (Turing.TM2.stepAux q v stk).l (Turing.TM2.stepAux q v stk).var)
        (simTape tm R' (Turing.TM2.stepAux q v stk).stk) 0
        (opCount tm q * (2 * (R + opCount tm q) + 2)) := by
  induction q with
  | push k f q ih =>
    intro v R stk hfit
    simp only [stmtProg, Turing.TM2.stepAux, opCount]
    have hR1 : max R ((stk k).length + 1) ≤ R + 1 := max_le (by omega) (by have := hfit k; omega)
    obtain ⟨R', h1, h2, h3, h4⟩ := ih v (Fits.push (tm := tm) hfit k (f v))
    refine ⟨R', le_trans (le_max_left _ _) h1, by omega, h3, fun s htape hpos => ?_⟩
    refine (Reaches.seq (pushProg_reaches k (f v) hfit s htape hpos)
      fun s' _ ht hp => h4 s' ht hp).mono (fun _ h => h) ?_
    have : opCount tm q * (2 * (max R ((stk k).length + 1) + opCount tm q) + 2) ≤
        opCount tm q * (2 * (R + 1 + opCount tm q) + 2) := by
      apply Nat.mul_le_mul_left; omega
    nlinarith
  | peek k f q ih =>
    intro v R stk hfit
    simp only [stmtProg, Turing.TM2.stepAux, opCount]
    obtain ⟨R', h1, h2, h3, h4⟩ := ih (f v (stk k).head?) hfit
    exact ⟨R', h1, h2, h3, fun s htape hpos =>
      readCell_reaches (cont := fun x => stmtProg tm q (f v (x k))) hfit s htape
        (h4 s htape hpos)⟩
  | pop k f q ih =>
    intro v R stk hfit
    simp only [stmtProg, Turing.TM2.stepAux, opCount]
    obtain ⟨R', h1, h2, h3, h4⟩ := ih (f v (stk k).head?) (Fits.pop (tm := tm) hfit k)
    refine ⟨R', h1, by omega, h3, fun s htape hpos => ?_⟩
    refine readCell_reaches (cont := fun x => do popProg tm k; stmtProg tm q (f v (x k)))
      hfit s htape ?_
    refine (Reaches.seq (popProg_reaches k hfit s htape hpos)
      fun s' _ ht hp => h4 s' ht hp).mono (fun _ h => h) ?_
    have : opCount tm q * (2 * (R + opCount tm q) + 2) ≤
        opCount tm q * (2 * (R + (opCount tm q + 1)) + 2) := by
      apply Nat.mul_le_mul_left; omega
    nlinarith
  | load a q ih =>
    intro v R stk hfit
    simpa only [stmtProg, Turing.TM2.stepAux, opCount] using ih (a v) hfit
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v R stk hfit
    simp only [stmtProg, Turing.TM2.stepAux, opCount]
    cases f v
    · obtain ⟨R', h1, h2, h3, h4⟩ := ih₂ v hfit
      have hm := le_max_right (opCount tm q₁) (opCount tm q₂)
      refine ⟨R', h1, by omega, h3, fun s htape hpos => (h4 s htape hpos).mono (fun _ h => h) ?_⟩
      apply Nat.mul_le_mul hm; omega
    · obtain ⟨R', h1, h2, h3, h4⟩ := ih₁ v hfit
      have hm := le_max_left (opCount tm q₁) (opCount tm q₂)
      refine ⟨R', h1, by omega, h3, fun s htape hpos => (h4 s htape hpos).mono (fun _ h => h) ?_⟩
      apply Nat.mul_le_mul hm; omega
  | goto f =>
    intro v R stk hfit
    refine ⟨R, le_rfl, by simp [opCount], hfit, fun s htape hpos => ?_⟩
    have := reaches_upd s (.run (f v) v)
    rw [htape, hpos] at this
    exact this.mono (fun q hq => hq) (Nat.zero_le _)
  | halt =>
    intro v R stk hfit
    refine ⟨R, le_rfl, by simp [opCount], hfit, fun s htape hpos => ?_⟩
    have := reaches_upd s .done
    rw [htape, hpos] at this
    exact this.mono (fun q hq => hq) (Nat.zero_le _)

/-- One TM2 statement. -/
theorem stmtProg_reaches (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) {R : ℕ}
    {stk : ∀ k, List (tm.Γ k)} (hfit : Fits tm R stk) (s : St tm)
    (htape : s.config.BiTape = simTape tm R stk) (hpos : s.headPos = 0) :
    ∃ R', R ≤ R' ∧ R' ≤ R + opCount tm q ∧ Fits tm R' (Turing.TM2.stepAux q v stk).stk ∧
      Reaches tm (stmtProg tm q v) s
        (· = cfgLabel tm (Turing.TM2.stepAux q v stk).l (Turing.TM2.stepAux q v stk).var)
        (simTape tm R' (Turing.TM2.stepAux q v stk).stk) 0
        (opCount tm q * (2 * (R + opCount tm q) + 2)) := by
  obtain ⟨R', h1, h2, h3, h4⟩ := T05Stmt_aux q v hfit
  exact ⟨R', h1, h2, h3, h4 s htape hpos⟩

end RingCSP.TM
