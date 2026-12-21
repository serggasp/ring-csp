module

public import RingCSP.TM.SimDefs

@[expose] public section

namespace RingCSP.TM

open Cslib.Turing (BiTape StackTape)
open Algolean.Algorithms TMQuery

variable {tm : Turing.FinTM2} [∀ k, Fintype (tm.Γ k)]

theorem Reaches.mono {p : P tm} {s : St tm} {lab lab' : Option (Label tm) → Prop}
    {T : BiTape (Sym tm)} {pos : ℤ} {t t' : ℕ} (h : Reaches tm p s lab T pos t)
    (hlab : ∀ q, lab q → lab' q) (ht : t ≤ t') : Reaches tm p s lab' T pos t' := by
  obtain ⟨c, f, hc, hl, hT, hp, hct⟩ := h
  exact ⟨c, f, hc, hlab _ hl, hT, hp, le_trans hct ht⟩

theorem reaches_pure (s : St tm) :
    Reaches tm (pure ()) s (· = s.config.state) s.config.BiTape s.headPos 0 := by
  exact ⟨0, s, completes_pure s, rfl, rfl, rfl, by simp⟩

theorem reaches_wr (s : St tm) (x : Option (Sym tm)) :
    Reaches tm (wr tm x) s (· = s.config.state) (s.config.BiTape.write x) s.headPos 0 := by
  exact ⟨0, s.write x, completes_write s x, rfl, by simp [TMState.write], by simp [TMState.write], by simp⟩

theorem reaches_mv_right (s : St tm) :
    Reaches tm (mv tm .Right) s (· = s.config.state) s.config.BiTape.moveRight
      (s.headPos + 1) 1 := by
  refine ⟨_, s.move .Right, completes_move s .Right, rfl, ?_, ?_, ?_⟩
  · simp [TMState.move]
  · simp [TMState.move]
  · simp [TMState.moveCost]

theorem reaches_mv_left (s : St tm) :
    Reaches tm (mv tm .Left) s (· = s.config.state) s.config.BiTape.moveLeft
      (s.headPos - 1) 1 := by
  refine ⟨_, s.move .Left, completes_move s .Left, rfl, ?_, ?_, ?_⟩
  · simp [TMState.move]
  · simp [TMState.move, sub_eq_add_neg]
  · simp [TMState.moveCost]

theorem reaches_upd (s : St tm) (q : Label tm) :
    Reaches tm (upd tm q) s (· = some q) s.config.BiTape s.headPos 0 := by
  exact ⟨0, { s with config.state := some q }, completes_update s q, rfl, rfl, rfl, by simp⟩

/-- Sequencing: the second program may assume everything the first one guarantees. -/
theorem Reaches.seq {p q : P tm} {s : St tm} {lab₁ lab₂ : Option (Label tm) → Prop}
    {T₁ T₂ : BiTape (Sym tm)} {pos₁ pos₂ : ℤ} {t₁ t₂ : ℕ}
    (hp : Reaches tm p s lab₁ T₁ pos₁ t₁)
    (hq : ∀ s' : St tm, lab₁ s'.config.state → s'.config.BiTape = T₁ → s'.headPos = pos₁ →
      Reaches tm q s' lab₂ T₂ pos₂ t₂) :
    Reaches tm (do p; q) s lab₂ T₂ pos₂ (t₁ + t₂) := by
  obtain ⟨c₁, f₁, hc₁, hl₁, hT₁, hp₁, hct₁⟩ := hp
  obtain ⟨c₂, f₂, hc₂, hl₂, hT₂, hp₂, hct₂⟩ := hq f₁ hl₁ hT₁ hp₁
  exact ⟨c₁ + c₂, f₂, Completes.seq hc₁ hc₂, hl₂, hT₂, hp₂,
    by rw [TMCost.add_steps]; exact Nat.add_le_add hct₁ hct₂⟩

theorem Reaches.branch {c : TMCondition (labelTM tm)} {yes no : P tm} {s : St tm}
    {lab : Option (Label tm) → Prop} {T : BiTape (Sym tm)} {pos : ℤ} {t : ℕ}
    (h : Reaches tm (if c.eval s.config then yes else no) s lab T pos t) :
    Reaches tm (TMQuery.branch c yes no) s lab T pos t := by
  obtain ⟨c, f, hc, hl, hT, hp, hct⟩ := h
  exact ⟨c, f, Completes.branch hc, hl, hT, hp, hct⟩

/-- `select` runs the action of the unique case whose test holds. -/
theorem Reaches.select {α : Type} (cases : List α) (test : α → TMCondition (labelTM tm))
    (action : α → P tm) (chosen : α) {s : St tm} {lab : Option (Label tm) → Prop}
    {T : BiTape (Sym tm)} {pos : ℤ} {t : ℕ} (hmem : chosen ∈ cases)
    (htest : ∀ a, (test a).eval s.config = true ↔ a = chosen)
    (h : Reaches tm (action chosen) s lab T pos t) :
    Reaches tm (TMQuery.select cases test action) s lab T pos t := by
  classical
  obtain ⟨c, f, hc, hl, hT, hp, hct⟩ := h
  have htest' : ∀ a, (test a).eval s.config = decide (a = chosen) := fun a => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact htest a
  exact ⟨c, f, select_correct cases test action chosen _ f c hmem htest' hc, hl, hT, hp, hct⟩

theorem Reaches.while_false {c : TMCondition (labelTM tm)} {body : P tm} {s : St tm}
    (hc : c.eval s.config = false) :
    Reaches tm (whileLoop c body) s (· = s.config.state) s.config.BiTape s.headPos 0 := by
  exact ⟨0, s, completes_while_false _ _ s hc, rfl, rfl, rfl, by simp⟩

/-- One iteration of a loop followed by the remaining iterations. -/
theorem Reaches.while_step {c : TMCondition (labelTM tm)} {body : P tm} {s : St tm}
    {lab₁ lab₂ : Option (Label tm) → Prop} {T₁ T₂ : BiTape (Sym tm)} {pos₁ pos₂ : ℤ}
    {t₁ t₂ : ℕ} (hc : c.eval s.config = true) (hbody : Reaches tm body s lab₁ T₁ pos₁ t₁)
    (hrest : ∀ s' : St tm, lab₁ s'.config.state → s'.config.BiTape = T₁ → s'.headPos = pos₁ →
      Reaches tm (whileLoop c body) s' lab₂ T₂ pos₂ t₂) :
    Reaches tm (whileLoop c body) s lab₂ T₂ pos₂ (t₁ + t₂) := by
  obtain ⟨c₁, f₁, hc₁, hl₁, hT₁, hp₁, hct₁⟩ := hbody
  obtain ⟨c₂, f₂, hc₂, hl₂, hT₂, hp₂, hct₂⟩ := hrest f₁ hl₁ hT₁ hp₁
  exact ⟨c₁ + c₂, f₂, Completes.while_step hc hc₁ hc₂, hl₂, hT₂, hp₂,
    by rw [TMCost.add_steps]; exact Nat.add_le_add hct₁ hct₂⟩

/-! ## The tests used by the programs -/

theorem eval_symIs (x : Option (Sym tm)) (cfg : (labelTM tm).Cfg) :
    (symIs tm x).eval cfg = true ↔ cfg.BiTape.head = x := by
  simp [symIs]

theorem eval_labelIs (q : Label tm) (cfg : (labelTM tm).Cfg) :
    (labelIs tm q).eval cfg = true ↔ cfg.state = some q := by
  simp only [labelIs, TMCondition.eval, decide_eq_true_eq]
  exact Iff.rfl

theorem eval_not (c : TMCondition (labelTM tm)) (cfg : (labelTM tm).Cfg) :
    (TMCondition.not c).eval cfg = !c.eval cfg := by
  simp [TMCondition.eval]

end RingCSP.TM
