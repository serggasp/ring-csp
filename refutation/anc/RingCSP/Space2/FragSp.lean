module

public import RingCSP.Space2.RunSp

@[expose] public section

namespace RingCSP.Space2

open Turing Groundwork.TM

variable {K : Type} [DecidableEq K] {Γ : K → Type} {τ : Type}

section helpers

variable {σ : Type}

/-- Iterates of a larger machine along a run of a placed machine are the placed iterates. -/
private theorem S09_iter_place {Λ Λ' : Type} (ι : Λ → Λ') (e : Option Λ')
    {M : Λ → TM2.Stmt Γ Λ σ} {M' : Λ' → TM2.Stmt Γ Λ' σ}
    (hM : ∀ l, M' (ι l) = place ι e (M l)) :
    ∀ {n : ℕ} {a b : TM2.Cfg Γ Λ σ}, Run (TM2.step M) a n b → ∀ j ≤ n,
      (flip bind (TM2.step M'))^[j] (some (placeCfg ι e a)) =
        Option.map (placeCfg ι e) ((flip bind (TM2.step M))^[j] (some a))
  | 0, _, _, _, j, hj => by obtain rfl : j = 0 := by omega
                            rfl
  | n + 1, ⟨none, v, S⟩, b, ⟨c, hc, _⟩, _, _ => by simp [TM2.step] at hc
  | n + 1, ⟨some l, v, S⟩, b, ⟨c, hc, h⟩, 0, _ => rfl
  | n + 1, ⟨some l, v, S⟩, b, ⟨c, hc, h⟩, j + 1, hj => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : flip bind (TM2.step M) (some ⟨some l, v, S⟩) = some c := hc
    have h2 : flip bind (TM2.step M') (some (placeCfg ι e ⟨some l, v, S⟩)) =
        some (placeCfg ι e c) := by
      show TM2.step M' (placeCfg ι e ⟨some l, v, S⟩) = _
      simp only [TM2.step, Option.some.injEq] at hc
      simp only [placeCfg, Option.elim, Function.comp, TM2.step, hM, stepAux_place, hc]
    rw [h1, h2]
    exact S09_iter_place ι e hM h j (by omega)

private theorem S09_runSp_place {Λ Λ' : Type} (ι : Λ → Λ') (e : Option Λ')
    {M : Λ → TM2.Stmt Γ Λ σ} {M' : Λ' → TM2.Stmt Γ Λ' σ}
    (hM : ∀ l, M' (ι l) = place ι e (M l)) {a b : TM2.Cfg Γ Λ σ} {n s : ℕ} (k : K)
    (h : RunSp (TM2.step M) (fun c => (c.stk k).length) a n b s) :
    RunSp (TM2.step M') (fun c => (c.stk k).length) (placeCfg ι e a) n (placeCfg ι e b) s := by
  refine ⟨run_place ι e hM h.1, fun j hj c hc => ?_⟩
  rw [S09_iter_place ι e hM h.1 j hj] at hc
  obtain ⟨c0, hc0, rfl⟩ := Option.map_eq_some_iff.mp hc
  exact h.2 j hj c0 hc0

end helpers

private theorem S09_to {P : Frag Γ (Option τ)} {S S' : ∀ k, List (Γ k)} {t s : ℕ}
    (h : FragWithinSp P S t S' s) : ∃ n ≤ t, P.Runs none S n S' ∧ ∀ k,
      RunSp (TM2.step P.m) (fun c => (c.stk k).length) ⟨some P.entry, none, S⟩ n
        ⟨none, none, S'⟩ s := by
  obtain ⟨n, hn, hr, hb⟩ := h
  exact ⟨n, hn, hr, fun k => ⟨hr, fun j hj c hc => hb j hj c hc k⟩⟩

private theorem S09_of {P : Frag Γ (Option τ)} {S S' : ∀ k, List (Γ k)} {t n s : ℕ} (hn : n ≤ t)
    (hr : P.Runs none S n S') (h : ∀ k,
      RunSp (TM2.step P.m) (fun c => (c.stk k).length) ⟨some P.entry, none, S⟩ n
        ⟨none, none, S'⟩ s) : FragWithinSp P S t S' s :=
  ⟨n, hn, hr, fun j hj c hc k => (h k).2 j hj c hc⟩

theorem FragWithinSp.of_within {P : Frag Γ (Option τ)} {S S' : ∀ k, List (Γ k)} {t s₀ : ℕ}
    (h : P.Within S t S') (hS : ∀ k, (S k).length ≤ s₀) :
    FragWithinSp P S t S' (s₀ + fragOps P * t) := by
  obtain ⟨n, hn, hr⟩ := h
  refine S09_of hn hr fun k => ?_
  have hD : ∀ l, stmtOps (P.m l) ≤ fragOps P := fun l =>
    Finset.le_sup (f := fun l => stmtOps (P.m l)) (Finset.mem_univ l)
  have := RunSp.of_run (f := TM2.step P.m) (μ := fun c => (c.stk k).length)
    (fun c c' hc => step_stk_le P.m (fragOps P) hD c c' hc k) hr
  refine RunSp.mono this ?_
  exact Nat.add_le_add (hS k) (Nat.mul_le_mul_left _ hn)

theorem FragWithinSp.mono {P : Frag Γ (Option τ)} {S S' : ∀ k, List (Γ k)} {t t' s s' : ℕ}
    (h : FragWithinSp P S t S' s) (ht : t ≤ t') (hs : s ≤ s') : FragWithinSp P S t' S' s' := by
  obtain ⟨n, hn, hr, hb⟩ := h
  exact ⟨n, hn.trans ht, hr, fun j hj c hc k => (hb j hj c hc k).trans hs⟩

theorem FragWithinSp.toWithin {P : Frag Γ (Option τ)} {S S' : ∀ k, List (Γ k)} {t s : ℕ}
    (h : FragWithinSp P S t S' s) : P.Within S t S' := by
  obtain ⟨n, hn, hr, -⟩ := h
  exact ⟨n, hn, hr⟩

theorem FragWithinSp.seq {P Q : Frag Γ (Option τ)} {S S' S'' : ∀ k, List (Γ k)} {t t' s s' : ℕ}
    (h₁ : FragWithinSp P S t S' s) (h₂ : FragWithinSp Q S' t' S'' s') :
    FragWithinSp (P.seq Q) S (t + t') S'' (max s s') := by
  obtain ⟨n, hn, hr, hb⟩ := S09_to h₁
  obtain ⟨n', hn', hr', hb'⟩ := S09_to h₂
  refine S09_of (Nat.add_le_add hn hn') (Frag.seq_runs hr hr') fun k => ?_
  have e1 := S09_runSp_place (M' := (P.seq Q).m) Sum.inl (some (.inr Q.entry))
    (fun _ => rfl) k (hb k)
  have e2 := S09_runSp_place (M' := (P.seq Q).m) Sum.inr none (fun _ => rfl) k (hb' k)
  exact RunSp.trans e1 e2

theorem FragWithinSp.loop_exit {q : TM2.Stmt Γ Unit (Option τ)} {B : Frag Γ (Option τ)}
    {S S' : ∀ k, List (Γ k)} {s : ℕ} (h : TM2.stepAux q none S = ⟨none, none, S'⟩)
    (hS : ∀ k, (S k).length ≤ s) (hS' : ∀ k, (S' k).length ≤ s) :
    FragWithinSp (Frag.loop q B) S 1 S' s := by
  have hr := Frag.loop_runs_exit (B := B) h
  refine ⟨1, le_rfl, hr, fun j hj c hc k => ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · cases hc; exact hS k
  · rw [hr.iterate] at hc
    cases hc; exact hS' k

theorem FragWithinSp.loop_iter {q : TM2.Stmt Γ Unit (Option τ)} {B : Frag Γ (Option τ)}
    {S S₁ S₂ S' : ∀ k, List (Γ k)} {t t' s : ℕ}
    (h : TM2.stepAux q none S = ⟨some (), none, S₁⟩) (hS : ∀ k, (S k).length ≤ s)
    (hB : FragWithinSp B S₁ t S₂ s) (hL : FragWithinSp (Frag.loop q B) S₂ t' S' s) :
    FragWithinSp (Frag.loop q B) S (1 + t + t') S' s := by
  obtain ⟨n, hn, hr, hb⟩ := S09_to hB
  obtain ⟨n', hn', hr', hb'⟩ := S09_to hL
  have hS₁ : ∀ k, (S₁ k).length ≤ s := fun k => (hb k).2 0 (Nat.zero_le _) _ rfl
  have h0 := run_head (M' := (Frag.loop q B).m) (l' := Sum.inl ()) (fun _ => Sum.inr B.entry)
    none rfl h
  refine S09_of (by omega) (Frag.loop_runs_iter h hr hr') fun k => ?_
  have e0 : RunSp (TM2.step (Frag.loop q B).m) (fun c => (c.stk k).length)
      ⟨some (Frag.loop q B).entry, none, S⟩ 1 ⟨some (Sum.inr B.entry), none, S₁⟩ s := by
    refine ⟨h0, fun j hj c hc => ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · cases hc; exact hS k
    · have h1 : (flip bind (TM2.step (Frag.loop q B).m))^[1]
          (some ⟨some (Frag.loop q B).entry, none, S⟩) =
            some ⟨some (Sum.inr B.entry), none, S₁⟩ := h0.iterate
      rw [h1] at hc
      cases hc; exact hS₁ k
  have e1 := S09_runSp_place (M' := (Frag.loop q B).m) Sum.inr (some (Sum.inl ()))
    (fun _ => rfl) k (hb k)
  have := RunSp.trans (RunSp.trans e0 e1) (hb' k)
  simpa only [max_self] using this

end RingCSP.Space2
