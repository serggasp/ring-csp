module

public import RingCSP.Space2.SDefs

@[expose] public section

namespace RingCSP.Space2
open RingCSP.TM Algolean.Algorithms TMQuery
section generic

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol] [DecidableEq Symbol]
  {M : Cslib.Turing.SingleTapeTM Symbol} [DecidableEq M.State]

/-- A head move inserts one cell within distance one of the head. -/
theorem S03_insert_sub (C : Finset ℤ) (h p : ℤ) (hp : |p - h| ≤ 1) :
    insert p C ⊆ C ∪ Finset.Icc (h - 1) (h + 1) := by
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  intro x hx
  rw [Finset.mem_insert] at hx
  rw [Finset.mem_union, Finset.mem_Icc]
  rcases hx with rfl | hx
  · right; constructor <;> omega
  · left; exact hx

/-- One interpreter step: its cells lie within its cost of the start, and the head moves at
most as far as its cost. -/
theorem S03_step {α β : Type} (q : TMQuery M α) (next : α → Prog (TMQuery M) β)
    (s : TMState M) :
    (TMQuery.step q next s).machine.cellsAllocated ⊆ s.cellsAllocated ∪
        Finset.Icc (s.headPos - ((TMQuery.step q next s).cost.steps : ℤ))
          (s.headPos + ((TMQuery.step q next s).cost.steps : ℤ)) ∧
      s.cellsAllocated ⊆ (TMQuery.step q next s).machine.cellsAllocated ∧
      |(TMQuery.step q next s).machine.headPos - s.headPos| ≤
        ((TMQuery.step q next s).cost.steps : ℤ) := by
  cases q with
  | write sym => simp [TMQuery.step]
  | update st => simp [TMQuery.step]
  | branchCode c yes no => simp [TMQuery.step]
  | whileCode c body => simp [TMQuery.step]
  | move dir =>
    cases dir <;> simp [TMQuery.step] <;> exact S03_insert_sub _ _ _ (by norm_num)

/-- Fuel-indexed version of `completes_cells` for `execute`. -/
theorem S03_exec {α : Type} (fuel : ℕ) (p : Prog (TMQuery M) α) (s : TMState M)
    (result : Algolean.AddWriter TMCost α) (final : ExecutionState M)
    (h : execute fuel p s = some (result, final)) :
    final.machine.cellsAllocated ⊆ s.cellsAllocated ∪
        Finset.Icc (s.headPos - (result.tell.steps : ℤ)) (s.headPos + (result.tell.steps : ℤ)) ∧
      s.cellsAllocated ⊆ final.machine.cellsAllocated ∧
      |final.machine.headPos - s.headPos| ≤ (result.tell.steps : ℤ) := by
  induction fuel generalizing p s result final with
  | zero =>
    cases p with
    | pure a =>
      simp only [Cslib.FreeM.pure_eq_pure, FuelExecMonad.execute_pure,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | liftBind q next => simp only [FuelExecMonad.execute_zero_liftBind] at h; cases h
  | succ fuel ih =>
    cases p with
    | pure a =>
      simp only [Cslib.FreeM.pure_eq_pure, FuelExecMonad.execute_pure,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | liftBind q next =>
      simp only [FuelExecMonad.execute_liftBind_succ] at h
      cases hr : execute fuel (TMQuery.step q next s).program
          (TMQuery.step q next s).machine with
      | none => simp [hr] at h
      | some pair =>
        obtain ⟨r, u⟩ := pair
        simp only [hr, Option.pure_def] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3⟩ := ih _ _ _ _ hr
        obtain ⟨g1, g2, g3⟩ := S03_step q next s
        obtain ⟨g3a, g3b⟩ := abs_le.1 g3
        simp only [TMCost.add_steps] at h1 h2 h3 ⊢
        push_cast
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_union.1 (h1 hx) with hx1 | hx1
          · rcases Finset.mem_union.1 (g1 hx1) with hx2 | hx2
            · exact Finset.mem_union_left _ hx2
            · refine Finset.mem_union_right _ ?_
              rw [Finset.mem_Icc] at hx2 ⊢
              constructor <;> omega
          · refine Finset.mem_union_right _ ?_
            rw [Finset.mem_Icc] at hx1 ⊢
            constructor <;> omega
        · exact g2.trans h2
        · calc |u.machine.headPos - s.headPos|
              ≤ |u.machine.headPos - (TMQuery.step q next s).machine.headPos| +
                |(TMQuery.step q next s).machine.headPos - s.headPos| := abs_sub_le _ _ _
            _ ≤ (r.tell.steps : ℤ) + ((TMQuery.step q next s).cost.steps : ℤ) :=
                add_le_add h3 g3
            _ = _ := by ring

/-- A completed program only adds cells within `cost.steps` of its start. -/
theorem completes_cells {p : Prog (TMQuery M) Unit} {s final : TMState M} {cost : TMCost}
    (h : Completes p s cost final) :
    s.cellsAllocated ⊆ final.cellsAllocated ∧
      final.cellsAllocated ⊆ s.cellsAllocated ∪
        Finset.Icc (s.headPos - cost.steps) (s.headPos + cost.steps) := by
  obtain ⟨fuel, hf⟩ := h
  obtain ⟨h1, h2, _⟩ := S03_exec fuel p s _ _ hf
  exact ⟨h2, h1⟩

end generic

variable {tm : Turing.FinTM2} [∀ k, Fintype (tm.Γ k)]

theorem Reaches.toA {p : P tm} {s : St tm} {lab : Option (Label tm) → Prop}
    {T : Cslib.Turing.BiTape (Sym tm)} {pos : ℤ} {t : ℕ} (h : Reaches tm p s lab T pos t) :
    ReachesA tm p s lab T pos t (Finset.Icc (s.headPos - t) (s.headPos + t)) := by
  obtain ⟨cost, final, hc, hl, hT, hp, ht⟩ := h
  refine ⟨cost, final, hc, hl, hT, hp, ht, ?_⟩
  have hcells := (completes_cells hc).2
  refine hcells.trans (Finset.union_subset_union (subset_refl _) ?_)
  exact Finset.Icc_subset_Icc (by omega) (by omega)

theorem ReachesA.toReaches {p : P tm} {s : St tm} {lab : Option (Label tm) → Prop}
    {T : Cslib.Turing.BiTape (Sym tm)} {pos : ℤ} {t : ℕ} {A : Finset ℤ}
    (h : ReachesA tm p s lab T pos t A) : Reaches tm p s lab T pos t := by
  obtain ⟨cost, final, hc, hl, hT, hp, ht, _⟩ := h
  exact ⟨cost, final, hc, hl, hT, hp, ht⟩

theorem ReachesA.mono {p : P tm} {s : St tm} {lab lab' : Option (Label tm) → Prop}
    {T : Cslib.Turing.BiTape (Sym tm)} {pos : ℤ} {t t' : ℕ} {A A' : Finset ℤ}
    (h : ReachesA tm p s lab T pos t A) (hlab : ∀ q, lab q → lab' q) (ht : t ≤ t')
    (hA : A ⊆ A') : ReachesA tm p s lab' T pos t' A' := by
  obtain ⟨cost, final, hc, hl, hT, hp, ht₀, hw⟩ := h
  exact ⟨cost, final, hc, hlab _ hl, hT, hp, le_trans ht₀ ht,
    hw.trans (Finset.union_subset_union (subset_refl _) hA)⟩

theorem ReachesA.seq {p q : P tm} {s : St tm} {lab₁ lab₂ : Option (Label tm) → Prop}
    {T₁ T₂ : Cslib.Turing.BiTape (Sym tm)} {pos₁ pos₂ : ℤ} {t₁ t₂ : ℕ} {A₁ A₂ : Finset ℤ}
    (hp : ReachesA tm p s lab₁ T₁ pos₁ t₁ A₁)
    (hq : ∀ s' : St tm, lab₁ s'.config.state → s'.config.BiTape = T₁ → s'.headPos = pos₁ →
      ReachesA tm q s' lab₂ T₂ pos₂ t₂ A₂) :
    ReachesA tm (do p; q) s lab₂ T₂ pos₂ (t₁ + t₂) (A₁ ∪ A₂) := by
  obtain ⟨c₁, f₁, hc₁, hl₁, hT₁, hp₁, ht₁, hw₁⟩ := hp
  obtain ⟨c₂, f₂, hc₂, hl₂, hT₂, hp₂, ht₂, hw₂⟩ := hq f₁ hl₁ hT₁ hp₁
  refine ⟨c₁ + c₂, f₂, Completes.seq hc₁ hc₂, hl₂, hT₂, hp₂, ?_, ?_⟩
  · rw [TMCost.add_steps]; exact Nat.add_le_add ht₁ ht₂
  · intro x hx
    rcases Finset.mem_union.1 (hw₂ hx) with h1 | h1
    · rcases Finset.mem_union.1 (hw₁ h1) with h2 | h2
      · exact Finset.mem_union_left _ h2
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h2)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h1)

end RingCSP.Space2
