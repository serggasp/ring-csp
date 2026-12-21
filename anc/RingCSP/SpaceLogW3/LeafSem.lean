module

public import RingCSP.SpaceLogW3.W3Defs
public import RingCSP.Group3W.OCount
public import RingCSP.Group3W.OSem

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpec RingCSPSpecWRate RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW3 RingCSP.Front RingCSP.Group3W

/-- The assignment of `Fin n` read as a `RCNF` assignment (indices `≥ n` read `false`). -/
private def LeafSem_beta {n : ℕ} (φ : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then φ ⟨i, h⟩ else false

private theorem LeafSem_beta_val {n : ℕ} (φ : Fin n → Bool) (x : Fin n) :
    LeafSem_beta φ x.val = φ x := by
  simp [LeafSem_beta]

private theorem LeafSem_toR_var {n : ℕ} (F : Clauses n) :
    ∀ cl ∈ toR F, ∀ l ∈ cl, l.1 < n := by
  intro cl hcl l hl
  unfold toR at hcl
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hcl
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl
  exact x.1.isLt

private theorem LeafSem_toR_long (k' : ℕ) {n : ℕ} (F : Clauses n) :
    ((toR F).filter fun cl => decide (k' < cl.length)).length = longCount k' F := by
  unfold toR longCount
  rw [List.filter_map]
  simp [Function.comp_def]

private theorem LeafSem_toR_iff {n : ℕ} (F : Clauses n) (φ : Fin n → Bool) :
    RCNF.eval (toR F) (LeafSem_beta φ) = true ↔ ∀ cl ∈ F, ∃ l ∈ cl, φ l.1 = l.2 := by
  simp [toR, RCNF.eval, RCNF.clauseEval, List.all_map, List.any_map, Function.comp_def,
    LeafSem_beta_val]

private theorem LeafSem_clause {n : ℕ} (φ : Fin n → Bool) (cl : List (ℕ × Bool))
    (hcl : ∀ l ∈ cl, l.1 < n) :
    (∃ l' ∈ cl.filterMap (fun l => if h : l.1 < n then some (⟨l.1, h⟩, l.2) else none),
        φ l'.1 = l'.2) ↔ RCNF.clauseEval cl (LeafSem_beta φ) = true := by
  simp only [RCNF.clauseEval, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨l', hl', hφ⟩
    obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.1 hl'
    have hlt := hcl a ha
    rw [dif_pos hlt, Option.some.injEq] at hfa
    subst hfa
    exact ⟨a, ha, by simpa [LeafSem_beta, hlt] using hφ⟩
  · rintro ⟨a, ha, hβ⟩
    have hlt := hcl a ha
    refine ⟨(⟨a.1, hlt⟩, a.2), List.mem_filterMap.2 ⟨a, ha, by rw [dif_pos hlt]⟩, ?_⟩
    simpa [LeafSem_beta, hlt] using hβ

private theorem LeafSem_ofR {n : ℕ} (φ : Fin n → Bool) (G : RCNF)
    (hG : ∀ cl ∈ G, ∀ l ∈ cl, l.1 < n) :
    (∀ cl ∈ ofR n G, ∃ l ∈ cl, φ l.1 = l.2) ↔ RCNF.eval G (LeafSem_beta φ) = true := by
  unfold ofR
  simp only [RCNF.eval, List.all_eq_true]
  constructor
  · intro h cl hcl
    exact (LeafSem_clause φ cl (hG cl hcl)).1 (h _ (List.mem_map_of_mem hcl))
  · intro h cl' hcl'
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hcl'
    exact (LeafSem_clause φ cl (hG cl hcl)).2 (h cl hcl)

private theorem LeafSem_moCount {n W : ℕ} (G : Clauses n) (w : Fin n → Fin (W + 1)) (a : ℕ) :
    moCount G w a = ∑ φ : Fin n → Bool, if ((∀ cl ∈ G, ∃ l ∈ cl, φ l.1 = l.2) ∧
      (∑ i, if φ i then (w i : ℕ) else 0) = a) then 1 else 0 := by
  unfold moCount
  rw [Finset.card_filter]

private theorem LeafSem_sum_list {n : ℕ} (g : Clauses n → (Fin n → Bool) → ℕ)
    (L : List (Clauses n)) :
    (L.map fun G => ∑ φ : Fin n → Bool, g G φ).sum =
      ∑ φ : Fin n → Bool, (L.map fun G => g G φ).sum := by
  induction L with
  | nil => simp
  | cons G L ih => simp [ih, Finset.sum_add_distrib]

/-- The leaf formulas have width at most `k'`. -/
theorem leafFs_width (k' n : ℕ) (hk : 1 ≤ k') (F : Clauses n) :
    ∀ G ∈ leafFs k' n F, ∀ cl ∈ G, cl.length ≤ k' := by
  intro G hG cl hcl
  unfold leafFs at hG
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hG
  obtain ⟨-, hW, -⟩ := oLeafF_ok k' n hk (toR F) (LeafSem_toR_var F) y hy
  unfold ofR at hcl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcl
  exact le_trans (List.length_filterMap_le _ _) (hW c hc).1

/-- The number of leaves. -/
theorem leafFs_length (k' n : ℕ) (hk : 1 ≤ k') (F : Clauses n) :
    (leafFs k' n F).length ≤
      ∑ j ∈ Finset.range (n / k' + 1), (longCount k' F + n / k').choose j := by
  unfold leafFs
  rw [List.length_map]
  have h := (oLeaves_spec k' n hk (toR F) (LeafSem_toR_var F)).1
  rw [LeafSem_toR_long k' F] at h
  exact h

/-- The counts by weight add up over the leaves. -/
theorem moCount_leafFs (k' n W : ℕ) (hk : 1 ≤ k') (F : Clauses n) (w : Fin n → Fin (W + 1))
    (a : ℕ) : moCount F w a = ((leafFs k' n F).map fun G => moCount G w a).sum := by
  have hF := LeafSem_toR_var F
  have hsum : ∀ φ : Fin n → Bool,
      ((leafFs k' n F).map fun G => if (∀ cl ∈ G, ∃ l ∈ cl, φ l.1 = l.2) then 1 else 0).sum =
        if (∀ cl ∈ F, ∃ l ∈ cl, φ l.1 = l.2) then 1 else 0 := by
    intro φ
    have hS : ((oLeaves k' n (toR F)).map fun y =>
        if RCNF.eval (oLeafF y) (LeafSem_beta φ) = true then 1 else 0).sum =
          if RCNF.eval (toR F) (LeafSem_beta φ) = true then 1 else 0 :=
      oSum_leaves k' (((toR F).filter fun cl => decide (k' < cl.length)).length + n / k')
        (toR F) (LeafSem_beta φ) (fun x hx => (oLeaves_spec k' n hk (toR F) hF).2.1 x hx)
    simp only [LeafSem_toR_iff] at hS
    have hpt : ∀ y ∈ oLeaves k' n (toR F),
        ((fun G : Clauses n => if (∀ cl ∈ G, ∃ l ∈ cl, φ l.1 = l.2) then 1 else 0) ∘
          fun y => ofR n (oLeafF y)) y =
        if RCNF.eval (oLeafF y) (LeafSem_beta φ) = true then 1 else 0 := by
      intro y hy
      obtain ⟨-, hW, -⟩ := oLeafF_ok k' n hk (toR F) hF y hy
      simp only [Function.comp_apply]
      simp only [LeafSem_ofR φ (oLeafF y) (fun cl hcl l hl => (hW cl hcl).2 l hl)]
    unfold leafFs
    rw [List.map_map, List.map_congr_left hpt]
    exact hS
  simp only [LeafSem_moCount]
  rw [LeafSem_sum_list]
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases hw : (∑ i, if φ i then (w i : ℕ) else 0) = a
  · simpa [hw] using (hsum φ).symm
  · simp [hw]

/-- Fewer clauses are longer than a larger bound. -/
theorem longCount_mono {n : ℕ} {k k' : ℕ} (h : k ≤ k') (F : Clauses n) :
    longCount k' F ≤ longCount k F := by
  unfold longCount
  induction F with
  | nil => simp
  | cons c F ih =>
    by_cases h1 : k' < c.length <;> by_cases h2 : k < c.length <;>
      simp [List.filter_cons, h1, h2] <;> omega

/-- The counts are at most `2^n`. -/
theorem moCount_le {n W : ℕ} (F : Clauses n) (w : Fin n → Fin (W + 1)) (a : ℕ) :
    moCount F w a ≤ 2 ^ n := by
  unfold moCount
  exact le_trans (Finset.card_filter_le _ _) (by simp)

end RingCSP.SpaceLogW3
