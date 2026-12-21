module

public import RingCSP.Space2.RDefs

@[expose] public section

namespace RingCSP.Space2

section

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity RingCSPSpecSpace RingCSPSpecSpace2
open RingCSP.Space RingCSP.Par

variable {n : ℕ}

/-- `foldr min ⊤` of an append is the `min` of the two folds. -/
theorem P3_foldr_min_append (xs ys : List (WithTop ℕ)) :
    (xs ++ ys).foldr min ⊤ = min (xs.foldr min ⊤) (ys.foldr min ⊤) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.foldr_cons, ih, min_assoc]

/-- `foldr max 0` of an append is the `max` of the two folds. -/
theorem P3_foldr_max_append (xs ys : List ℕ) :
    (xs ++ ys).foldr max 0 = max (xs.foldr max 0) (ys.foldr max 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    exact (max_assoc _ _ _).symm

/-- A `foldr max 0` is bounded by `b` when every entry is. -/
theorem P3_foldr_max_le (b : ℕ) (l : List ℕ) : (∀ x ∈ l, x ≤ b) → l.foldr max 0 ≤ b := by
  induction l with
  | nil => intro _; exact Nat.zero_le _
  | cons x l ih =>
    intro h
    simp only [List.foldr_cons]
    exact max_le (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem P3_output_append (A B : RPAlg n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    RPAlg.output (A ++ B) w ω = min (RPAlg.output A w ω) (RPAlg.output B w ω) := by
  unfold RPAlg.output
  rw [List.map_append, P3_foldr_min_append]

theorem P3_cost_append (A B : RPAlg n) : RPAlg.cost (A ++ B) = RPAlg.cost A + RPAlg.cost B := by
  unfold RPAlg.cost
  rw [List.map_append, List.sum_append]

theorem P3_space_append (A B : RPAlg n) :
    RPAlg.space (A ++ B) = max (RPAlg.space A) (RPAlg.space B) := by
  unfold RPAlg.space
  rw [List.map_append, P3_foldr_max_append]

theorem RPAlg.output_singleton (p : RPProg n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    RPAlg.output [p] w ω = p.result w ω := by
  unfold RPAlg.output
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  exact min_eq_left le_top

theorem RPAlg.cost_singleton (p : RPProg n) : RPAlg.cost [p] = p.cost := by
  simp [RPAlg.cost]

theorem RPAlg.space_singleton (p : RPProg n) : RPAlg.space [p] = p.space := by
  unfold RPAlg.space
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  exact max_eq_left (Nat.zero_le _)

theorem RPAlg.output_flatMap {α : Type} (l : List α) (f : α → RPAlg n) (w : Fin n → ℕ)
    (ω : Fin n → Fin (2 * n)) :
    RPAlg.output (l.flatMap f) w ω = (l.map fun a => (f a).output w ω).foldr min ⊤ := by
  induction l with
  | nil => simp [RPAlg.output]
  | cons a l ih =>
    rw [List.flatMap_cons, P3_output_append, ih, List.map_cons, List.foldr_cons]

theorem RPAlg.cost_flatMap {α : Type} (l : List α) (f : α → RPAlg n) :
    RPAlg.cost (l.flatMap f) = (l.map fun a => (f a).cost).sum := by
  induction l with
  | nil => simp [RPAlg.cost]
  | cons a l ih =>
    rw [List.flatMap_cons, P3_cost_append, ih, List.map_cons, List.sum_cons]

theorem RPAlg.space_flatMap {α : Type} (l : List α) (f : α → RPAlg n) :
    RPAlg.space (l.flatMap f) = (l.map fun a => (f a).space).foldr max 0 := by
  induction l with
  | nil => simp [RPAlg.space]
  | cons a l ih =>
    rw [List.flatMap_cons, P3_space_append, ih, List.map_cons, List.foldr_cons]

theorem RPAlg.space_flatMap_le {α : Type} (l : List α) (f : α → RPAlg n) (b : ℕ)
    (h : ∀ a ∈ l, (f a).space ≤ b) : RPAlg.space (l.flatMap f) ≤ b := by
  rw [RPAlg.space_flatMap]
  apply P3_foldr_max_le b
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  exact h a ha

/-- Each instruction costs at most `cm` when `co ≤ cm`. -/
theorem P3_rBitCost_le {Q : Type} (cm co : ℕ) (P : List (RInstr Q)) (h : co ≤ cm) :
    rBitCost cm co P ≤ P.length * cm := by
  have key : ∀ j : RInstr Q, (match j with | .mul _ _ _ => cm | _ => co) ≤ cm := by
    intro j
    cases j <;> simp [h]
  induction P with
  | nil => simp [rBitCost]
  | cons i P ih =>
    unfold rBitCost at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc _ ≤ cm + P.length * cm := Nat.add_le_add (key i) ih
      _ = (P.length + 1) * cm := by ring

theorem P3_cost_nat (p : RPProg n) : p.cost ≤ (p.D + 1) ^ 2 * (p.prog.length + 1) := by
  unfold RPProg.cost
  have h1 := P3_rBitCost_le ((p.D + 1) ^ 2) (p.D + 1) p.prog (Nat.le_self_pow two_ne_zero _)
  have h2 : p.D + 1 ≤ (p.D + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  calc rBitCost ((p.D + 1) ^ 2) (p.D + 1) p.prog + (p.D + 1)
      ≤ p.prog.length * (p.D + 1) ^ 2 + (p.D + 1) ^ 2 := Nat.add_le_add h1 h2
    _ = (p.D + 1) ^ 2 * (p.prog.length + 1) := by ring

theorem RPProg.cost_le (p : RPProg n) :
    (p.cost : ℝ) ≤ ((p.D : ℝ) + 1) ^ 2 * ((p.prog.length : ℝ) + 1) := by
  have h : ((p.cost : ℕ) : ℝ) ≤ (((p.D + 1) ^ 2 * (p.prog.length + 1) : ℕ) : ℝ) := by
    exact_mod_cast P3_cost_nat p
  push_cast at h
  exact h

end

end RingCSP.Space2
