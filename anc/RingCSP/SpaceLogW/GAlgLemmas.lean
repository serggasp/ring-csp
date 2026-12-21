module

public import RingCSP.SpecSpaceLogW

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpaceLogW

variable {n : ℕ} (β : ℕ) (f : Polynomial ℤ) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n))

/-- Helper: `foldr` of an append, for an associative operation with a left neutral element. -/
theorem GAlgLemmas_foldr_append {α : Type} (op : α → α → α) (e : α)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (he : ∀ a, op e a = a)
    (l1 l2 : List α) :
    (l1 ++ l2).foldr op e = op (l1.foldr op e) (l2.foldr op e) := by
  induction l1 with
  | nil => simp [he]
  | cons a l ih => simp [ih, hassoc]

/-- Helper: `foldr` of a `flatMap`. -/
theorem GAlgLemmas_foldr_flatMap {α γ : Type} (op : γ → γ → γ) (e : γ)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (he : ∀ a, op e a = a)
    (L : List α) (h : α → List γ) :
    (L.flatMap h).foldr op e = (L.map fun x => (h x).foldr op e).foldr op e := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_cons, List.foldr_cons]
    rw [GAlgLemmas_foldr_append op e hassoc he, ih]

/-- **R5a.** Output of a concatenation. -/
theorem gAlg_output_append (A B : GAlg n) :
    GAlg.output β f (A ++ B) w ω = min (GAlg.output β f A w ω) (GAlg.output β f B w ω) := by
  unfold GAlg.output
  rw [List.map_append, GAlgLemmas_foldr_append min ⊤
    (fun a b c => min_assoc a b c) (fun a => min_eq_right le_top)]

/-- **R5a.** Cost of a concatenation. -/
theorem gAlg_cost_append (A B : GAlg n) :
    GAlg.cost β (A ++ B) = GAlg.cost β A + GAlg.cost β B := by
  unfold GAlg.cost
  rw [List.map_append, List.sum_append]

/-- **R5a.** Space of a concatenation. -/
theorem gAlg_space_append (A B : GAlg n) :
    GAlg.space β (A ++ B) = max (GAlg.space β A) (GAlg.space β B) := by
  unfold GAlg.space
  rw [List.map_append, GAlgLemmas_foldr_append max 0
    (fun a b c => max_assoc a b c) (fun a => Nat.zero_max a)]

/-- **R5a.** Output of a `flatMap`. -/
theorem gAlg_output_flatMap {α : Type} (L : List α) (g : α → GAlg n) :
    GAlg.output β f (L.flatMap g) w ω = (L.map fun x => GAlg.output β f (g x) w ω).foldr min ⊤ := by
  unfold GAlg.output
  rw [List.map_flatMap, GAlgLemmas_foldr_flatMap min ⊤
    (fun a b c => min_assoc a b c) (fun a => min_eq_right le_top)]

/-- **R5a.** Cost of a `flatMap`. -/
theorem gAlg_cost_flatMap {α : Type} (L : List α) (g : α → GAlg n) :
    GAlg.cost β (L.flatMap g) = (L.map fun x => GAlg.cost β (g x)).sum := by
  induction L with
  | nil => simp [GAlg.cost]
  | cons a L ih =>
    rw [List.flatMap_cons, gAlg_cost_append, ih, List.map_cons, List.sum_cons]

/-- **R5a.** Space of a `flatMap`. -/
theorem gAlg_space_flatMap {α : Type} (L : List α) (g : α → GAlg n) :
    GAlg.space β (L.flatMap g) = (L.map fun x => GAlg.space β (g x)).foldr max 0 := by
  unfold GAlg.space
  rw [List.map_flatMap, GAlgLemmas_foldr_flatMap max 0
    (fun a b c => max_assoc a b c) (fun a => Nat.zero_max a)]

/-- **R5a.** The space is at most `S` iff every run's space is. -/
theorem gAlg_space_le_iff (A : GAlg n) (S : ℕ) :
    GAlg.space β A ≤ S ↔ ∀ p ∈ A, gSpace 1 β p.prog ≤ S := by
  induction A with
  | nil => simp [GAlg.space]
  | cons a A ih =>
    have h1 : GAlg.space β (a :: A) = max (gSpace 1 β a.prog) (GAlg.space β A) := by
      unfold GAlg.space
      simp
    rw [h1, max_le_iff, ih]
    simp

end RingCSP.SpaceLogW
