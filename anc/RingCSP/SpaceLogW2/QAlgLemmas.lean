module

public import RingCSP.SpecSpaceLogW2

@[expose] public section

namespace RingCSP.SpaceLogW2

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2

open Classical in
/-- **M1.** The least label with a nonzero result of the runs `(a, P a)`, `a ∈ L`. -/
theorem qAlg_outMin_map {Q G : Type} [CommRing G] (env : Q → G) (L : List ℕ)
    (P : ℕ → List (RInstr Q)) :
    QAlg.outMin env (L.map fun a => (⟨a, P a⟩ : QRun Q)) =
      (L.toFinset.filter fun a => rrun env (P a) 0 ≠ 0).inf fun a => ((a : ℕ) : WithTop ℕ) := by
  unfold QAlg.outMin
  simp only [List.map_map, Function.comp_def]
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.foldr_cons, ih, List.toFinset_cons, Finset.filter_insert]
    by_cases h : rrun env (P a) 0 = 0
    · simp [h]
    · simp [h, Finset.inf_insert]

open Classical in
/-- **M1.** The largest label with a nonzero result of the runs `(a, P a)`, `a ∈ L`. -/
theorem qAlg_outMax_map {Q G : Type} [CommRing G] (env : Q → G) (L : List ℕ)
    (P : ℕ → List (RInstr Q)) :
    QAlg.outMax env (L.map fun a => (⟨a, P a⟩ : QRun Q)) =
      (L.toFinset.filter fun a => rrun env (P a) 0 ≠ 0).sup fun a => ((a : ℕ) : WithBot ℕ) := by
  unfold QAlg.outMax
  simp only [List.map_map, Function.comp_def]
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.foldr_cons, ih, List.toFinset_cons, Finset.filter_insert]
    by_cases h : rrun env (P a) 0 = 0
    · simp [h]
    · simp [h, Finset.sup_insert]

/-- **M1.** Cost and space of the runs `(a, P a)`. -/
theorem qAlg_cost_space_map {Q : Type} (ν β : ℕ) (L : List ℕ) (P : ℕ → List (RInstr Q)) :
    QAlg.cost ν β (L.map fun a => (⟨a, P a⟩ : QRun Q)) = (L.map fun a => gCost ν β (P a)).sum ∧
      QAlg.space ν β (L.map fun a => (⟨a, P a⟩ : QRun Q)) =
        (L.map fun a => gSpace ν β (P a)).foldr max 0 := by
  unfold QAlg.cost QAlg.space
  constructor <;> simp only [List.map_map, Function.comp_def]

open Classical in
/-- **M1.** The least and the largest cost through the counts `N_a`, `a ≤ m W`. -/
theorem minCost_maxCost_eq (S : Shape) (cost : Costs S) (W : ℕ)
    (hc : ∀ j y b, cost j y = some b → b ≤ W) :
    minCost S cost = ((Finset.range (S.m * W + 1)).filter fun a => costCount S cost a ≠ 0).inf
        (fun a => ((a : ℕ) : WithTop ℕ)) ∧
      maxCost S cost = ((Finset.range (S.m * W + 1)).filter fun a => costCount S cost a ≠ 0).sup
        (fun a => ((a : ℕ) : WithBot ℕ)) := by
  have hbound : ∀ φ : S.FullAssign, Feasible S cost φ → totCost S cost φ ≤ S.m * W := by
    intro φ hf
    unfold totCost
    have h : ∀ j ∈ (Finset.univ : Finset (Fin S.m)), (cost j (fun x => φ x)).getD 0 ≤ W := by
      intro j _
      cases hcj : cost j (fun x => φ x) with
      | none => exact absurd hcj (hf j)
      | some b => simpa using hc j _ b hcj
    calc ∑ j, (cost j (fun x => φ x)).getD 0
        ≤ (Finset.univ : Finset (Fin S.m)).card • W := Finset.sum_le_card_nsmul _ _ _ h
      _ = S.m * W := by simp
  have himg : (Finset.univ.filter (Feasible S cost)).image (totCost S cost) =
      (Finset.range (S.m * W + 1)).filter fun a => costCount S cost a ≠ 0 := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, ne_eq]
    constructor
    · rintro ⟨φ, hf, rfl⟩
      refine ⟨Nat.lt_succ_of_le (hbound φ hf), ?_⟩
      unfold costCount
      exact Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, rfl⟩)
    · rintro ⟨-, hne⟩
      unfold costCount at hne
      obtain ⟨φ, hφ⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      obtain ⟨-, hf, hs⟩ := Finset.mem_filter.mp hφ
      exact ⟨φ, hf, hs⟩
  have hmin : minCost S cost = ((Finset.univ.filter (Feasible S cost)).image
      (totCost S cost)).inf (fun a => ((a : ℕ) : WithTop ℕ)) := by
    unfold minCost
    rw [Finset.inf_image]
    rfl
  have hmax : maxCost S cost = ((Finset.univ.filter (Feasible S cost)).image
      (totCost S cost)).sup (fun a => ((a : ℕ) : WithBot ℕ)) := by
    unfold maxCost
    rw [Finset.sup_image]
    rfl
  rw [himg] at hmin hmax
  exact ⟨hmin, hmax⟩

end RingCSP.SpaceLogW2
