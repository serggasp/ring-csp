module

public import RingCSP.SpecLastB

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

theorem SignedComb_term {S : Shape} {W : ℕ} {cost : SCosts S} (h : SCostsLe S W cost)
    (j : Fin S.m) (ψ : S.Assign (S.scope j)) (hψ : cost j ψ ≠ none) :
    (((shiftCosts S W cost j ψ).getD 0 : ℕ) : ℤ) = (cost j ψ).getD 0 + W := by
  rcases hc : cost j ψ with _ | c
  · exact absurd hc hψ
  · have hcW := h j ψ c hc
    simp [shiftCosts, hc]
    omega

theorem SignedComb_feas {S : Shape} {W : ℕ} {cost : SCosts S} (φ : S.FullAssign) :
    (∀ j, shiftCosts S W cost j (fun x => φ x) ≠ none) ↔ (∀ j, cost j (fun x => φ x) ≠ none) := by
  refine forall_congr' fun j => ?_
  rcases hc : cost j (fun x => φ x) with _ | c <;> simp [shiftCosts, hc]

theorem SignedComb_sum {S : Shape} {W : ℕ} {cost : SCosts S} (h : SCostsLe S W cost)
    (φ : S.FullAssign) (hφ : ∀ j, cost j (fun x => φ x) ≠ none) :
    ((∑ j, (shiftCosts S W cost j (fun x => φ x)).getD 0 : ℕ) : ℤ) =
      (∑ j, (cost j (fun x => φ x)).getD 0) + ((S.m * W : ℕ) : ℤ) := by
  push_cast
  rw [Finset.sum_congr rfl fun j _ => SignedComb_term h j (fun x => φ x) (hφ j)]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_const, Finset.card_univ]

theorem SignedComb_map_inf {α : Type} [DecidableEq α] (s : Finset α) (g : α → ℕ) {f : ℕ → ℤ}
    (hf : Monotone f) :
    WithTop.map f (s.inf fun φ => ((g φ : ℕ) : WithTop ℕ)) =
      s.inf fun φ => ((f (g φ) : ℤ) : WithTop ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, Finset.inf_insert, ← ih]
    have hm := (WithTop.monotone_map_iff.2 hf)
    rw [hm.map_min]
    rfl

theorem SignedComb_map_sup {α : Type} [DecidableEq α] (s : Finset α) (g : α → ℕ) {f : ℕ → ℤ}
    (hf : Monotone f) :
    WithBot.map f (s.sup fun φ => ((g φ : ℕ) : WithBot ℕ)) =
      s.sup fun φ => ((f (g φ) : ℤ) : WithBot ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ← ih]
    have hm := (WithBot.monotone_map_iff.2 hf)
    rw [hm.map_max]
    rfl

theorem shiftCosts_le {S : Shape} {W : ℕ} {cost : SCosts S} (h : SCostsLe S W cost) :
    ∀ j y b, shiftCosts S W cost j y = some b → b ≤ 2 * W := by
  intro j y b hb
  rcases hc : cost j y with _ | c
  · simp [shiftCosts, hc] at hb
  · have hcW := h j y c hc
    simp [shiftCosts, hc] at hb
    omega

theorem sCostCount_eq {S : Shape} {W : ℕ} {cost : SCosts S} (h : SCostsLe S W cost) (a : ℤ)
    (ha : -((S.m * W : ℕ) : ℤ) ≤ a) :
    sCostCount S cost a = costCount S (shiftCosts S W cost) (a + ((S.m * W : ℕ) : ℤ)).toNat := by
  classical
  unfold sCostCount costCount sTotCost
  congr 1
  refine Finset.filter_congr fun φ _ => ?_
  constructor
  · rintro ⟨hf, ht⟩
    have hs := SignedComb_sum h φ hf
    refine ⟨(SignedComb_feas φ).2 hf, ?_⟩
    omega
  · rintro ⟨hf, ht⟩
    have hs := SignedComb_sum h φ ((SignedComb_feas φ).1 hf)
    refine ⟨(SignedComb_feas φ).1 hf, ?_⟩
    omega

theorem sMinCost_eq {S : Shape} {W : ℕ} {cost : SCosts S} (h : SCostsLe S W cost) :
    WithTop.map (fun a : ℕ => (a : ℤ) - ((S.m * W : ℕ) : ℤ)) (minCost S (shiftCosts S W cost)) =
      sMinCost S cost := by
  classical
  unfold minCost sMinCost
  rw [SignedComb_map_inf _ _ (f := fun a : ℕ => (a : ℤ) - ((S.m * W : ℕ) : ℤ))
    (fun a b hab => by simp only; omega)]
  refine Finset.inf_congr ?_ ?_
  · exact Finset.filter_congr fun φ _ => SignedComb_feas φ
  · intro φ hφ
    have hf := (Finset.mem_filter.1 hφ).2
    have key : ((totCost S (shiftCosts S W cost) φ : ℕ) : ℤ) = sTotCost S cost φ + ((S.m * W : ℕ) : ℤ) := by
      unfold totCost sTotCost
      exact SignedComb_sum h φ hf
    congr 1
    omega

theorem sMaxCost_eq {S : Shape} {W : ℕ} {cost : SCosts S} (h : SCostsLe S W cost) :
    WithBot.map (fun a : ℕ => (a : ℤ) - ((S.m * W : ℕ) : ℤ)) (maxCost S (shiftCosts S W cost)) =
      sMaxCost S cost := by
  classical
  unfold maxCost sMaxCost
  rw [SignedComb_map_sup _ _ (f := fun a : ℕ => (a : ℤ) - ((S.m * W : ℕ) : ℤ))
    (fun a b hab => by simp only; omega)]
  refine Finset.sup_congr ?_ ?_
  · exact Finset.filter_congr fun φ _ => SignedComb_feas φ
  · intro φ hφ
    have hf := (Finset.mem_filter.1 hφ).2
    have key : ((totCost S (shiftCosts S W cost) φ : ℕ) : ℤ) = sTotCost S cost φ + ((S.m * W : ℕ) : ℤ) := by
      unfold totCost sTotCost
      exact SignedComb_sum h φ hf
    congr 1
    omega

end RingCSP.LastB
