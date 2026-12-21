module

public import RingCSP.Steps.ProfDefs

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps

variable {n g ℓ : ℕ}

/-- A touched group exists when the clause is nonempty. -/
theorem FILE_touch_nonempty (hg : 0 < g) (grp : Fin n → Fin g) {ℓ : ℕ} (o : Obj n ℓ)
    (hne : (oCl o).Nonempty) : (touch hg grp o).Nonempty := by
  obtain ⟨l, hl⟩ := hne
  exact ⟨grp l.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hl))⟩

/-- Each object with a nonempty clause has exactly one owner. -/
theorem FILE_owner_sum (hg : 0 < g) (grp : Fin n → Fin g) {ℓ : ℕ} (o : Obj n ℓ)
    (hne : (oCl o).Nonempty) : ∑ a : Fin g, (if IsOwner hg grp o a then (1 : ℕ) else 0) = 1 := by
  have hT := FILE_touch_nonempty hg grp o hne
  rw [Finset.sum_eq_single ((touch hg grp o).min' hT)]
  · rw [if_pos (by unfold IsOwner; exact ⟨Finset.min'_mem _ _, fun b hb => Finset.min'_le _ _ hb⟩)]
  · intro b _ hb
    rw [if_neg]
    intro hO
    unfold IsOwner at hO
    obtain ⟨hO1, hO2⟩ := hO
    exact hb (le_antisymm (hO2 _ (Finset.min'_mem _ _)) (Finset.min'_le _ _ hO1))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The owners of the kind-0 marked objects add up to their number. -/
theorem FILE_sum_owner (hg : 0 < g) (grp : Fin n → Fin g) (Pm : Finset (Obj n ℓ))
    (hne : ∀ o ∈ Pm, (oCl o).Nonempty) :
    ∑ a : Fin g, (Pm.filter fun o => kind o = 0 ∧ IsOwner hg grp o a).card = nKind 0 Pm := by
  unfold nKind
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o ho
  by_cases hk : kind o = 0
  · simp only [hk, true_and, if_true]
    exact FILE_owner_sum hg grp o (hne o ho)
  · simp [hk]

/-- A pair of check `j` touches the group `home j`. -/
theorem FILE_home_mem (hg : 0 < g) (grp : Fin n → Fin g) {ℓ : ℕ} (j : Fin ℓ) (o : Obj n ℓ)
    (h : IsPairOf j o) : home hg j ∈ touch hg grp o := by
  rcases o with E | ⟨E, k⟩
  · exact absurd h (by simp [IsPairOf])
  · simp only [IsPairOf, Sum.elim_inr] at h
    subst h
    simp [touch]

/-- Some group is blocked iff some marked clause is not violated. -/
theorem FILE_blocked_iff (hg : 0 < g) (grp : Fin n → Fin g) (φ : Asg n) (Pm : Finset (Obj n ℓ)) :
    (∃ a, Blocked grp a (famOf hg grp φ Pm a)) ↔ ∃ o ∈ Pm, ¬ Viol φ (oCl o) := by
  unfold Blocked
  constructor
  · rintro ⟨a, o, ho, l, hl, h, heq⟩
    have ho' : o ∈ Pm.filter (fun o => a ∈ touch hg grp o) := ho
    exact ⟨o, (Finset.mem_filter.1 ho').1, fun hv => hv l hl heq⟩
  · rintro ⟨o, ho, hnv⟩
    unfold Viol at hnv
    push_neg at hnv
    obtain ⟨l, hl, heq⟩ := hnv
    refine ⟨grp l.1, o, ?_, l, hl, rfl, heq⟩
    exact Finset.mem_filter.2 ⟨ho, Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hl))⟩

theorem prod_W1_famOf (hg : 0 < g) (grp : Fin n → Fin g) (φ : Asg n) (Pm : Finset (Obj n ℓ)) :
    ∏ a, W1 hg grp a (famOf hg grp φ Pm a) =
      if ∀ o ∈ Pm, Viol φ (oCl o) then ∏ j : Fin ℓ, alphaC (Pm.filter (IsPairOf j)).card else 0 := by
  split_ifs with hall
  · have hnb : ∀ a, ¬ Blocked grp a (famOf hg grp φ Pm a) := by
      intro a hb
      obtain ⟨o, ho, hnv⟩ := (FILE_blocked_iff hg grp φ Pm).1 ⟨a, hb⟩
      exact hnv (hall o ho)
    have hfib : ∀ a, W1 hg grp a (famOf hg grp φ Pm a) =
        ∏ j ∈ univ.filter (fun j : Fin ℓ => home hg j = a), alphaC (Pm.filter (IsPairOf j)).card := by
      intro a
      unfold W1
      rw [if_neg (hnb a)]
      apply Finset.prod_congr rfl
      intro j hj
      have hja : home hg j = a := (Finset.mem_filter.1 hj).2
      have hset : (famOf hg grp φ Pm a).2.filter (IsPairOf j) = Pm.filter (IsPairOf j) := by
        show (Pm.filter fun o => a ∈ touch hg grp o).filter (IsPairOf j) = _
        rw [Finset.filter_filter]
        apply Finset.filter_congr
        intro o _
        constructor
        · intro h
          exact h.2
        · intro h
          exact ⟨by rw [← hja]; exact FILE_home_mem hg grp j o h, h⟩
      rw [hset]
    simp only [hfib]
    rw [Finset.prod_fiberwise univ (home hg) (fun j : Fin ℓ => alphaC (Pm.filter (IsPairOf j)).card)]
  · push_neg at hall
    obtain ⟨o, ho, hnv⟩ := hall
    obtain ⟨a, ha⟩ := (FILE_blocked_iff hg grp φ Pm).2 ⟨o, ho, hnv⟩
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    unfold W1
    rw [if_pos ha]

theorem prod_W0_famOf {R : Type} [CommRing R] (hg : 0 < g) (grp : Fin n → Fin g)
    (u : Fin n → Bool → R) (φ : Asg n) (Pm : Finset (Obj n ℓ))
    (hne : ∀ o ∈ Pm, (oCl o).Nonempty) :
    ∏ a, W0 hg grp u a (famOf hg grp φ Pm a) =
      (((-1 : ℤ) ^ nKind 0 Pm * ∏ a, W1 hg grp a (famOf hg grp φ Pm a) : ℤ) : R) *
        ∏ v, u v (φ v) := by
  have hset : ∀ a, (famOf hg grp φ Pm a).2.filter (fun o => kind o = 0 ∧ IsOwner hg grp o a) =
      Pm.filter (fun o => kind o = 0 ∧ IsOwner hg grp o a) := by
    intro a
    show (Pm.filter fun o => a ∈ touch hg grp o).filter _ = _
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro o _
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨by unfold IsOwner at h; exact h.2.1, h⟩
  have h1 : ∀ a, W0 hg grp u a (famOf hg grp φ Pm a) =
      (((-1 : ℤ) ^ (Pm.filter fun o => kind o = 0 ∧ IsOwner hg grp o a).card *
        W1 hg grp a (famOf hg grp φ Pm a) : ℤ) : R) * ∏ v : {v : Fin n // grp v = a}, u v (φ v.1) := by
    intro a
    unfold W0
    rw [hset a]
    rfl
  simp only [h1]
  rw [Finset.prod_mul_distrib, ← Int.cast_prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, FILE_sum_owner hg grp Pm hne,
    Fintype.prod_fiberwise grp (fun i => u i (φ i))]

end RingCSP.Steps
