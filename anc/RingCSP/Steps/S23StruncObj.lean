module

public import RingCSP.Steps.ProfDefs

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps

variable {n g ℓ : ℕ}

/-- The object of the pair `(E, j)`. -/
def S23_pj (j : Fin ℓ) (E : Clause n) : Obj n ℓ := Sum.inr (E, j)

theorem S23_pj_inj (j : Fin ℓ) : Function.Injective (S23_pj (n := n) (ℓ := ℓ) j) := by
  intro a b h
  simpa [S23_pj] using h

/-- The clauses `E` with `inl E` in `Pm`. -/
noncomputable def S23_P0 (Pm : Finset (Obj n ℓ)) : Finset (Clause n) :=
  Pm.preimage Sum.inl (fun _ _ _ _ h => Sum.inl_injective h)

/-- The clauses `E` with `(E, j)` in `Pm`. -/
noncomputable def S23_Pj (Pm : Finset (Obj n ℓ)) (j : Fin ℓ) : Finset (Clause n) :=
  Pm.preimage (S23_pj j) (fun _ _ _ _ h => S23_pj_inj j h)

theorem S23_mem_P0 (Pm : Finset (Obj n ℓ)) (E : Clause n) : E ∈ S23_P0 Pm ↔ Sum.inl E ∈ Pm := by
  unfold S23_P0
  exact Finset.mem_preimage

theorem S23_mem_Pj (Pm : Finset (Obj n ℓ)) (j : Fin ℓ) (E : Clause n) :
    E ∈ S23_Pj Pm j ↔ S23_pj j E ∈ Pm := by
  unfold S23_Pj
  exact Finset.mem_preimage

theorem S23_mem_pmOf (P0 : Finset (Clause n)) (P : Fin ℓ → Finset (Clause n)) (o : Obj n ℓ) :
    o ∈ pmOf P0 P ↔ (∃ E ∈ P0, Sum.inl E = o) ∨ ∃ j, ∃ E ∈ P j, S23_pj j E = o := by
  rcases o with E | ⟨E, j⟩ <;> simp [pmOf, S23_pj]

theorem S23_inl_mem (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n)) (E : Clause n) :
    Sum.inl E ∈ objs Φ D ↔ E ∈ Φ := by
  simp [objs]

theorem S23_pj_mem (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n)) (j : Fin ℓ)
    (E : Clause n) : S23_pj j E ∈ objs Φ D ↔ E ∈ D j := by
  simp [objs, S23_pj]

theorem S23_viol_mem (Φ : Finset (Clause n)) (φ : Asg n) (E : Clause n) :
    E ∈ violSet Φ φ ↔ E ∈ Φ ∧ Viol φ E := by
  simp [violSet]

theorem S23_pm_kind0 (P0 : Finset (Clause n)) (P : Fin ℓ → Finset (Clause n)) :
    nKind 0 (pmOf P0 P) = P0.card := by
  have h : (pmOf P0 P).filter (fun o => kind o = 0) = P0.image Sum.inl := by
    ext o
    rw [Finset.mem_filter, Finset.mem_image]
    rcases o with E | ⟨E, j⟩ <;> simp [pmOf, kind]
  unfold nKind
  rw [h, Finset.card_image_of_injective _ Sum.inl_injective]

theorem S23_pm_pair (P0 : Finset (Clause n)) (P : Fin ℓ → Finset (Clause n)) (j : Fin ℓ) :
    (pmOf P0 P).filter (IsPairOf j) = (P j).image (S23_pj j) := by
  ext o
  rw [Finset.mem_filter, Finset.mem_image]
  rcases o with E | ⟨E, k⟩
  · simp [pmOf, IsPairOf, S23_pj]
  · simp [pmOf, IsPairOf, S23_pj]
    aesop

theorem S23_pm_pair_card (P0 : Finset (Clause n)) (P : Fin ℓ → Finset (Clause n)) (j : Fin ℓ) :
    ((pmOf P0 P).filter (IsPairOf j)).card = (P j).card := by
  rw [S23_pm_pair, Finset.card_image_of_injective _ (S23_pj_inj j)]

theorem S23_nKind1_sum (Pm : Finset (Obj n ℓ)) :
    nKind 1 Pm = ∑ j : Fin ℓ, (Pm.filter (IsPairOf j)).card := by
  unfold nKind
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rcases o with E | ⟨E, k⟩
  · simp [kind, IsPairOf]
  · simp [kind, IsPairOf]

theorem S23_pm_nKind1 (P0 : Finset (Clause n)) (P : Fin ℓ → Finset (Clause n)) :
    nKind 1 (pmOf P0 P) = ∑ j : Fin ℓ, (P j).card := by
  rw [S23_nKind1_sum]
  simp only [S23_pm_pair_card]

theorem S23_nKind0_gen (Pm : Finset (Obj n ℓ)) : nKind 0 Pm = (S23_P0 Pm).card := by
  have h : Pm.filter (fun o => kind o = 0) = (S23_P0 Pm).image Sum.inl := by
    ext o
    rw [Finset.mem_filter, Finset.mem_image]
    rcases o with E | ⟨E, j⟩ <;> simp [kind, S23_mem_P0]
  unfold nKind
  rw [h, Finset.card_image_of_injective _ Sum.inl_injective]

theorem S23_card_Pj (Pm : Finset (Obj n ℓ)) (j : Fin ℓ) :
    (Pm.filter (IsPairOf j)).card = (S23_Pj Pm j).card := by
  have h : Pm.filter (IsPairOf j) = (S23_Pj Pm j).image (S23_pj j) := by
    ext o
    rw [Finset.mem_filter, Finset.mem_image]
    rcases o with E | ⟨E, k⟩
    · simp [IsPairOf, S23_mem_Pj, S23_pj]
    · simp [IsPairOf, S23_mem_Pj, S23_pj]
      aesop
  rw [h, Finset.card_image_of_injective _ (S23_pj_inj j)]

theorem S23_cast_comm {R : Type} [CommRing R] (a b : ℤ) (c : R) :
    (a : R) * c * (b : R) = ((a * b : ℤ) : R) * c := by
  push_cast
  ring

/-- Pairs `(P₀, P)` inside the violated objects correspond to the violated object sets. -/
theorem S23_bij (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n)) (hD : ∀ j, D j ⊆ Φ)
    (φ : Asg n) (c0 c1 : ℕ → Prop) [DecidablePred c0] [DecidablePred c1]
    (F : Finset (Obj n ℓ) → ℤ) :
    ∑ P0 ∈ (violSet Φ φ).powerset, ∑ P ∈ Fintype.piFinset (fun j => (D j ∩ violSet Φ φ).powerset),
        (if c0 P0.card ∧ c1 (∑ j, (P j).card) then F (pmOf P0 P) else 0)
      = ∑ Pm ∈ (objs Φ D).powerset.filter (fun Pm =>
          (∀ o ∈ Pm, Viol φ (oCl o)) ∧ c0 (nKind 0 Pm) ∧ c1 (nKind 1 Pm)), F Pm := by
  rw [← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => pmOf x.1 x.2)
    (fun Pm => (S23_P0 Pm, fun j => S23_Pj Pm j)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨P0, P⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
      Fintype.mem_piFinset] at hx
    obtain ⟨⟨hP0, hP⟩, hc0, hc1⟩ := hx
    simp only
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro o ho
      rw [S23_mem_pmOf] at ho
      rcases ho with ⟨E, hE, rfl⟩ | ⟨j, E, hE, rfl⟩
      · exact (S23_inl_mem Φ D E).2 (((S23_viol_mem Φ φ E).1 (hP0 hE)).1)
      · exact (S23_pj_mem Φ D j E).2 (Finset.mem_of_mem_inter_left (hP j hE))
    · intro o ho
      rw [S23_mem_pmOf] at ho
      rcases ho with ⟨E, hE, rfl⟩ | ⟨j, E, hE, rfl⟩
      · exact ((S23_viol_mem Φ φ E).1 (hP0 hE)).2
      · exact ((S23_viol_mem Φ φ E).1 (Finset.mem_of_mem_inter_right (hP j hE))).2
    · rw [S23_pm_kind0]
      exact hc0
    · rw [S23_pm_nKind1]
      exact hc1
  · intro Pm hPm
    rw [Finset.mem_filter, Finset.mem_powerset] at hPm
    obtain ⟨hsub, hviol, hc0, hc1⟩ := hPm
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
      Fintype.mem_piFinset]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro E hE
      rw [S23_mem_P0] at hE
      have hΦ : E ∈ Φ := (S23_inl_mem Φ D E).1 (hsub hE)
      exact (S23_viol_mem Φ φ E).2 ⟨hΦ, hviol _ hE⟩
    · intro j E hE
      rw [S23_mem_Pj] at hE
      have hDj : E ∈ D j := (S23_pj_mem Φ D j E).1 (hsub hE)
      exact Finset.mem_inter.2 ⟨hDj, (S23_viol_mem Φ φ E).2 ⟨hD j hDj, hviol _ hE⟩⟩
    · rw [← S23_nKind0_gen]
      exact hc0
    · have hsum : ∑ j, (S23_Pj Pm j).card = nKind 1 Pm := by
        rw [S23_nKind1_sum]
        simp only [S23_card_Pj]
      rw [hsum]
      exact hc1
  · rintro ⟨P0, P⟩ _
    show (S23_P0 (pmOf P0 P), fun j => S23_Pj (pmOf P0 P) j) = (P0, P)
    have h1 : S23_P0 (pmOf P0 P) = P0 := by
      ext E
      simp [S23_mem_P0, S23_mem_pmOf, S23_pj]
    have h2 : ∀ j, S23_Pj (pmOf P0 P) j = P j := by
      intro j
      ext E
      simp [S23_mem_Pj, S23_mem_pmOf, S23_pj]
    rw [h1]
    congr 1
    funext j
    exact h2 j
  · intro Pm _
    show pmOf (S23_P0 Pm) (fun j => S23_Pj Pm j) = Pm
    ext o
    rcases o with E | ⟨E, j⟩
    · simp [S23_mem_pmOf, S23_mem_P0, S23_pj]
    · simp [S23_mem_pmOf, S23_mem_Pj, S23_pj]
  · intro x _
    rfl

open Classical in
theorem strunc_f0_eq {R : Type} [CommRing R] (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n))
    (nb ρ : ℕ) (u : Fin n → Bool → R) (hD : ∀ j, D j ⊆ Φ) :
    Strunc Φ D (f0 Φ nb u) ρ =
      ∑ φ : Asg n, ∑ Pm ∈ (objs Φ D).powerset.filter (fun Pm =>
          (∀ o ∈ Pm, Viol φ (oCl o)) ∧ nKind 0 Pm ≤ nb ∧ nKind 1 Pm ≤ ρ),
        (((-1 : ℤ) ^ nKind 0 Pm * ∏ j : Fin ℓ, alphaC (Pm.filter (IsPairOf j)).card : ℤ) : R) *
          ∏ v, u v (φ v) := by
  unfold Strunc
  apply Finset.sum_congr rfl
  intro φ _
  have key : (∑ P0 ∈ (violSet Φ φ).powerset, if P0.card ≤ nb then ((-1 : ℤ) ^ P0.card) else 0) *
      (∑ P ∈ Fintype.piFinset (fun j => (D j ∩ violSet Φ φ).powerset),
        if ∑ j, (P j).card ≤ ρ then ∏ j, alphaC (P j).card else 0)
      = ∑ Pm ∈ (objs Φ D).powerset.filter (fun Pm =>
          (∀ o ∈ Pm, Viol φ (oCl o)) ∧ nKind 0 Pm ≤ nb ∧ nKind 1 Pm ≤ ρ),
        (-1 : ℤ) ^ nKind 0 Pm * ∏ j : Fin ℓ, alphaC (Pm.filter (IsPairOf j)).card := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Eq.trans ?_ (S23_bij Φ D hD φ (fun k => k ≤ nb) (fun k => k ≤ ρ)
      (fun Pm => (-1 : ℤ) ^ nKind 0 Pm * ∏ j : Fin ℓ, alphaC (Pm.filter (IsPairOf j)).card))
    apply Finset.sum_congr rfl
    intro P0 _
    apply Finset.sum_congr rfl
    intro P _
    simp only [S23_pm_kind0, S23_pm_pair_card]
    by_cases h0 : P0.card ≤ nb <;> by_cases h1 : ∑ j, (P j).card ≤ ρ <;> simp [h0, h1]
  have hR : (∑ P ∈ Fintype.piFinset (fun j => (D j ∩ violSet Φ φ).powerset),
        if ∑ j, (P j).card ≤ ρ then ((∏ j, alphaC (P j).card : ℤ) : R) else 0)
      = ((∑ P ∈ Fintype.piFinset (fun j => (D j ∩ violSet Φ φ).powerset),
        if ∑ j, (P j).card ≤ ρ then ∏ j, alphaC (P j).card else 0 : ℤ) : R) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs <;> simp
  unfold f0 psi0
  rw [hR, S23_cast_comm, key, Int.cast_sum, Finset.sum_mul]

open Classical in
theorem strunc_psi1_eq (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n)) (nb ρ : ℕ)
    (hD : ∀ j, D j ⊆ Φ) :
    Strunc Φ D (fun φ => psi1 Φ nb φ) ρ =
      ∑ φ : Asg n, ∑ Pm ∈ (objs Φ D).powerset.filter (fun Pm =>
          (∀ o ∈ Pm, Viol φ (oCl o)) ∧ nKind 0 Pm = nb + 1 ∧ nKind 1 Pm ≤ ρ),
        ∏ j : Fin ℓ, alphaC (Pm.filter (IsPairOf j)).card := by
  unfold Strunc
  simp only [Int.cast_id]
  apply Finset.sum_congr rfl
  intro φ _
  have hpsi1 : psi1 Φ nb φ = ∑ P0 ∈ (violSet Φ φ).powerset, if P0.card = nb + 1 then (1 : ℤ) else 0 := by
    unfold psi1
    rw [← Finset.card_powersetCard, Finset.powersetCard_eq_filter, Finset.card_filter]
    push_cast
    rfl
  have key : psi1 Φ nb φ * (∑ P ∈ Fintype.piFinset (fun j => (D j ∩ violSet Φ φ).powerset),
        if ∑ j, (P j).card ≤ ρ then ∏ j, alphaC (P j).card else 0)
      = ∑ Pm ∈ (objs Φ D).powerset.filter (fun Pm =>
          (∀ o ∈ Pm, Viol φ (oCl o)) ∧ nKind 0 Pm = nb + 1 ∧ nKind 1 Pm ≤ ρ),
        ∏ j : Fin ℓ, alphaC (Pm.filter (IsPairOf j)).card := by
    rw [hpsi1]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Eq.trans ?_ (S23_bij Φ D hD φ (fun k => k = nb + 1) (fun k => k ≤ ρ)
      (fun Pm => ∏ j : Fin ℓ, alphaC (Pm.filter (IsPairOf j)).card))
    apply Finset.sum_congr rfl
    intro P0 _
    apply Finset.sum_congr rfl
    intro P _
    simp only [S23_pm_pair_card]
    by_cases h0 : P0.card = nb + 1 <;> by_cases h1 : ∑ j, (P j).card ≤ ρ <;> simp [h0, h1]
  exact key

end RingCSP.Steps
