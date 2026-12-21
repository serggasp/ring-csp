module

public import RingCSP.Steps.ProfDefs

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps

variable {n g ℓ : ℕ}

theorem S27_kind0_eq (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n)) :
    (objs Φ D).filter (fun o => kind o = 0) = Φ.image Sum.inl := by
  ext o
  rw [Finset.mem_filter]
  rcases o with E | ⟨E, j⟩ <;>
    simp [objs, kind, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]

theorem S27_kind1_eq (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n)) :
    (objs Φ D).filter (fun o => kind o = 1) =
      univ.biUnion (fun j => (D j).image fun E => (Sum.inr (E, j) : Obj n ℓ)) := by
  ext o
  rw [Finset.mem_filter]
  rcases o with E | ⟨E, j⟩ <;>
    simp [objs, kind, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]

theorem S27_inr_inj (j : Fin ℓ) : Function.Injective (fun E : Clause n => (Sum.inr (E, j) : Obj n ℓ)) := by
  intro a b h
  simpa using h

theorem S27_disj (D : Fin ℓ → Finset (Clause n)) :
    Set.PairwiseDisjoint (↑(univ : Finset (Fin ℓ)) : Set (Fin ℓ))
      (fun j => (D j).image fun E => (Sum.inr (E, j) : Obj n ℓ)) := by
  intro j _ j' _ hjj
  show Disjoint _ _
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [mem_image] at hx hx'
  obtain ⟨E, _, rfl⟩ := hx
  obtain ⟨E', _, h⟩ := hx'
  simp only [Sum.inr.injEq, Prod.mk.injEq] at h
  exact hjj h.2.symm

theorem card_objs_kind0 (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n)) :
    ((objs Φ D).filter fun o => kind o = 0).card = Φ.card := by
  rw [S27_kind0_eq, card_image_of_injective _ Sum.inl_injective]

theorem card_objs_kind1 (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n)) :
    ((objs Φ D).filter fun o => kind o = 1).card = ∑ j, (D j).card := by
  rw [S27_kind1_eq, card_biUnion (S27_disj D)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [card_image_of_injective _ (S27_inr_inj j)]

theorem S27_touch_card (hg : 0 < g) (grp : Fin n → Fin g) (k : ℕ) (o : Obj n ℓ)
    (hE : ClauseOK k (oCl o)) : (touch hg grp o).card ≤ k + kind o := by
  unfold touch
  have h1 : ((cvars (oCl o)).image grp).card ≤ k := by
    calc ((cvars (oCl o)).image grp).card ≤ (cvars (oCl o)).card := card_image_le
      _ = (oCl o).card := hE.2.1
      _ ≤ k := hE.2.2
  have h2 : (Sum.elim (fun _ => (∅ : Finset (Fin g))) (fun p => {home hg p.2}) o).card ≤ kind o := by
    rcases o with E | ⟨E, j⟩ <;> simp [kind]
  have h3 := card_union_le ((cvars (oCl o)).image grp)
    (Sum.elim (fun _ => (∅ : Finset (Fin g))) (fun p => {home hg p.2}) o)
  omega

theorem S27_tests_card (hg : 0 < g) (grp : Fin n → Fin g) (o : Obj n ℓ) :
    (tests hg grp o).card ≤ (touch hg grp o).card - 1 := by
  unfold tests
  simp only
  calc _ ≤ (((touch hg grp o).sort (· ≤ ·)).zip ((touch hg grp o).sort (· ≤ ·)).tail).length :=
        List.toFinset_card_le _
    _ ≤ (touch hg grp o).card - 1 := by
        simp only [List.length_zip, List.length_tail, Finset.length_sort]
        omega

theorem card_tests_le (k : ℕ) (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n))
    (D : Fin ℓ → Finset (Clause n)) (hk : ∀ E ∈ Φ, ClauseOK k E) (hD : ∀ j, D j ⊆ Φ)
    (o : Obj n ℓ) (ho : o ∈ objs Φ D) : (tests hg grp o).card ≤ k - 1 + kind o := by
  have hE : ClauseOK k (oCl o) := by
    simp only [objs, mem_union, mem_image, mem_biUnion, mem_univ, true_and] at ho
    rcases ho with ⟨E, hE', rfl⟩ | ⟨j, E, hEj, rfl⟩
    · exact hk E hE'
    · exact hk E (hD j hEj)
  have h1 := S27_tests_card hg grp o
  have h2 := S27_touch_card hg grp k o hE
  omega

theorem sum_testObjs_le (k : ℕ) (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n))
    (D : Fin ℓ → Finset (Clause n)) (hk : ∀ E ∈ Φ, ClauseOK k E) (hD : ∀ j, D j ⊆ Φ) (κ : ℕ) :
    ∑ p ∈ univ.filter (fun p : Fin g × Fin g => p.1 < p.2), (testObjs hg grp Φ D p κ).card ≤
      (k - 1 + κ) * ((objs Φ D).filter fun o => kind o = κ).card := by
  unfold testObjs
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun o ho => ?_
  by_cases hκ : kind o = κ
  · have hb := card_tests_le k hg grp Φ D hk hD o ho
    rw [hκ] at hb
    simp only [hκ, true_and, ite_true, mul_one]
    rw [← Finset.card_filter]
    exact le_trans (Finset.card_le_card fun p hp => (Finset.mem_filter.1 hp).2) hb
  · simp [hκ]

end RingCSP.Steps
