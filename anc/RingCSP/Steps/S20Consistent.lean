module

public import RingCSP.Steps.ProfDefs

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps

variable {n g ℓ : ℕ}

private theorem S20_chain {α : Type*} [LT α] (P : α → Prop) :
    ∀ L : List α, L.Pairwise (· < ·) →
      (∀ p ∈ L.zip L.tail, p.1 < p.2 → (P p.1 ↔ P p.2)) → ∀ x ∈ L, ∀ y ∈ L, (P x ↔ P y)
  | [], _, _, x, hx, _, _ => by simp at hx
  | [a], _, _, x, hx, y, hy => by
      simp only [List.mem_singleton] at hx hy; subst hx; subst hy; rfl
  | a :: b :: L, hs, h, x, hx, y, hy => by
      have hs' : (b :: L).Pairwise (· < ·) := (List.pairwise_cons.1 hs).2
      have hab' : a < b := (List.pairwise_cons.1 hs).1 b (by simp)
      have ih := S20_chain P (b :: L) hs' (fun p hp hlt => h p (by
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]; right; exact hp) hlt)
      have hab : P a ↔ P b := h (a, b) (by simp) hab'
      have key : ∀ z ∈ a :: b :: L, (P z ↔ P b) := by
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hab
        · exact ih z hz b (by simp)
      exact (key x hx).trans (key y hy).symm

private theorem S20_mem_tests (hg : 0 < g) (grp : Fin n → Fin g) {o : Obj n ℓ}
    {p : Fin g × Fin g} (hp : p ∈ tests hg grp o) :
    p.1 ∈ touch hg grp o ∧ p.2 ∈ touch hg grp o := by
  unfold tests at hp
  rw [List.mem_toFinset] at hp
  have h1 := List.of_mem_zip hp
  exact ⟨(Finset.mem_sort _).1 h1.1, (Finset.mem_sort _).1 (List.mem_of_mem_tail h1.2)⟩

private theorem S20_ord_symm {a b : Fin g} (hab : a ≠ b) : ord a b = ord b a := by
  unfold ord
  rcases lt_or_gt_of_ne hab with h | h
  · simp [h, not_lt_of_gt h]
  · simp [h, not_lt_of_gt h]

private theorem S20_ord_tests (hg : 0 < g) (grp : Fin n → Fin g) {o : Obj n ℓ}
    {a b : Fin g} (hp : ord a b ∈ tests hg grp o) :
    a ∈ touch hg grp o ∧ b ∈ touch hg grp o := by
  have h := S20_mem_tests hg grp hp
  unfold ord at h
  split_ifs at h
  · exact h
  · exact ⟨h.2, h.1⟩

private theorem S20_kind_lt (o : Obj n ℓ) : kind o < 2 := by
  cases o <;> simp [kind]

private theorem S20_touch_ne (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n))
    (D : Fin ℓ → Finset (Clause n)) (hne : ∀ E ∈ Φ, E.Nonempty) {o : Obj n ℓ}
    (ho : o ∈ objs Φ D) : (touch hg grp o).Nonempty := by
  unfold objs at ho
  rcases Finset.mem_union.1 ho with h | h
  · obtain ⟨E, hE, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨l, hl⟩ := hne E hE
    refine ⟨grp l.1, ?_⟩
    simp only [touch, oCl, Sum.elim_inl, id]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ hl))
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 h
    obtain ⟨E, -, rfl⟩ := Finset.mem_image.1 hj
    exact ⟨home hg j, Finset.mem_union_right _ (by simp)⟩

theorem famOf_mem (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n))
    (D : Fin ℓ → Finset (Clause n)) (φ : Asg n) (Pm : Finset (Obj n ℓ)) (hPm : Pm ⊆ objs Φ D) :
    famOf hg grp φ Pm ∈ Fintype.piFinset (settings hg grp Φ D) := by
  rw [Fintype.mem_piFinset]
  intro a
  simp only [famOf, settings, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_powerset]
  intro o ho
  simp only [Finset.mem_filter] at ho
  simp only [objsAt, Finset.mem_filter]
  exact ⟨hPm ho.1, ho.2⟩

theorem famOf_consistent (hg : 0 < g) (grp : Fin n → Fin g) (φ : Asg n) (Pm : Finset (Obj n ℓ)) :
    Consistent hg grp (famOf hg grp φ Pm) := by
  intro a b hab κ _
  ext o
  simp only [TestSet, famOf, Finset.mem_filter, S20_ord_symm hab]
  constructor
  · rintro ⟨⟨h1, _⟩, h3, h4⟩
    exact ⟨⟨h1, (S20_ord_tests hg grp h4).1⟩, h3, h4⟩
  · rintro ⟨⟨h1, _⟩, h3, h4⟩
    exact ⟨⟨h1, (S20_ord_tests hg grp h4).2⟩, h3, h4⟩

theorem consistent_exists (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n))
    (D : Fin ℓ → Finset (Clause n)) (fam : Fam grp ℓ)
    (hfam : fam ∈ Fintype.piFinset (settings hg grp Φ D)) (hc : Consistent hg grp fam) :
    ∃ φ Pm, Pm ⊆ objs Φ D ∧ fam = famOf hg grp φ Pm := by
  rw [Fintype.mem_piFinset] at hfam
  have hsub : ∀ a, (fam a).2 ⊆ objsAt hg grp Φ D a := fun a => by
    have := hfam a
    simp only [settings, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_powerset] at this
    exact this
  -- the key claim: marks move along touched groups
  have key : ∀ o a b, o ∈ (fam a).2 → b ∈ touch hg grp o → o ∈ (fam b).2 := by
    intro o a b hoa hb
    have ha : a ∈ touch hg grp o := (Finset.mem_filter.1 (hsub a hoa)).2
    have hch := S20_chain (fun x => o ∈ (fam x).2) ((touch hg grp o).sort (· ≤ ·))
      (Finset.sortedLT_sort _).pairwise (fun p hp hlt => by
        have hpt : p ∈ tests hg grp o := by
          unfold tests; exact List.mem_toFinset.2 hp
        have hc := hc p.1 p.2 (ne_of_lt hlt) (kind o) (S20_kind_lt o)
        have hord : ord p.1 p.2 = p := by simp [ord, hlt]
        have e := congrArg (o ∈ ·) hc
        simp only [TestSet, Finset.mem_filter, ← S20_ord_symm (ne_of_lt hlt), hord,
          hpt, and_true, eq_iff_iff] at e
        exact e)
    exact (hch a ((Finset.mem_sort _).2 ha) b ((Finset.mem_sort _).2 hb)).1 hoa
  refine ⟨fun v => (fam (grp v)).1 ⟨v, rfl⟩, univ.biUnion fun a => (fam a).2, ?_, ?_⟩
  · intro o ho
    obtain ⟨a, -, hoa⟩ := Finset.mem_biUnion.1 ho
    exact (Finset.mem_filter.1 (hsub a hoa)).1
  · funext a
    refine Prod.ext ?_ ?_
    · funext v
      obtain ⟨v, rfl⟩ := v
      rfl
    · ext o
      simp only [famOf, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hoa
        exact ⟨⟨a, hoa⟩, (Finset.mem_filter.1 (hsub a hoa)).2⟩
      · rintro ⟨⟨b, hob⟩, ha⟩
        exact key o b a hob ha

theorem famOf_inj (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n))
    (D : Fin ℓ → Finset (Clause n)) (hne : ∀ E ∈ Φ, E.Nonempty) (φ φ' : Asg n)
    (Pm Pm' : Finset (Obj n ℓ)) (hPm : Pm ⊆ objs Φ D) (hPm' : Pm' ⊆ objs Φ D)
    (h : famOf hg grp φ Pm = famOf hg grp φ' Pm') : φ = φ' ∧ Pm = Pm' := by
  refine ⟨?_, ?_⟩
  · funext v
    have := congrArg (fun F => (F (grp v)).1 ⟨v, rfl⟩) h
    simpa [famOf] using this
  · have side : ∀ (φ φ' : Asg n) (Pm Pm' : Finset (Obj n ℓ)), Pm ⊆ objs Φ D →
        famOf hg grp φ Pm = famOf hg grp φ' Pm' → Pm ⊆ Pm' := by
      intro φ φ' Pm Pm' hPm h o ho
      obtain ⟨a, ha⟩ := S20_touch_ne hg grp Φ D hne (hPm ho)
      have := congrArg (fun F => o ∈ (F a).2) h
      simp only [famOf, Finset.mem_filter, ho, ha, and_true, true_iff, eq_iff_iff] at this
      exact this
    exact Finset.Subset.antisymm (side φ φ' Pm Pm' hPm h) (side φ' φ Pm' Pm hPm' h.symm)

end RingCSP.Steps
