module

public import RingCSP.Cont.SCDefs

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpecCont RingCSP.Cont

private theorem sub_m (I : SCInst) (C : Finset ℕ) : (subInst I C).m = C.card := by
  unfold SCInst.m
  simp [subInst]

private theorem sub_lt (I : SCInst) (C : Finset ℕ) {j : ℕ} (hj : j < (subInst I C).m) :
    j < (C.sort (· ≤ ·)).length := by
  rw [Finset.length_sort]
  have := sub_m I C
  omega

private theorem sub_mem (I : SCInst) (C : Finset ℕ) {j : ℕ} (hj : j < (subInst I C).m) :
    (C.sort (· ≤ ·)).getD j 0 ∈ C := by
  have hl := sub_lt I C hj
  rw [List.getD_eq_getElem _ _ hl]
  exact (Finset.mem_sort _).mp (List.getElem_mem hl)

private theorem sub_setOf (I : SCInst) (C : Finset ℕ) {j : ℕ} (hj : j < (subInst I C).m) :
    (subInst I C).setOf j = I.setOf ((C.sort (· ≤ ·)).getD j 0) := by
  have hl := sub_lt I C hj
  unfold SCInst.setOf
  simp only [subInst]
  have hl' : j < ((C.sort (· ≤ ·)).map fun i => I.sets.getD i []).length := by simpa using hl
  rw [List.getD_eq_getElem _ _ hl', List.getD_eq_getElem _ _ hl, List.getElem_map]

private theorem sub_wtOf (I : SCInst) (C : Finset ℕ) {j : ℕ} (hj : j < (subInst I C).m) :
    (subInst I C).wtOf j = I.wtOf ((C.sort (· ≤ ·)).getD j 0) := by
  have hl := sub_lt I C hj
  have hl' : j < ((C.sort (· ≤ ·)).map I.wtOf).length := by simpa using hl
  rw [show (subInst I C).wtOf j = ((C.sort (· ≤ ·)).map I.wtOf).getD j 0 from rfl,
    List.getD_eq_getElem _ _ hl', List.getElem_map, List.getD_eq_getElem _ _ hl]

private theorem sub_inj (I : SCInst) (C : Finset ℕ) {j₁ j₂ : ℕ} (h₁ : j₁ < (C.sort (· ≤ ·)).length)
    (h₂ : j₂ < (C.sort (· ≤ ·)).length)
    (he : (C.sort (· ≤ ·)).getD j₁ 0 = (C.sort (· ≤ ·)).getD j₂ 0) : j₁ = j₂ := by
  rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at he
  exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp he

private theorem sub_idx (I : SCInst) (C : Finset ℕ) {i : ℕ} (hi : i ∈ C) :
    (C.sort (· ≤ ·)).getD ((C.sort (· ≤ ·)).idxOf i) 0 = i := by
  have hm : i ∈ C.sort (· ≤ ·) := (Finset.mem_sort _).mpr hi
  have hl : (C.sort (· ≤ ·)).idxOf i < (C.sort (· ≤ ·)).length := List.idxOf_lt_length_of_mem hm
  rw [List.getD_eq_getElem _ _ hl]
  exact List.getElem_idxOf hl

private theorem sub_idx_lt (I : SCInst) (C : Finset ℕ) {i : ℕ} (hi : i ∈ C) :
    (C.sort (· ≤ ·)).idxOf i < C.card := by
  rw [← Finset.length_sort (· ≤ ·)]
  exact List.idxOf_lt_length_of_mem ((Finset.mem_sort _).mpr hi)

private theorem getD_sets_mem (I : SCInst) {i : ℕ} (hi : i < I.m) :
    I.sets.getD i [] ∈ I.sets := by
  have hi' : i < I.sets.length := hi
  rw [List.getD_eq_getElem _ _ hi']
  exact List.getElem_mem hi'

private theorem getD_wt_mem (I : SCInst) (hwf : I.WellFormed) {i : ℕ} (hi : i < I.m) :
    I.wtOf i ∈ I.wt := by
  have hi' : i < I.wt.length := by rw [hwf.1]; exact hi
  unfold SCInst.wtOf
  rw [List.getD_eq_getElem _ _ hi']
  exact List.getElem_mem hi'

/-- Transfer of optima along a map `φ` that carries the feasible set onto the feasible set
and preserves the objective. -/
private theorem isOptMin_transfer {α β : Type} (o : Option ℕ) (P : α → Prop) (f : α → ℕ)
    (Q : β → Prop) (g : β → ℕ) (φ : α → β)
    (h1 : ∀ x, P x → Q (φ x) ∧ g (φ x) = f x) (h2 : ∀ y, Q y → ∃ x, P x ∧ φ x = y) :
    IsOptMin o P f ↔ IsOptMin o Q g := by
  constructor
  · rintro ⟨hn, hs⟩
    refine ⟨⟨fun ho y hy => ?_, fun hy => ?_⟩, fun w hw => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := h2 y hy
      exact hn.mp ho x hx
    · apply hn.mpr
      intro x hx
      exact hy _ (h1 x hx).1
    · obtain ⟨⟨x, hx, hfx⟩, hmin⟩ := hs w hw
      refine ⟨⟨φ x, (h1 x hx).1, ?_⟩, fun y hy => ?_⟩
      · rw [(h1 x hx).2]
        exact hfx
      · obtain ⟨x', hx', rfl⟩ := h2 y hy
        rw [(h1 x' hx').2]
        exact hmin x' hx'
  · rintro ⟨hn, hs⟩
    refine ⟨⟨fun ho x hx => hn.mp ho _ (h1 x hx).1, fun hall => ?_⟩, fun w hw => ?_⟩
    · apply hn.mpr
      intro y hy
      obtain ⟨x, hx, _⟩ := h2 y hy
      exact hall x hx
    · obtain ⟨⟨y, hy, hgy⟩, hmin⟩ := hs w hw
      obtain ⟨x, hx, rfl⟩ := h2 y hy
      refine ⟨⟨x, hx, ?_⟩, fun x' hx' => ?_⟩
      · rw [← (h1 x hx).2]
        exact hgy
      · rw [← (h1 x' hx').2]
        exact hmin _ (h1 x' hx').1

theorem subInst_wf (I : SCInst) (hwf : I.WellFormed) (C : Finset ℕ) (hC : C ⊆ range I.m)
    (k : ℕ) (hk : ∀ i < I.m, (I.setOf i).card ≤ k) :
    (subInst I C).WellFormed ∧ (subInst I C).n = I.n ∧ (subInst I C).W = I.W ∧
      (subInst I C).m = C.card ∧ ∀ i < (subInst I C).m, ((subInst I C).setOf i).card ≤ k := by
  have hm := sub_m I C
  refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl, hm, fun j hj => ?_⟩
  · simp [subInst]
  · intro F hF u hu
    simp only [subInst, List.mem_map] at hF
    obtain ⟨i, hi, rfl⟩ := hF
    have hiC : i < I.m := Finset.mem_range.mp (hC ((Finset.mem_sort _).mp hi))
    exact hwf.2.1 _ (getD_sets_mem I hiC) u hu
  · intro w hw
    simp only [subInst, List.mem_map] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    have hiC : i < I.m := Finset.mem_range.mp (hC ((Finset.mem_sort _).mp hi))
    exact hwf.2.2 _ (getD_wt_mem I hwf hiC)
  · rw [sub_setOf I C hj]
    exact hk _ (Finset.mem_range.mp (hC (sub_mem I C hj)))

theorem subInst_opt_iff (I : SCInst) (C : Finset ℕ) (hC : C ⊆ range I.m) (o : Option ℕ) :
    IsOptMin o (subInst I C).IsCover (subInst I C).weight ↔
      IsOptMin o (fun S => S ⊆ C ∧ I.IsCover S) I.weight := by
  refine isOptMin_transfer o _ _ _ _ (fun S => S.image (fun j => (C.sort (· ≤ ·)).getD j 0))
    ?_ ?_
  · intro S hS
    obtain ⟨hSm, hSU⟩ := hS
    have hsub : S.image (fun j => (C.sort (· ≤ ·)).getD j 0) ⊆ C := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact sub_mem I C (hSm j hj)
    have hbu : (S.image (fun j => (C.sort (· ≤ ·)).getD j 0)).biUnion I.setOf =
        S.biUnion (subInst I C).setOf := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨i, ⟨j, hj, rfl⟩, hx⟩
        exact ⟨j, hj, by rw [sub_setOf I C (hSm j hj)]; exact hx⟩
      · rintro ⟨j, hj, hx⟩
        exact ⟨_, ⟨j, hj, rfl⟩, by rw [sub_setOf I C (hSm j hj)] at hx; exact hx⟩
    refine ⟨⟨hsub, ⟨fun i hi => Finset.mem_range.mp (hC (hsub hi)), ?_⟩⟩, ?_⟩
    · rw [hbu]; exact hSU
    · have hinj : Set.InjOn (fun j => (C.sort (· ≤ ·)).getD j 0) (S : Set ℕ) := by
        intro j1 hj1 j2 hj2 he
        exact sub_inj I C (sub_lt I C (hSm j1 hj1)) (sub_lt I C (hSm j2 hj2)) he
      show I.weight _ = (subInst I C).weight S
      unfold SCInst.weight
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro j hj
      rw [sub_wtOf I C (hSm j hj)]
  · intro T hT
    obtain ⟨hTC, hTc⟩ := hT
    have hlt : ∀ i ∈ T, (C.sort (· ≤ ·)).idxOf i < (subInst I C).m := fun i hi => by
      rw [sub_m]; exact sub_idx_lt I C (hTC hi)
    refine ⟨T.image (fun i => (C.sort (· ≤ ·)).idxOf i), ⟨?_, ?_⟩, ?_⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact hlt i hi
    · have hbu : (T.image (fun i => (C.sort (· ≤ ·)).idxOf i)).biUnion (subInst I C).setOf =
          T.biUnion I.setOf := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨j, ⟨i, hi, rfl⟩, hx⟩
          rw [sub_setOf I C (hlt i hi), sub_idx I C (hTC hi)] at hx
          exact ⟨i, hi, hx⟩
        · rintro ⟨i, hi, hx⟩
          refine ⟨_, ⟨i, hi, rfl⟩, ?_⟩
          rw [sub_setOf I C (hlt i hi), sub_idx I C (hTC hi)]
          exact hx
      rw [hbu]
      exact hTc.2
    · ext i
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨j, ⟨i', hi', rfl⟩, rfl⟩
        rw [sub_idx I C (hTC hi')]
        exact hi'
      · intro hi
        exact ⟨_, ⟨i, hi, rfl⟩, sub_idx I C (hTC hi)⟩

end RingCSP.Cont.SC
