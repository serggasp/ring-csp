module

public import RingCSP.Steps.ProfDefs

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps

variable {n g ℓ : ℕ}

private lemma S21_ord_symm (a b : Fin g) (h : a ≠ b) : ord a b = ord b a := by
  unfold ord
  rcases lt_trichotomy a b with h1 | h1 | h1
  · simp [h1, not_lt.mpr h1.le]
  · exact absurd h1 h
  · simp [h1, not_lt.mpr h1.le]

private lemma S21_ord_lt (a b : Fin g) (h : a < b) : ord a b = (a, b) := by
  simp [ord, h]

private lemma S21_mem_touch_of_tests (hg : 0 < g) (grp : Fin n → Fin g) {o : Obj n ℓ}
    {p : Fin g × Fin g} (h : p ∈ tests hg grp o) :
    p.1 ∈ touch hg grp o ∧ p.2 ∈ touch hg grp o := by
  unfold tests at h
  simp only [List.mem_toFinset] at h
  obtain ⟨h1, h2⟩ := List.of_mem_zip h
  exact ⟨(Finset.mem_sort _).1 h1, (Finset.mem_sort _).1 (List.mem_of_mem_tail h2)⟩

private lemma S21_mem_touch_of_ord (hg : 0 < g) (grp : Fin n → Fin g) {o : Obj n ℓ}
    {a b : Fin g} (h : ord a b ∈ tests hg grp o) : a ∈ touch hg grp o := by
  have := S21_mem_touch_of_tests hg grp h
  unfold ord at this
  split_ifs at this
  · exact this.1
  · exact this.2

private lemma S21_card_tests (hg : 0 < g) (grp : Fin n → Fin g) (o : Obj n ℓ) :
    (tests hg grp o).card ≤ (touch hg grp o).card - 1 := by
  unfold tests
  refine (List.toFinset_card_le _).trans ?_
  simp [List.length_zip, List.length_tail, Finset.length_sort]

private lemma S21_card_touch (hg : 0 < g) (grp : Fin n → Fin g) (o : Obj n ℓ) :
    (touch hg grp o).card ≤ (oCl o).card + kind o := by
  unfold touch
  refine (card_union_le _ _).trans ?_
  have h1 : ((cvars (oCl o)).image grp).card ≤ (oCl o).card :=
    card_image_le.trans card_image_le
  cases o with
  | inl E => simpa [kind] using h1
  | inr p => simp only [Sum.elim_inr, card_singleton, kind]; simp only [oCl] at h1 ⊢; omega

private lemma S21_obj_ok {k : ℕ} {Φ : Finset (Clause n)} {D : Fin ℓ → Finset (Clause n)}
    (hk : ∀ E ∈ Φ, ClauseOK k E) (hD : ∀ j, D j ⊆ Φ) {o : Obj n ℓ} (ho : o ∈ objs Φ D) :
    ClauseOK k (oCl o) := by
  unfold objs at ho
  simp only [mem_union, mem_image, mem_biUnion, mem_univ, true_and] at ho
  rcases ho with ⟨E, hE, rfl⟩ | ⟨j, E, hE, rfl⟩
  · exact hk E hE
  · exact hk E (hD j hE)

private lemma S21_touch_nonempty (hg : 0 < g) (grp : Fin n → Fin g) {k : ℕ} {o : Obj n ℓ}
    (h : ClauseOK k (oCl o)) : (touch hg grp o).Nonempty := by
  unfold touch
  exact (h.1.image _ |>.image _).mono subset_union_left

private lemma S21_owner_card (hg : 0 < g) (grp : Fin n → Fin g) {o : Obj n ℓ}
    (h : (touch hg grp o).Nonempty) : (univ.filter fun a => IsOwner hg grp o a).card = 1 := by
  rw [card_eq_one]
  refine ⟨(touch hg grp o).min' h, ?_⟩
  rw [Finset.ext_iff]
  intro a
  rw [mem_filter, mem_singleton]
  simp only [mem_univ, true_and, IsOwner]
  constructor
  · rintro ⟨ha, hle⟩
    exact le_antisymm (hle _ (min'_mem _ _)) (min'_le _ _ ha)
  · rintro rfl
    exact ⟨min'_mem _ _, fun b hb => min'_le _ _ hb⟩

private lemma S21_sum_owner (hg : 0 < g) (grp : Fin n → Fin g) (Pm : Finset (Obj n ℓ))
    (hne : ∀ o ∈ Pm, (touch hg grp o).Nonempty) (κ : ℕ) :
    ∑ a, (Pm.filter fun o => kind o = κ ∧ IsOwner hg grp o a).card = nKind κ Pm := by
  unfold nKind
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun o ho => ?_
  by_cases hκ : kind o = κ
  · simp only [hκ, true_and, ite_true]
    rw [← sum_filter, ← card_eq_sum_ones, S21_owner_card hg grp (hne o ho)]
  · simp [hκ]

private lemma S21_fam_own (hg : 0 < g) (grp : Fin n → Fin g) (φ : Asg n) (Pm : Finset (Obj n ℓ))
    (a : Fin g) (κ : ℕ) :
    ((famOf hg grp φ Pm a).2.filter fun o => kind o = κ ∧ IsOwner hg grp o a) =
      Pm.filter fun o => kind o = κ ∧ IsOwner hg grp o a := by
  unfold famOf
  rw [filter_filter]
  exact filter_congr fun o _ => ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

private lemma S21_fam_test (hg : 0 < g) (grp : Fin n → Fin g) (φ : Asg n)
    (Pm : Finset (Obj n ℓ)) (a b : Fin g) (κ : ℕ) :
    ((famOf hg grp φ Pm a).2.filter fun o => kind o = κ ∧ ord a b ∈ tests hg grp o) =
      Pm.filter fun o => kind o = κ ∧ ord a b ∈ tests hg grp o := by
  unfold famOf
  rw [filter_filter]
  exact filter_congr fun o _ => ⟨fun h => h.2, fun h => ⟨S21_mem_touch_of_ord hg grp h.2, h⟩⟩

theorem profile_exists (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n))
    (D : Fin ℓ → Finset (Clause n)) (φ : Asg n) (Pm : Finset (Obj n ℓ)) (hPm : Pm ⊆ objs Φ D) :
    ∃ μ : Prof g (Mbound Φ D), ProfSym μ ∧ ∀ a, Belongs hg grp μ a (famOf hg grp φ Pm a) := by
  classical
  have hM : Pm.card ≤ Mbound Φ D := by
    refine (card_le_card hPm).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le ?_))
    exact card_biUnion_le.trans (sum_le_sum fun j _ => card_image_le)
  have hlt : ∀ p : Obj n ℓ → Prop, ∀ _ : DecidablePred p, (Pm.filter p).card < Mbound Φ D + 1 :=
    fun p _ => Nat.lt_succ_of_le ((card_filter_le _ _).trans hM)
  refine ⟨(fun a κ => ⟨(Pm.filter fun o => kind o = (κ : ℕ) ∧ IsOwner hg grp o a).card,
      hlt _ inferInstance⟩,
    fun a b κ => ⟨if a = b then 0 else
      (Pm.filter fun o => kind o = (κ : ℕ) ∧ ord a b ∈ tests hg grp o).card,
      by split_ifs <;> [omega; exact hlt _ inferInstance]⟩), ⟨?_, ?_⟩, ?_⟩
  · intro a b κ
    apply Fin.ext
    by_cases h : a = b
    · subst h; rfl
    · simp only [h, Ne.symm h, ite_false, S21_ord_symm a b h]
  · intro a κ
    simp
  · intro a κ
    refine ⟨by rw [S21_fam_own], fun b hb => ?_⟩
    rw [S21_fam_test]
    simp [Ne.symm hb]

theorem profile_unique (hg : 0 < g) (grp : Fin n → Fin g) {M : ℕ} (μ μ' : Prof g M)
    (hμ : ProfSym μ) (hμ' : ProfSym μ') (fam : Fam grp ℓ) (h : ∀ a, Belongs hg grp μ a (fam a))
    (h' : ∀ a, Belongs hg grp μ' a (fam a)) : μ = μ' := by
  refine Prod.ext (funext fun a => funext fun κ => Fin.ext ?_)
    (funext fun a => funext fun b => funext fun κ => Fin.ext ?_)
  · rw [← (h a κ).1, (h' a κ).1]
  · by_cases hab : b = a
    · subst hab; rw [hμ.2, hμ'.2]
    · rw [← (h a κ).2 b hab, (h' a κ).2 b hab]

theorem admissible_famOf_iff (k nb ρ i : ℕ) (hg : 0 < g) (grp : Fin n → Fin g)
    (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n)) (hk : ∀ E ∈ Φ, ClauseOK k E)
    (hD : ∀ j, D j ⊆ Φ) (φ : Asg n) (Pm : Finset (Obj n ℓ)) (hPm : Pm ⊆ objs Φ D) {M : ℕ}
    (μ : Prof g M) (hμ : ProfSym μ) (hB : ∀ a, Belongs hg grp μ a (famOf hg grp φ Pm a)) :
    Admissible hg grp Φ D k nb ρ i μ ↔
      nKind 1 Pm ≤ ρ ∧ (if i = 0 then nKind 0 Pm ≤ nb else nKind 0 Pm = nb + 1) := by
  classical
  have hok : ∀ o ∈ Pm, ClauseOK k (oCl o) := fun o ho => S21_obj_ok hk hD (hPm ho)
  have hOwn : ∀ a (κ : Fin 2), (μ.1 a κ : ℕ) =
      (Pm.filter fun o => kind o = (κ : ℕ) ∧ IsOwner hg grp o a).card := by
    intro a κ; rw [← (hB a κ).1, S21_fam_own]
  have hTest : ∀ a b (κ : Fin 2), b ≠ a → (μ.2 a b κ : ℕ) =
      (Pm.filter fun o => kind o = (κ : ℕ) ∧ ord a b ∈ tests hg grp o).card := by
    intro a b κ hb; rw [← (hB a κ).2 b hb, S21_fam_test]
  have hsum : ∀ κ : Fin 2, ∑ a, (μ.1 a κ : ℕ) = nKind κ Pm := by
    intro κ
    simp_rw [hOwn]
    exact S21_sum_owner hg grp Pm (fun o ho => S21_touch_nonempty hg grp (hok o ho)) κ
  have h0 : ∑ a, (μ.1 a 0 : ℕ) = nKind 0 Pm := hsum 0
  have h1 : ∑ a, (μ.1 a 1 : ℕ) = nKind 1 Pm := hsum 1
  have hC2 : ∀ a b : Fin g, a < b → ∀ κ : Fin 2,
      (μ.2 a b κ : ℕ) ≤ (testObjs hg grp Φ D (a, b) κ).card := by
    intro a b hab κ
    rw [hTest a b κ (ne_of_gt hab), S21_ord_lt a b hab]
    refine card_le_card fun o ho => ?_
    rw [mem_filter] at ho
    unfold testObjs
    rw [mem_filter]
    exact ⟨hPm ho.1, ho.2⟩
  have hC3 : ∀ κ : Fin 2, ∑ p ∈ univ.filter (fun p : Fin g × Fin g => p.1 < p.2),
      (μ.2 p.1 p.2 κ : ℕ) ≤ (k - 1 + (κ : ℕ)) * ∑ a, (μ.1 a κ : ℕ) := by
    intro κ
    rw [hsum κ]
    set S := univ.filter (fun p : Fin g × Fin g => p.1 < p.2)
    set K := Pm.filter fun o => kind o = (κ : ℕ)
    have e : ∀ p ∈ S, (μ.2 p.1 p.2 κ : ℕ) = ∑ o ∈ K, if p ∈ tests hg grp o then 1 else 0 := by
      intro p hp
      have hp' : p.1 < p.2 := (mem_filter.1 hp).2
      rw [hTest p.1 p.2 κ (ne_of_gt hp'), S21_ord_lt _ _ hp', ← sum_filter, ← card_eq_sum_ones,
        filter_filter]
    rw [sum_congr rfl e, sum_comm]
    calc ∑ o ∈ K, ∑ p ∈ S, (if p ∈ tests hg grp o then 1 else 0)
        ≤ ∑ o ∈ K, (k - 1 + (κ : ℕ)) := by
          refine sum_le_sum fun o ho => ?_
          rw [← sum_filter, ← card_eq_sum_ones]
          have hc1 := card_le_card (s := S.filter fun p => p ∈ tests hg grp o)
            (t := tests hg grp o) fun p hp => (mem_filter.1 hp).2
          have hc2 := S21_card_tests hg grp o
          have hc3 := S21_card_touch hg grp o
          have hoK := mem_filter.1 ho
          have hE := hok o hoK.1
          have hE1 : 1 ≤ (oCl o).card := card_pos.2 hE.1
          have hE2 := hE.2.2
          rw [hoK.2] at hc3
          omega
      _ = (k - 1 + (κ : ℕ)) * nKind κ Pm := by
          rw [sum_const, smul_eq_mul, mul_comm]; rfl
  constructor
  · rintro ⟨-, -, -, h4, h5⟩
    rw [h1] at h4
    rw [h0] at h5
    exact ⟨h4, h5⟩
  · rintro ⟨h4, h5⟩
    refine ⟨hμ, hC2, hC3, h1 ▸ h4, h0 ▸ h5⟩

end RingCSP.Steps
