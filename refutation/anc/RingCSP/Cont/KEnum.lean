module

public import RingCSP.Cont.KDefs

@[expose] public section

namespace RingCSP.Cont

open Finset

private theorem mem_dfsFrom_imp (u ℓ : ℕ) (mem : Finset ℕ → Bool) :
    ∀ (f : ℕ) (S : Finset ℕ) (lo : ℕ) (T : Finset ℕ), T ∈ dfsFrom u ℓ mem f S lo →
      S ⊆ T ∧ S ≠ T ∧ (∀ y ∈ T, y ∉ S → lo ≤ y ∧ y < u) ∧ T.card ≤ ℓ ∧ mem T = true := by
  intro f
  induction f with
  | zero => intro S lo T h; simp [dfsFrom] at h
  | succ f ih =>
    intro S lo T h
    simp only [dfsFrom, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.mem_cons] at h
    obtain ⟨x, ⟨hxu, hlo, hcard, hxS, hmem⟩, hT⟩ := h
    rcases hT with rfl | hT
    · refine ⟨Finset.subset_insert _ _, ?_, ?_, hcard, hmem⟩
      · intro h; exact hxS (h ▸ Finset.mem_insert_self x S)
      · intro y hy hyS
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact ⟨hlo, hxu⟩
        · exact absurd hy hyS
    · obtain ⟨h1, h2, h3, h4, h5⟩ := ih _ _ _ hT
      refine ⟨(Finset.subset_insert _ _).trans h1, ?_, ?_, h4, h5⟩
      · rintro rfl
        exact hxS (h1 (Finset.mem_insert_self x S))
      · intro y hy hyS
        by_cases hyx : y = x
        · subst hyx; exact ⟨hlo, hxu⟩
        · have := h3 y hy (by simp [hyx, hyS])
          exact ⟨by omega, this.2⟩

private theorem mem_dfsFrom_of (u ℓ : ℕ) (mem : Finset ℕ → Bool) (hdc : DownClosed u mem) :
    ∀ (f : ℕ) (S : Finset ℕ) (lo : ℕ) (T : Finset ℕ), S ⊆ T → S ≠ T →
      (∀ y ∈ T, y ∉ S → lo ≤ y) → T ⊆ range u → T.card ≤ ℓ → mem T = true →
      (T \ S).card ≤ f → T ∈ dfsFrom u ℓ mem f S lo := by
  intro f
  induction f with
  | zero =>
    intro S lo T hST hne _ _ _ _ hf
    exfalso
    have : T \ S = ∅ := Finset.card_eq_zero.1 (by omega)
    exact hne (Finset.Subset.antisymm hST (Finset.sdiff_eq_empty_iff_subset.1 this))
  | succ f ih =>
    intro S lo T hST hne hlo hTu hcard hmem hf
    have hdne : (T \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact hne (Finset.Subset.antisymm hST (Finset.sdiff_eq_empty_iff_subset.1 h))
    set x := (T \ S).min' hdne with hx
    have hxmem : x ∈ T \ S := Finset.min'_mem _ _
    have hxT : x ∈ T := (Finset.mem_sdiff.1 hxmem).1
    have hxS : x ∉ S := (Finset.mem_sdiff.1 hxmem).2
    have hins : insert x S ⊆ T := Finset.insert_subset hxT hST
    simp only [dfsFrom, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.mem_cons]
    refine ⟨x, ⟨Finset.mem_range.1 (hTu hxT), hlo x hxT hxS,
      (Finset.card_le_card hins).trans hcard, hxS, hdc T _ hTu hins hmem⟩, ?_⟩
    by_cases hTx : insert x S = T
    · left; exact hTx.symm
    · right
      apply ih _ _ _ hins hTx _ hTu hcard hmem
      · have h1 : T \ insert x S = (T \ S).erase x := by
          ext y; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [h1, Finset.card_erase_of_mem hxmem]; omega
      · intro y hy hyS
        have hyS' : y ∉ S := fun h => hyS (Finset.mem_insert_of_mem h)
        have hyx : y ≠ x := fun h => hyS (h ▸ Finset.mem_insert_self x S)
        have : x ≤ y := Finset.min'_le _ _ (Finset.mem_sdiff.2 ⟨hy, hyS'⟩)
        omega

private theorem dfsFrom_nodup (u ℓ : ℕ) (mem : Finset ℕ → Bool) :
    ∀ (f : ℕ) (S : Finset ℕ) (lo : ℕ), (dfsFrom u ℓ mem f S lo).Nodup := by
  intro f
  induction f with
  | zero => intro S lo; simp [dfsFrom]
  | succ f ih =>
    intro S lo
    simp only [dfsFrom]
    rw [List.nodup_flatMap]
    constructor
    · intro x _
      rw [List.nodup_cons]
      refine ⟨fun h => ?_, ih _ _⟩
      exact (mem_dfsFrom_imp u ℓ mem _ _ _ _ h).2.1 rfl
    · have hp : ((List.range u).filter fun x => lo ≤ x ∧ (insert x S).card ≤ ℓ ∧ x ∉ S ∧
          mem (insert x S) = true).Pairwise (· < ·) :=
        (List.pairwise_lt_range).filter _
      refine hp.imp_of_mem ?_
      intro a b ha _ hab
      have haS : a ∉ S := by
        have := (List.mem_filter.1 ha).2
        simp only [decide_eq_true_eq] at this
        exact this.2.2.1
      rw [Function.onFun, List.disjoint_left]
      intro T hTa hTb
      have haT : a ∈ T := by
        rcases List.mem_cons.1 hTa with rfl | hT
        · exact Finset.mem_insert_self _ _
        · exact (mem_dfsFrom_imp u ℓ mem _ _ _ _ hT).1 (Finset.mem_insert_self _ _)
      have key : ∀ y ∈ T, y ∉ S → b ≤ y := by
        rcases List.mem_cons.1 hTb with rfl | hT
        · intro y hy hyS
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact le_refl _
          · exact absurd hy hyS
        · obtain ⟨h1, -, h3, -⟩ := mem_dfsFrom_imp u ℓ mem _ _ _ _ hT
          intro y hy hyS
          by_cases hyb : y = b
          · omega
          · have := (h3 y hy (by simp [hyb, hyS])).1; omega
      have := key a haT haS
      omega

theorem dfsList_toFinset (u ℓ : ℕ) (mem : Finset ℕ → Bool) (hdc : DownClosed u mem) :
    (dfsList u ℓ mem).toFinset = famLe u ℓ mem := by
  ext T
  simp only [List.mem_toFinset, famLe, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro h
    unfold dfsList at h
    split_ifs at h with h0
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨Finset.empty_subset _, Nat.zero_le _, h0⟩
      · obtain ⟨-, -, h3, h4, h5⟩ := mem_dfsFrom_imp u ℓ mem _ _ _ _ h
        refine ⟨fun y hy => Finset.mem_range.2 (h3 y hy (Finset.notMem_empty y)).2, h4, h5⟩
    · simp at h
  · rintro ⟨hTu, hcard, hmem⟩
    have h0 : mem ∅ = true := hdc T ∅ hTu (Finset.empty_subset _) hmem
    unfold dfsList
    simp only [h0, ↓reduceIte]
    by_cases hT : T = ∅
    · subst hT; exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      apply mem_dfsFrom_of u ℓ mem hdc _ _ _ _ (Finset.empty_subset _) (Ne.symm hT)
        (fun _ _ _ => Nat.zero_le _) hTu hcard hmem
      rw [Finset.sdiff_empty]
      have := Finset.card_le_card hTu
      simp at this; omega

theorem dfsList_nodup (u ℓ : ℕ) (mem : Finset ℕ → Bool) : (dfsList u ℓ mem).Nodup := by
  unfold dfsList
  split_ifs
  · rw [List.nodup_cons]
    exact ⟨fun h => (mem_dfsFrom_imp u ℓ mem _ _ _ _ h).2.1 rfl, dfsFrom_nodup u ℓ mem _ _ _⟩
  · exact List.nodup_nil

end RingCSP.Cont
