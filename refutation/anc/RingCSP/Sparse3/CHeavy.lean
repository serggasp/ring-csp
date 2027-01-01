module

public import RingCSP.Sparse3.CDefs
public import RingCSP.Cont.KEnum

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Cont RingCSP.Sparse

theorem CHeavy_famLe (u ℓ : ℕ) (𝒮 : Finset (Finset ℕ)) (hsub : ∀ S ∈ 𝒮, S ⊆ range u) :
    famLe u (min ℓ u) (memOf 𝒮) = 𝒮.filter fun S => S.card ≤ ℓ := by
  ext T
  simp only [famLe, memOf, Finset.mem_filter, Finset.mem_powerset, decide_eq_true_eq]
  constructor
  · rintro ⟨-, hc, hT⟩
    exact ⟨hT, le_trans hc (min_le_left _ _)⟩
  · rintro ⟨hT, hc⟩
    have hTu := hsub T hT
    have hcu : T.card ≤ u := by
      have := Finset.card_le_card hTu
      simpa using this
    exact ⟨hTu, le_min hc hcu, hT⟩

theorem CHeavy_down (u : ℕ) (𝒮 : Finset (Finset ℕ)) (hdown : ∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮) :
    DownClosed u (memOf 𝒮) := by
  intro S T _ hTS hS
  unfold memOf at hS ⊢
  rw [decide_eq_true_iff] at hS ⊢
  exact hdown S hS T hTS

theorem CHeavy_dfs (u ℓ : ℕ) (𝒮 : Finset (Finset ℕ)) (hsub : ∀ S ∈ 𝒮, S ⊆ range u)
    (hdown : ∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮) :
    (dfsList u (min ℓ u) (memOf 𝒮)).length = (𝒮.filter fun S => S.card ≤ ℓ).card ∧
      ∀ T, T ∈ dfsList u (min ℓ u) (memOf 𝒮) ↔ T ∈ 𝒮 ∧ T.card ≤ ℓ := by
  have hdc := CHeavy_down u 𝒮 hdown
  constructor
  · rw [← List.toFinset_card_of_nodup (dfsList_nodup u (min ℓ u) (memOf 𝒮)),
      dfsList_toFinset u (min ℓ u) (memOf 𝒮) hdc, CHeavy_famLe u ℓ 𝒮 hsub]
  · intro T
    rw [← List.mem_toFinset, dfsList_toFinset u (min ℓ u) (memOf 𝒮) hdc,
      CHeavy_famLe u ℓ 𝒮 hsub, Finset.mem_filter]

theorem CHeavy_spec (u ℓ dn dd : ℕ) (𝒮 : Finset (Finset ℕ)) (hℓ : 1 ≤ ℓ) (hdd : 1 ≤ dd)
    (hdn : dd ≤ dn) (hsub : ∀ S ∈ 𝒮, S ⊆ range u) (hdown : ∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮)
    (hcard : ((𝒮.filter fun S => S.card ≤ ℓ).card : ℝ) < ((dn : ℝ) / dd) ^ ℓ) :
    ((contSpecL u ℓ dn dd 𝒮).length : ℝ) < ((dn : ℝ) / dd) ^ ℓ ∧
      (∀ S ∈ 𝒮, ∃ C ∈ contSpecL u ℓ dn dd 𝒮, S ⊆ C) ∧
      ∀ C ∈ contSpecL u ℓ dn dd 𝒮, C ⊆ range u ∧ (C.card : ℝ) ≤ ℓ * ((dn : ℝ) / dd) ∧
        ∀ T : Finset ℕ, ((C ∩ T).card : ℝ) ≤
          (dn : ℝ) / dd * ((𝒮.filter fun S => S.card ≤ ℓ).sup fun S => (S ∩ T).card) := by
  have hddR : (0 : ℝ) < dd := by exact_mod_cast (show 0 < dd by omega)
  have hd : (1 : ℝ) ≤ (dn : ℝ) / dd := (one_le_div hddR).2 (by exact_mod_cast hdn)
  have hd0 : (0 : ℝ) < (dn : ℝ) / dd := lt_of_lt_of_le one_pos hd
  have hL := CHeavy_dfs u ℓ 𝒮 hsub hdown
  have hmA : ∀ S, S ∈ 𝒮.filter (fun S => S.card = ℓ) ↔ S ∈ 𝒮 ∧ S.card = ℓ := fun S =>
    Finset.mem_filter
  have h𝒜U : ∀ A ∈ 𝒮.filter (fun S => S.card = ℓ), A ⊆ range u ∧ A.card = ℓ :=
    fun A hA => ⟨hsub A ((hmA A).1 hA).1, ((hmA A).1 hA).2⟩
  have hA_le : ((𝒮.filter fun S => S.card = ℓ).card : ℝ) ≤ ((dn : ℝ) / dd) ^ ℓ := by
    have h1 : (𝒮.filter fun S => S.card = ℓ).card ≤ (𝒮.filter fun S => S.card ≤ ℓ).card := by
      apply Finset.card_le_card
      intro A hA
      exact Finset.mem_filter.2 ⟨((hmA A).1 hA).1, ((hmA A).1 hA).2.le⟩
    have h2 : ((𝒮.filter fun S => S.card = ℓ).card : ℝ) ≤
        ((𝒮.filter fun S => S.card ≤ ℓ).card : ℝ) := by exact_mod_cast h1
    linarith
  -- the members of the list: the `Y ∈ 𝒮` with `|Y| < ℓ`
  have hmemC : ∀ Y ∈ 𝒮, Y.card < ℓ →
      Containers_C (range u) (𝒮.filter fun S => S.card = ℓ) ((dn : ℝ) / dd) Y ∈
        contSpecL u ℓ dn dd 𝒮 := by
    intro Y hY hYc
    unfold contSpecL
    exact List.mem_map_of_mem
      (List.mem_filter.2 ⟨(hL.2 Y).2 ⟨hY, hYc.le⟩, decide_eq_true (by omega)⟩)
  have hmemInv : ∀ C ∈ contSpecL u ℓ dn dd 𝒮, ∃ Y ∈ 𝒮, Y.card < ℓ ∧
      Containers_C (range u) (𝒮.filter fun S => S.card = ℓ) ((dn : ℝ) / dd) Y = C := by
    intro C hC
    unfold contSpecL at hC
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hC
    obtain ⟨hY1, hY2⟩ := List.mem_filter.1 hY
    have hY3 := ((hL.2 Y).1 hY1).1
    have hY4 : Y.card ≤ ℓ - 1 := of_decide_eq_true hY2
    exact ⟨Y, hY3, by omega, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (contSpecL u ℓ dn dd 𝒮).length ≤ (𝒮.filter fun S => S.card ≤ ℓ).card := by
      unfold contSpecL
      rw [List.length_map, ← hL.1]
      exact List.length_filter_le _ _
    have h2 : ((contSpecL u ℓ dn dd 𝒮).length : ℝ) ≤
        ((𝒮.filter fun S => S.card ≤ ℓ).card : ℝ) := by exact_mod_cast h1
    linarith
  · intro S hS
    by_cases hSl : ℓ ≤ S.card
    · obtain ⟨Y, hYS, hYc, hne, hSY⟩ := HeavyA_cover (range u) ℓ ((dn : ℝ) / dd)
        (𝒮.filter fun S => S.card = ℓ) hℓ hd h𝒜U hA_le S (hsub S hS) hSl
        (fun A hAS hAc => (hmA A).2 ⟨hdown S hS A hAS, hAc⟩)
      refine ⟨Containers_C (range u) (𝒮.filter fun S => S.card = ℓ) ((dn : ℝ) / dd) Y,
        hmemC Y (hdown S hS Y hYS) hYc, ?_⟩
      unfold Containers_C
      rw [if_pos hne]
      exact hSY
    · push_neg at hSl
      refine ⟨Containers_C (range u) (𝒮.filter fun S => S.card = ℓ) ((dn : ℝ) / dd) S,
        hmemC S hS hSl, ?_⟩
      unfold Containers_C
      split_ifs with hne
      · exact HeavyA_self _ _ _ hd S (hsub S hS)
      · exact subset_refl S
  · intro C hC
    obtain ⟨Y, hYS, hYc, rfl⟩ := hmemInv C hC
    have hYU : Y ⊆ range u := hsub Y hYS
    have hYL : Y ∈ 𝒮.filter fun S => S.card ≤ ℓ := Finset.mem_filter.2 ⟨hYS, hYc.le⟩
    by_cases hne : (aY (𝒮.filter fun S => S.card = ℓ) Y).Nonempty
    · have hB := HeavyB_size (range u) ℓ ((dn : ℝ) / dd) (𝒮.filter fun S => S.card = ℓ) hd
        h𝒜U Y hne
      have hC' : Containers_C (range u) (𝒮.filter fun S => S.card = ℓ) ((dn : ℝ) / dd) Y =
          heavy (range u) (𝒮.filter fun S => S.card = ℓ) ((dn : ℝ) / dd) Y := by
        unfold Containers_C; rw [if_pos hne]
      rw [hC']
      refine ⟨?_, hB.2, ?_⟩
      · unfold heavy
        exact Finset.filter_subset _ _
      · intro T
        have hsm : (aY (𝒮.filter fun S => S.card = ℓ) Y).sup (fun A => (A ∩ T).card) ≤
            (𝒮.filter fun S => S.card ≤ ℓ).sup (fun S => (S ∩ T).card) := by
          apply Finset.sup_mono
          intro A hA
          rw [aY, Finset.mem_filter] at hA
          exact Finset.mem_filter.2 ⟨(hmA A).1 hA.1 |>.1, ((hmA A).1 hA.1).2.le⟩
        refine (hB.1 T).trans ?_
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsm) hd0.le
    · have hC' : Containers_C (range u) (𝒮.filter fun S => S.card = ℓ) ((dn : ℝ) / dd) Y = Y := by
        unfold Containers_C; rw [if_neg hne]
      rw [hC']
      refine ⟨hYU, ?_, ?_⟩
      · have h1 : (Y.card : ℝ) ≤ ℓ := by exact_mod_cast hYc.le
        have h2 : (ℓ : ℝ) ≤ ℓ * ((dn : ℝ) / dd) := le_mul_of_one_le_right (Nat.cast_nonneg _) hd
        linarith
      · intro T
        have h0 : (Y ∩ T).card ≤ (𝒮.filter fun S => S.card ≤ ℓ).sup (fun S => (S ∩ T).card) :=
          Finset.le_sup (f := fun S => (S ∩ T).card) hYL
        have h1 : ((Y ∩ T).card : ℝ) ≤
            (((𝒮.filter fun S => S.card ≤ ℓ).sup fun S => (S ∩ T).card : ℕ) : ℝ) := by
          exact_mod_cast h0
        have h2 : (((𝒮.filter fun S => S.card ≤ ℓ).sup fun S => (S ∩ T).card : ℕ) : ℝ) ≤
            (dn : ℝ) / dd * (((𝒮.filter fun S => S.card ≤ ℓ).sup fun S => (S ∩ T).card : ℕ) : ℝ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) hd
        exact h1.trans h2

end RingCSP.Sparse3
