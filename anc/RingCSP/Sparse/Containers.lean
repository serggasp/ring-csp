module

public import RingCSP.Sparse.HeavyA
public import RingCSP.Sparse.HeavyB

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

open Classical in
/-- The container `C Y` of the paper: the heavy set if `𝒜_Y` is nonempty, else `Y`. -/
noncomputable def Containers_C {α : Type} [DecidableEq α] (U : Finset α)
    (𝒜 : Finset (Finset α)) (d : ℝ) (Y : Finset α) : Finset α :=
  if (aY 𝒜 Y).Nonempty then heavy U 𝒜 d Y else Y

theorem prop_containers : PropContainers := by
  intro α hDec U 𝒮 ℓ d hsub hdown hℓ hd hcard
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le one_pos hd
  obtain ⟨𝒮L, h𝒮L⟩ : ∃ X : Finset (Finset α), X = 𝒮.filter (fun S => S.card ≤ ℓ) := ⟨_, rfl⟩
  obtain ⟨𝒜, h𝒜⟩ : ∃ X : Finset (Finset α), X = 𝒮.filter (fun S => S.card = ℓ) := ⟨_, rfl⟩
  obtain ⟨𝒮lt, h𝒮lt⟩ : ∃ X : Finset (Finset α), X = 𝒮.filter (fun S => S.card < ℓ) := ⟨_, rfl⟩
  have hmL : ∀ S, S ∈ 𝒮L ↔ S ∈ 𝒮 ∧ S.card ≤ ℓ := by
    intro S; rw [h𝒮L, Finset.mem_filter]
  have hmA : ∀ S, S ∈ 𝒜 ↔ S ∈ 𝒮 ∧ S.card = ℓ := by
    intro S; rw [h𝒜, Finset.mem_filter]
  have hmlt : ∀ S, S ∈ 𝒮lt ↔ S ∈ 𝒮 ∧ S.card < ℓ := by
    intro S; rw [h𝒮lt, Finset.mem_filter]
  rw [← h𝒮L] at hcard
  rw [← h𝒮L]
  -- `𝒜 ⊆ 𝒮_{≤ℓ}`, so `|𝒜| < d^ℓ`
  have h𝒜U : ∀ A ∈ 𝒜, A ⊆ U ∧ A.card = ℓ :=
    fun A hA => ⟨hsub A ((hmA A).1 hA).1, ((hmA A).1 hA).2⟩
  have hA_le : (𝒜.card : ℝ) ≤ d ^ ℓ := by
    have h1 : 𝒜.card ≤ 𝒮L.card := by
      apply Finset.card_le_card
      intro A hA
      obtain ⟨h1, h2⟩ := (hmA A).1 hA
      exact (hmL A).2 ⟨h1, h2.le⟩
    have h2 : (𝒜.card : ℝ) ≤ (𝒮L.card : ℝ) := by exact_mod_cast h1
    linarith
  -- counting: `|𝒞| ≤ |𝒮_{<ℓ}| ≤ |𝒮_{≤ℓ}| < d^ℓ`
  have hcount : ((𝒮lt.image (Containers_C U 𝒜 d)).card : ℝ) < d ^ ℓ := by
    have h1 : (𝒮lt.image (Containers_C U 𝒜 d)).card ≤ 𝒮lt.card := Finset.card_image_le
    have h2 : 𝒮lt.card ≤ 𝒮L.card := by
      apply Finset.card_le_card
      intro S hS
      obtain ⟨h1', h2'⟩ := (hmlt S).1 hS
      exact (hmL S).2 ⟨h1', h2'.le⟩
    have h3 : ((𝒮lt.image (Containers_C U 𝒜 d)).card : ℝ) ≤ (𝒮L.card : ℝ) := by
      exact_mod_cast h1.trans h2
    linarith
  -- cover
  have hcover : ∀ S ∈ 𝒮, ∃ C ∈ 𝒮lt.image (Containers_C U 𝒜 d), S ⊆ C := by
    intro S hS
    by_cases hSl : ℓ ≤ S.card
    · obtain ⟨Y, hYS, hYc, hne, hSY⟩ := HeavyA_cover U ℓ d 𝒜 hℓ hd h𝒜U hA_le S (hsub S hS) hSl
        (fun A hAS hAc => (hmA A).2 ⟨hdown S hS A hAS, hAc⟩)
      refine ⟨Containers_C U 𝒜 d Y,
        Finset.mem_image.2 ⟨Y, (hmlt Y).2 ⟨hdown S hS Y hYS, hYc⟩, rfl⟩, ?_⟩
      unfold Containers_C
      rw [if_pos hne]
      exact hSY
    · push_neg at hSl
      refine ⟨Containers_C U 𝒜 d S,
        Finset.mem_image.2 ⟨S, (hmlt S).2 ⟨hS, hSl⟩, rfl⟩, ?_⟩
      unfold Containers_C
      split_ifs with hne
      · exact HeavyA_self U 𝒜 d hd S (hsub S hS)
      · exact subset_refl S
  -- the bounds for each container
  have hprop : ∀ Y ∈ 𝒮lt, Containers_C U 𝒜 d Y ⊆ U ∧
      ((Containers_C U 𝒜 d Y).card : ℝ) ≤ ℓ * d ∧
      ∀ T : Finset α, ((Containers_C U 𝒜 d Y ∩ T).card : ℝ) ≤
        d * ((𝒮L).sup fun S => (S ∩ T).card) := by
    intro Y hY
    obtain ⟨hYS, hYc⟩ := (hmlt Y).1 hY
    have hYU : Y ⊆ U := hsub Y hYS
    by_cases hne : (aY 𝒜 Y).Nonempty
    · have hB := HeavyB_size U ℓ d 𝒜 hd h𝒜U Y hne
      have hC : Containers_C U 𝒜 d Y = heavy U 𝒜 d Y := by
        unfold Containers_C; rw [if_pos hne]
      rw [hC]
      refine ⟨?_, hB.2, ?_⟩
      · unfold heavy
        exact Finset.filter_subset _ _
      · intro T
        have hsm : (aY 𝒜 Y).sup (fun A => (A ∩ T).card) ≤
            𝒮L.sup (fun S => (S ∩ T).card) := by
          apply Finset.sup_mono
          intro A hA
          rw [aY, Finset.mem_filter] at hA
          exact (hmL A).2 ⟨((hmA A).1 hA.1).1, ((hmA A).1 hA.1).2.le⟩
        refine (hB.1 T).trans ?_
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsm) hd0.le
    · have hC : Containers_C U 𝒜 d Y = Y := by
        unfold Containers_C; rw [if_neg hne]
      rw [hC]
      refine ⟨hYU, ?_, ?_⟩
      · have h1 : (Y.card : ℝ) ≤ ℓ := by exact_mod_cast hYc.le
        have h2 : (ℓ : ℝ) ≤ ℓ * d := le_mul_of_one_le_right (Nat.cast_nonneg _) hd
        linarith
      · intro T
        have hYL : Y ∈ 𝒮L := (hmL Y).2 ⟨hYS, hYc.le⟩
        have h0 : (Y ∩ T).card ≤ 𝒮L.sup (fun S => (S ∩ T).card) :=
          Finset.le_sup (f := fun S => (S ∩ T).card) hYL
        have h1 : ((Y ∩ T).card : ℝ) ≤ ((𝒮L.sup (fun S => (S ∩ T).card) : ℕ) : ℝ) := by
          exact_mod_cast h0
        have h2 : ((𝒮L.sup (fun S => (S ∩ T).card) : ℕ) : ℝ) ≤
            d * ((𝒮L.sup (fun S => (S ∩ T).card) : ℕ) : ℝ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) hd
        exact h1.trans h2
  refine ⟨𝒮lt.image (Containers_C U 𝒜 d), hcount, hcover, ?_⟩
  intro C hC
  obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hC
  exact hprop Y hY

end RingCSP.Sparse
