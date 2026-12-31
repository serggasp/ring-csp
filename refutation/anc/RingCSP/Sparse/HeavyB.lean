module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem HeavyB_size {α : Type} [DecidableEq α] (U : Finset α) (ℓ : ℕ) (d : ℝ)
    (𝒜 : Finset (Finset α)) (hd : 1 ≤ d) (h𝒜 : ∀ A ∈ 𝒜, A ⊆ U ∧ A.card = ℓ) (Y : Finset α)
    (hY : (aY 𝒜 Y).Nonempty) :
    (∀ T : Finset α, ((heavy U 𝒜 d Y ∩ T).card : ℝ) ≤
        d * ((aY 𝒜 Y).sup fun A => (A ∩ T).card)) ∧
      ((heavy U 𝒜 d Y).card : ℝ) ≤ ℓ * d := by
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le one_pos hd
  have hNposR : (0 : ℝ) < ((aY 𝒜 Y).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hY
  have hc : ∀ u : α, (aY 𝒜 (insert u Y)).card = ((aY 𝒜 Y).filter fun A => u ∈ A).card := by
    intro u
    congr 1
    ext A
    simp only [aY, Finset.mem_filter, Finset.insert_subset_iff]
    tauto
  have hkeyR : ∀ u ∈ heavy U 𝒜 d Y,
      ((aY 𝒜 Y).card : ℝ) ≤ d * ((aY 𝒜 (insert u Y)).card : ℝ) := by
    intro u hu
    simp only [heavy, Finset.mem_filter] at hu
    have h := hu.2
    rw [div_le_iff₀ hd0] at h
    calc ((aY 𝒜 Y).card : ℝ) ≤ ((aY 𝒜 (insert u Y)).card : ℝ) * d := h
      _ = d * ((aY 𝒜 (insert u Y)).card : ℝ) := mul_comm _ _
  have hbound : ∀ T : Finset α, ((heavy U 𝒜 d Y ∩ T).card : ℝ) ≤
      d * (((aY 𝒜 Y).sup fun A => (A ∩ T).card : ℕ) : ℝ) := by
    intro T
    have hsum : ∑ u ∈ heavy U 𝒜 d Y ∩ T, (aY 𝒜 (insert u Y)).card ≤
        (aY 𝒜 Y).card * (aY 𝒜 Y).sup fun A => (A ∩ T).card := by
      have h2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (r := fun (u : α) (A : Finset α) => u ∈ A) (s := heavy U 𝒜 d Y ∩ T) (t := aY 𝒜 Y)
      calc ∑ u ∈ heavy U 𝒜 d Y ∩ T, (aY 𝒜 (insert u Y)).card
          = ∑ u ∈ heavy U 𝒜 d Y ∩ T,
              ((aY 𝒜 Y).bipartiteAbove (fun (u : α) (A : Finset α) => u ∈ A) u).card :=
            Finset.sum_congr rfl fun u _ => hc u
        _ = ∑ A ∈ aY 𝒜 Y, ((heavy U 𝒜 d Y ∩ T).bipartiteBelow
              (fun (u : α) (A : Finset α) => u ∈ A) A).card := h2
        _ ≤ ∑ A ∈ aY 𝒜 Y, (A ∩ T).card := by
          apply Finset.sum_le_sum
          intro A _
          apply Finset.card_le_card
          intro u hu
          simp only [Finset.bipartiteBelow, Finset.mem_filter, Finset.mem_inter] at hu ⊢
          exact ⟨hu.2, hu.1.2⟩
        _ ≤ (aY 𝒜 Y).card • (aY 𝒜 Y).sup fun A => (A ∩ T).card :=
          Finset.sum_le_card_nsmul _ _ _ fun A hA => Finset.le_sup (f := fun A => (A ∩ T).card) hA
        _ = (aY 𝒜 Y).card * (aY 𝒜 Y).sup fun A => (A ∩ T).card := smul_eq_mul _ _
    have key : ((aY 𝒜 Y).card : ℝ) * ((heavy U 𝒜 d Y ∩ T).card : ℝ) ≤
        ((aY 𝒜 Y).card : ℝ) * (d * (((aY 𝒜 Y).sup fun A => (A ∩ T).card : ℕ) : ℝ)) := by
      calc ((aY 𝒜 Y).card : ℝ) * ((heavy U 𝒜 d Y ∩ T).card : ℝ)
          = ∑ u ∈ heavy U 𝒜 d Y ∩ T, ((aY 𝒜 Y).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ heavy U 𝒜 d Y ∩ T, d * ((aY 𝒜 (insert u Y)).card : ℝ) :=
            Finset.sum_le_sum fun u hu => hkeyR u (Finset.mem_inter.1 hu).1
        _ = d * ((∑ u ∈ heavy U 𝒜 d Y ∩ T, (aY 𝒜 (insert u Y)).card : ℕ) : ℝ) := by
            rw [← Finset.mul_sum, Nat.cast_sum]
        _ ≤ d * ((((aY 𝒜 Y).card * (aY 𝒜 Y).sup fun A => (A ∩ T).card : ℕ)) : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) hd0.le
        _ = ((aY 𝒜 Y).card : ℝ) * (d * (((aY 𝒜 Y).sup fun A => (A ∩ T).card : ℕ) : ℝ)) := by
            push_cast; ring
    exact le_of_mul_le_mul_left key hNposR
  constructor
  · exact hbound
  · have hsub : heavy U 𝒜 d Y ⊆ U := by
      unfold heavy
      exact Finset.filter_subset _ _
    have hHU : heavy U 𝒜 d Y ∩ U = heavy U 𝒜 d Y := Finset.inter_eq_left.2 hsub
    have hsup : (aY 𝒜 Y).sup (fun A => (A ∩ U).card) ≤ ℓ := by
      apply Finset.sup_le
      intro A hA
      simp only [aY, Finset.mem_filter] at hA
      obtain ⟨hA𝒜, _⟩ := hA
      obtain ⟨hAU, hAc⟩ := h𝒜 A hA𝒜
      exact le_of_eq (by rw [Finset.inter_eq_left.2 hAU, hAc])
    have h1 := hbound U
    rw [hHU] at h1
    calc ((heavy U 𝒜 d Y).card : ℝ) ≤ d * (((aY 𝒜 Y).sup fun A => (A ∩ U).card : ℕ) : ℝ) := h1
      _ ≤ d * (ℓ : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hsup) hd0.le
      _ = ℓ * d := mul_comm _ _

end RingCSP.Sparse
