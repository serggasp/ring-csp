module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem HeavyA_self {α : Type} [DecidableEq α] (U : Finset α) (𝒜 : Finset (Finset α)) (d : ℝ)
    (hd : 1 ≤ d) (Y : Finset α) (hYU : Y ⊆ U) : Y ⊆ heavy U 𝒜 d Y := by
  intro y hy
  have hyU : y ∈ U := hYU hy
  simp only [heavy, Finset.mem_filter]
  refine ⟨hyU, ?_⟩
  rw [Finset.insert_eq_of_mem hy]
  exact div_le_self (Nat.cast_nonneg _) hd

theorem HeavyA_cover {α : Type} [DecidableEq α] (U : Finset α) (ℓ : ℕ) (d : ℝ)
    (𝒜 : Finset (Finset α)) (hℓ : 1 ≤ ℓ) (hd : 1 ≤ d) (h𝒜 : ∀ A ∈ 𝒜, A ⊆ U ∧ A.card = ℓ)
    (hcard : (𝒜.card : ℝ) ≤ d ^ ℓ) (S : Finset α) (hSU : S ⊆ U) (hS : ℓ ≤ S.card)
    (hall : ∀ A ⊆ S, A.card = ℓ → A ∈ 𝒜) :
    ∃ Y ⊆ S, Y.card < ℓ ∧ (aY 𝒜 Y).Nonempty ∧ S ⊆ heavy U 𝒜 d Y := by
  have hpos : 0 < d := by linarith
  have hdℓ : 0 < d ^ ℓ := pow_pos hpos ℓ
  -- the strict invariant forces |Y| < ℓ
  have hlt : ∀ Y : Finset α, Y ⊆ S → Y.card ≤ ℓ →
      ((aY 𝒜 Y).card : ℝ) * d ^ Y.card ≤ d ^ ℓ →
      (Y.Nonempty → ((aY 𝒜 Y).card : ℝ) * d ^ Y.card < d ^ ℓ) → Y.card < ℓ := by
    intro Y hYS hYc hinv hstr
    by_contra hcon
    have heq : Y.card = ℓ := by omega
    have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
    have hYA : Y ∈ 𝒜 := hall Y hYS heq
    have h1 : 0 < (aY 𝒜 Y).card :=
      Finset.card_pos.mpr ⟨Y, Finset.mem_filter.mpr ⟨hYA, subset_refl Y⟩⟩
    have h1' : (1 : ℝ) ≤ ((aY 𝒜 Y).card : ℝ) := by exact_mod_cast h1
    have hs := hstr hYne
    rw [heq] at hs
    have : d ^ ℓ ≤ ((aY 𝒜 Y).card : ℝ) * d ^ ℓ := le_mul_of_one_le_left hdℓ.le h1'
    linarith
  -- the induction on `n ≥ ℓ - |Y|`
  have key : ∀ n : ℕ, ∀ Y : Finset α, Y ⊆ S → Y.card ≤ ℓ → ℓ - Y.card ≤ n →
      ((aY 𝒜 Y).card : ℝ) * d ^ Y.card ≤ d ^ ℓ →
      (Y.Nonempty → ((aY 𝒜 Y).card : ℝ) * d ^ Y.card < d ^ ℓ) →
      ∃ Y ⊆ S, Y.card < ℓ ∧ (aY 𝒜 Y).Nonempty ∧ S ⊆ heavy U 𝒜 d Y := by
    intro n
    induction n with
    | zero =>
      intro Y hYS hYc hm hinv hstr
      have := hlt Y hYS hYc hinv hstr
      exact absurd this (by omega)
    | succ n ih =>
      intro Y hYS hYc hm hinv hstr
      have hYlt : Y.card < ℓ := hlt Y hYS hYc hinv hstr
      by_cases hSY : S ⊆ heavy U 𝒜 d Y
      · refine ⟨Y, hYS, hYlt, ?_, hSY⟩
        obtain ⟨A, hYA, hAS, hAc⟩ := Finset.exists_subsuperset_card_eq hYS hYc hS
        exact ⟨A, Finset.mem_filter.mpr ⟨hall A hAS hAc, hYA⟩⟩
      · obtain ⟨u, huS, hu⟩ := Finset.not_subset.mp hSY
        have huU : u ∈ U := hSU huS
        have huY : u ∉ Y := by
          intro huY
          apply hu
          exact HeavyA_self U 𝒜 d hd Y (hYS.trans hSU) huY
        have hnot : ¬ ((aY 𝒜 Y).card : ℝ) / d ≤ ((aY 𝒜 (insert u Y)).card : ℝ) := by
          intro h
          apply hu
          simp only [heavy, Finset.mem_filter]
          exact ⟨huU, h⟩
        have hlt' : ((aY 𝒜 (insert u Y)).card : ℝ) < ((aY 𝒜 Y).card : ℝ) / d :=
          not_le.mp hnot
        have hlt'' : ((aY 𝒜 (insert u Y)).card : ℝ) * d < ((aY 𝒜 Y).card : ℝ) := by
          rwa [lt_div_iff₀ hpos] at hlt'
        have hYcard : (insert u Y).card = Y.card + 1 := Finset.card_insert_of_notMem huY
        have hYS' : insert u Y ⊆ S := Finset.insert_subset huS hYS
        have hs' : ((aY 𝒜 (insert u Y)).card : ℝ) * d ^ (insert u Y).card < d ^ ℓ := by
          rw [hYcard, pow_succ]
          have hD : 0 < d ^ Y.card := pow_pos hpos _
          calc ((aY 𝒜 (insert u Y)).card : ℝ) * (d ^ Y.card * d)
              = (((aY 𝒜 (insert u Y)).card : ℝ) * d) * d ^ Y.card := by ring
            _ < ((aY 𝒜 Y).card : ℝ) * d ^ Y.card :=
                mul_lt_mul_of_pos_right hlt'' hD
            _ ≤ d ^ ℓ := hinv
        exact ih (insert u Y) hYS' (by omega) (by omega) hs'.le (fun _ => hs')
  have hA0 : aY 𝒜 ∅ = 𝒜 := Finset.filter_true_of_mem (fun A _ => Finset.empty_subset A)
  exact key ℓ ∅ (Finset.empty_subset S) (by simp) (by simp)
    (by simp only [hA0, Finset.card_empty, pow_zero, mul_one]; exact hcard)
    (fun h => absurd h Finset.not_nonempty_empty)

end RingCSP.Sparse
