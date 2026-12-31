module

public import RingCSP.A3.A3Defs

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

open Finset in
private lemma g2_inner {ι : Type} [DecidableEq ι] (T : Finset ι) (m : ℕ)
    (f : Finset ι → ℝ) (b : ι) (hb : b ∈ T) :
    ∑ U ∈ (T.erase b).powersetCard m, f (insert b U) =
      ∑ V ∈ (T.powersetCard (m + 1)).filter (fun V => b ∈ V), f V := by
  refine Finset.sum_bij' (fun U _ => insert b U) (fun V _ => V.erase b) ?_ ?_ ?_ ?_ ?_
  · intro U hU
    rw [Finset.mem_powersetCard] at hU
    have hbU : b ∉ U := fun h => by simpa using hU.1 h
    simp only [mem_filter, Finset.mem_powersetCard, mem_insert_self, and_true]
    refine ⟨insert_subset hb (hU.1.trans (erase_subset _ _)), ?_⟩
    rw [card_insert_of_notMem hbU, hU.2]
  · intro V hV
    simp only [mem_filter, Finset.mem_powersetCard] at hV
    rw [Finset.mem_powersetCard]
    refine ⟨erase_subset_erase _ hV.1.1, ?_⟩
    rw [card_erase_of_mem hV.2, hV.1.2]; rfl
  · intro U hU
    rw [Finset.mem_powersetCard] at hU
    have hbU : b ∉ U := fun h => by simpa using hU.1 h
    exact erase_insert hbU
  · intro V hV
    simp only [mem_filter] at hV
    exact insert_erase hV.2
  · intro U _; rfl

open Finset in
theorem sum_powersetCard_succ {ι : Type} [DecidableEq ι] (T : Finset ι) (m : ℕ)
    (f : Finset ι → ℝ) :
    ((m + 1 : ℕ) : ℝ) * ∑ U ∈ T.powersetCard (m + 1), f U =
      ∑ b ∈ T, ∑ U ∈ (T.erase b).powersetCard m, f (insert b U) := by
  rw [Finset.sum_congr rfl (fun b hb => g2_inner T m f b hb)]
  rw [Finset.sum_comm' (t' := T.powersetCard (m + 1)) (s' := fun V => V)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun V hV => ?_)
    rw [mem_powersetCard] at hV
    rw [Finset.sum_const, hV.2, nsmul_eq_mul]
  · intro b V
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨hb, ⟨h1, h2⟩, h3⟩; exact ⟨h3, h1, h2⟩
    · rintro ⟨h3, h1, h2⟩; exact ⟨h1 h3, ⟨h1, h2⟩, h3⟩

end RingCSP.A3
