module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PartBasic

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private theorem PcA4Card_card_PZ (z : ℤ) : Fintype.card (PZ z) = pc z := by
  unfold pc PZ
  by_cases h : 0 ≤ z
  · simp only [h, ite_true]
    rw [Fintype.card_subtype]
    simp [pcount]
  · simp [h]

theorem card_RowIdx (h : ℕ) (s : ℤ) :
    Fintype.card (RowIdx h s) = ∑ i ∈ Finset.range (2 * h + 1), pc (s + i) := by
  unfold RowIdx
  rw [Fintype.card_sigma]
  simp only [PcA4Card_card_PZ]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => pc (s + (i : ℤ))) (2 * h + 1)

theorem card_ColIdx (h : ℕ) (s : ℤ) :
    Fintype.card (ColIdx h s) = ∑ i ∈ Finset.range (2 * h + 1), pc (2 * (h : ℤ) - s - i) := by
  unfold ColIdx
  rw [Fintype.card_sigma]
  simp only [PcA4Card_card_PZ]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => pc (2 * (h : ℤ) - s - (i : ℤ))) (2 * h + 1)

private theorem PcA4Card_pc_le (z w : ℤ) (hzw : z ≤ w) : pc z ≤ pc w := by
  unfold pc
  by_cases h : 0 ≤ z
  · have hw : 0 ≤ w := le_trans h hzw
    simp only [h, hw, ite_true]
    exact pcount_monotone (Int.toNat_le_toNat hzw)
  · simp [h]

theorem card_RowIdx_le (h : ℕ) (s : ℤ) (hs1 : -(2 * (h : ℤ)) ≤ s) (hs2 : s ≤ 2 * (h : ℤ)) :
    Fintype.card (RowIdx h s) ≤ (2 * h + 1) * pcount (2 * (h : ℤ) + s).toNat := by
  rw [card_RowIdx]
  have key : ∀ i ∈ Finset.range (2 * h + 1), pc (s + (i : ℤ)) ≤ pcount (2 * (h : ℤ) + s).toNat := by
    intro i hi
    have hi' : i ≤ 2 * h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hle : s + (i : ℤ) ≤ 2 * (h : ℤ) + s := by
      have : (i : ℤ) ≤ 2 * (h : ℤ) := by exact_mod_cast hi'
      linarith
    have h1 := PcA4Card_pc_le _ _ hle
    have h2 : pc (2 * (h : ℤ) + s) = pcount (2 * (h : ℤ) + s).toNat := by
      have : 0 ≤ 2 * (h : ℤ) + s := by linarith
      simp only [pc, this, ite_true]
    linarith
  calc ∑ i ∈ Finset.range (2 * h + 1), pc (s + (i : ℤ))
      ≤ ∑ _i ∈ Finset.range (2 * h + 1), pcount (2 * (h : ℤ) + s).toNat :=
        Finset.sum_le_sum key
    _ = (2 * h + 1) * pcount (2 * (h : ℤ) + s).toNat := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem card_ColIdx_le (h : ℕ) (s : ℤ) (hs1 : -(2 * (h : ℤ)) ≤ s) (hs2 : s ≤ 2 * (h : ℤ)) :
    Fintype.card (ColIdx h s) ≤ (2 * h + 1) * pcount (2 * (h : ℤ) - s).toNat := by
  rw [card_ColIdx]
  have key : ∀ i ∈ Finset.range (2 * h + 1),
      pc (2 * (h : ℤ) - s - (i : ℤ)) ≤ pcount (2 * (h : ℤ) - s).toNat := by
    intro i _
    have hle : 2 * (h : ℤ) - s - (i : ℤ) ≤ 2 * (h : ℤ) - s := by
      have : (0 : ℤ) ≤ (i : ℤ) := by positivity
      linarith
    have h1 := PcA4Card_pc_le _ _ hle
    have h2 : pc (2 * (h : ℤ) - s) = pcount (2 * (h : ℤ) - s).toNat := by
      have : 0 ≤ 2 * (h : ℤ) - s := by linarith
      simp only [pc, this, ite_true]
    linarith
  calc ∑ i ∈ Finset.range (2 * h + 1), pc (2 * (h : ℤ) - s - (i : ℤ))
      ≤ ∑ _i ∈ Finset.range (2 * h + 1), pcount (2 * (h : ℤ) - s).toNat :=
        Finset.sum_le_sum key
    _ = (2 * h + 1) * pcount (2 * (h : ℤ) - s).toNat := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

end RingCSP.Rcsp.Pc
