module

public import RingCSP.Zamir.ZMulColl

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- Unit helper: the ordered pairs of distinct elements of `Y` split evenly by the order. -/
theorem ZMulInj_pairs_card (Y : Finset ℕ) :
    2 * (Y.offDiag.filter (fun z : ℕ × ℕ => z.1 < z.2)).card = Y.card * (Y.card - 1) := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Y.offDiag)
    (fun z : ℕ × ℕ => z.1 < z.2)
  have h2 : (Y.offDiag.filter (fun z : ℕ × ℕ => ¬ z.1 < z.2)).card
      = (Y.offDiag.filter (fun z : ℕ × ℕ => z.1 < z.2)).card := by
    apply Finset.card_nbij' Prod.swap Prod.swap
    · intro z hz
      obtain ⟨a, b⟩ := z
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_offDiag, Set.mem_setOf_eq,
        Finset.mem_coe, Prod.swap] at hz ⊢
      obtain ⟨⟨ha, hb, hab⟩, hlt⟩ := hz
      refine ⟨⟨hb, ha, Ne.symm hab⟩, ?_⟩
      omega
    · intro z hz
      obtain ⟨a, b⟩ := z
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_offDiag, Set.mem_setOf_eq,
        Finset.mem_coe, Prod.swap] at hz ⊢
      obtain ⟨⟨ha, hb, hab⟩, hlt⟩ := hz
      refine ⟨⟨hb, ha, Ne.symm hab⟩, ?_⟩
      omega
    · intro z _
      simp
    · intro z _
      simp
  rw [Finset.offDiag_card] at h1
  rw [Nat.mul_sub_one]
  omega

/-- A multiplicative hash into `[R]` injective on `Y ⊆ [p)` exists if `|Y|(|Y|−1) < R`. -/
theorem mulHash_inj_exists (p : ℕ) (hp : p.Prime) (R : ℕ) (hR : 1 ≤ R) (Y : Finset ℕ)
    (hY : ∀ y ∈ Y, y < p) (hc : Y.card * (Y.card - 1) < R) :
    ∃ b, 1 ≤ b ∧ b < p ∧ Set.InjOn (mulHash p R b) (↑Y : Set ℕ) := by
  have hPc := ZMulInj_pairs_card Y
  have hc' : Y.card * (Y.card - 1) + 1 ≤ R := hc
  have hp2 := hp.two_le
  obtain ⟨q, hq⟩ : ∃ q, (p - 1) / R = q := ⟨_, rfl⟩
  have hsum : Y.card * (Y.card - 1) * q + q ≤ p - 1 := by
    have h1 : (Y.card * (Y.card - 1) + 1) * q ≤ R * q := Nat.mul_le_mul_right q hc'
    have h2 : (p - 1) / R * R ≤ p - 1 := Nat.div_mul_le_self _ _
    rw [hq] at h2
    rw [add_mul, one_mul, mul_comm R q] at h1
    omega
  have hX : Y.card * (Y.card - 1) * q < p - 1 := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0, mul_zero]
      omega
    · omega
  have hBcard : ((Y.offDiag.filter (fun z : ℕ × ℕ => z.1 < z.2)).biUnion
      (fun z : ℕ × ℕ => (Finset.Ico 1 p).filter fun b => mulHash p R b z.1 = mulHash p R b z.2)).card
      ≤ Y.card * (Y.card - 1) * q := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 * q) ?_).trans ?_
    · intro z hz
      have hz' := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hz).1)
      have := mulHash_coll_card p hp R hR z.1 z.2 (hY _ hz'.1) (hY _ hz'.2.1) hz'.2.2
      rw [hq] at this
      exact this
    · rw [smul_eq_mul]
      rw [← hPc]
      exact le_of_eq (by ring)
  obtain ⟨b, hbI, hbB⟩ : ∃ b ∈ Finset.Ico 1 p, b ∉ (Y.offDiag.filter (fun z : ℕ × ℕ => z.1 < z.2)).biUnion
      (fun z : ℕ × ℕ => (Finset.Ico 1 p).filter fun b => mulHash p R b z.1 = mulHash p R b z.2) := by
    by_contra hcon
    push_neg at hcon
    have hsub := Finset.card_le_card (s := Finset.Ico 1 p)
      (t := (Y.offDiag.filter (fun z : ℕ × ℕ => z.1 < z.2)).biUnion
        (fun z : ℕ × ℕ => (Finset.Ico 1 p).filter fun b => mulHash p R b z.1 = mulHash p R b z.2))
      (fun b hb => hcon b hb)
    rw [Nat.card_Ico] at hsub
    omega
  refine ⟨b, (Finset.mem_Ico.mp hbI).1, (Finset.mem_Ico.mp hbI).2, ?_⟩
  intro y hy y' hy' hfeq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · apply hbB
    rw [Finset.mem_biUnion]
    refine ⟨(y, y'), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_offDiag]
      exact ⟨⟨hy, hy', hne⟩, hlt⟩
    · rw [Finset.mem_filter]
      exact ⟨hbI, hfeq⟩
  · apply hbB
    rw [Finset.mem_biUnion]
    refine ⟨(y', y), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_offDiag]
      exact ⟨⟨hy', hy, Ne.symm hne⟩, hlt⟩
    · rw [Finset.mem_filter]
      exact ⟨hbI, hfeq.symm⟩

end RingCSP.Zamir
