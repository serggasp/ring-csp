module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PartBasic

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

/-- The partition `(i+1) + 1 + ⋯ + 1` of `n`, for `i < n`. -/
private def PcA0Choice_part (n : ℕ) (i : Fin n) : Nat.Partition n where
  parts := ((i : ℕ) + 1) ::ₘ Multiset.replicate (n - ((i : ℕ) + 1)) 1
  parts_pos := by
    intro p hp
    rcases Multiset.mem_cons.1 hp with rfl | hp
    · omega
    · rw [(Multiset.mem_replicate.1 hp).2]
      norm_num
  parts_sum := by
    have := i.isLt
    simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

private theorem PcA0Choice_inj (n : ℕ) : Function.Injective (PcA0Choice_part n) := by
  intro a b hab
  have hp : (PcA0Choice_part n a).parts = (PcA0Choice_part n b).parts :=
    congrArg Nat.Partition.parts hab
  have h1 : ((b : ℕ) + 1) ∈ (PcA0Choice_part n a).parts := by
    rw [hp]
    simp [PcA0Choice_part]
  have h2 : ((a : ℕ) + 1) ∈ (PcA0Choice_part n b).parts := by
    rw [← hp]
    simp [PcA0Choice_part]
  have a_lt := a.isLt
  have b_lt := b.isLt
  simp only [PcA0Choice_part, Multiset.mem_cons, Multiset.mem_replicate] at h1 h2
  apply Fin.ext
  omega

/-- `n ≤ p(n)`. -/
private theorem PcA0Choice_le_pcount (n : ℕ) : n ≤ pcount n := by
  have h := Fintype.card_le_of_injective (PcA0Choice_part n) (PcA0Choice_inj n)
  unfold pcount
  simpa using h

theorem hch_spec (lam : ℕ) :
    2 ≤ hch lam ∧ 2 ^ lam ≤ pcount (hch lam) ∧
      (hch lam = 2 ∨ (pcount (hch lam - 1) : ℝ) < 2 ^ lam) := by
  have hex : ∃ h : ℕ, 2 ≤ h ∧ 2 ^ lam ≤ pcount h :=
    ⟨2 ^ lam + 2, Nat.le_add_left 2 (2 ^ lam),
      le_trans (Nat.le_add_right _ _) (PcA0Choice_le_pcount _)⟩
  have hdef : hch lam = Nat.find hex := by
    unfold hch
    rw [dite_eq_left]
  rw [hdef]
  refine ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  by_cases h2 : Nat.find hex = 2
  · exact Or.inl h2
  · right
    have h0 := (Nat.find_spec hex).1
    have hlt : Nat.find hex - 1 < Nat.find hex := by omega
    have hnot := Nat.find_min hex hlt
    have h3 : 2 ≤ Nat.find hex - 1 := by omega
    have hlt' : pcount (Nat.find hex - 1) < 2 ^ lam := by
      by_contra hc
      exact hnot ⟨h3, not_lt.1 hc⟩
    exact_mod_cast hlt'

theorem muP_inj (lam x v : ℕ) (hx : x < 2 ^ lam) (hv : v < 2 ^ lam)
    (h : muP lam x = muP lam v) : x = v := by
  have hc := (hch_spec lam).2.1
  have hx' : x < Fintype.card (Nat.Partition (hch lam)) := lt_of_lt_of_le hx hc
  have hv' : v < Fintype.card (Nat.Partition (hch lam)) := lt_of_lt_of_le hv hc
  have h2 := congrArg (fun p => (Fintype.equivFin (Nat.Partition (hch lam)) p : ℕ)) h
  simp only [muP, Equiv.apply_symm_apply] at h2
  rw [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hv'] at h2
  exact h2

end RingCSP.Rcsp.Pc
