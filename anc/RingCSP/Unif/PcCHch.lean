module

public import RingCSP.Unif.PcCDefs
public import RingCSP.Unif.PcUParts
public import RingCSP.Rcsp.PcA0Choice

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

/-- The partition `(i+1) + 1 + ⋯ + 1` of `n`, for `i < n` (a copy of Part A's helper). -/
private def PcCHch_part (n : ℕ) (i : Fin n) : Nat.Partition n where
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

private theorem PcCHch_inj (n : ℕ) : Function.Injective (PcCHch_part n) := by
  intro a b hab
  have hp : (PcCHch_part n a).parts = (PcCHch_part n b).parts :=
    congrArg Nat.Partition.parts hab
  have h1 : ((b : ℕ) + 1) ∈ (PcCHch_part n a).parts := by
    rw [hp]
    simp [PcCHch_part]
  have h2 : ((a : ℕ) + 1) ∈ (PcCHch_part n b).parts := by
    rw [← hp]
    simp [PcCHch_part]
  have a_lt := a.isLt
  have b_lt := b.isLt
  simp only [PcCHch_part, Multiset.mem_cons, Multiset.mem_replicate] at h1 h2
  apply Fin.ext
  omega

/-- `n ≤ pcount n`. -/
private theorem PcCHch_le_pcount (n : ℕ) : n ≤ pcount n := by
  have h := Fintype.card_le_of_injective (PcCHch_part n) (PcCHch_inj n)
  unfold pcount
  simpa using h

private theorem PcCHch_find_none (P : ℕ → Bool) (m : ℕ) (hmin : ∀ n < m, P n = false) :
    (List.range m).find? P = none := by
  rw [List.find?_eq_none]
  intro x hx
  rw [List.mem_range] at hx
  simp [hmin x hx]

private theorem PcCHch_find_some (P : ℕ → Bool) (m : ℕ) (hPm : P m = true)
    (hmin : ∀ n < m, P n = false) (k : ℕ) :
    (List.range (m + 1 + k)).find? P = some m := by
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    rw [List.range_succ, List.find?_append, PcCHch_find_none P m hmin]
    simp [hPm]
  | succ k ih =>
    rw [show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega, List.range_succ, List.find?_append, ih]
    simp

private theorem PcCHch_findNat (P : ℕ → Bool) (N m : ℕ) (hm : m < N) (hPm : P m = true)
    (hmin : ∀ n < m, P n = false) : findNat P N = m := by
  unfold findNat
  have hN : N = m + 1 + (N - (m + 1)) := by omega
  rw [hN, PcCHch_find_some P m hPm hmin]
  simp

/-- **PC04.** `hchC = hch`. -/
theorem hchC_eq (lam : ℕ) : hchC lam = hch lam := by
  have hex : ∃ h : ℕ, 2 ≤ h ∧ 2 ^ lam ≤ pcount h :=
    ⟨2 ^ lam + 2, Nat.le_add_left 2 (2 ^ lam),
      le_trans (Nat.le_add_right _ _) (PcCHch_le_pcount _)⟩
  have hdef : hch lam = Nat.find hex := by
    unfold hch
    rw [dite_eq_left]
  have hspec := Nat.find_spec hex
  have hmin' : ∀ n < Nat.find hex, ¬ (2 ≤ n ∧ 2 ^ lam ≤ pcount n) :=
    fun n hn => Nat.find_min hex hn
  have hle : Nat.find hex ≤ 2 ^ lam + 2 := Nat.find_min' hex
    ⟨Nat.le_add_left 2 (2 ^ lam), le_trans (Nat.le_add_right _ _) (PcCHch_le_pcount _)⟩
  have hlt : Nat.find hex < 2 ^ lam + 3 := by omega
  unfold hchC
  rw [hdef]
  apply PcCHch_findNat _ _ _ hlt
  · simp only [decide_eq_true_eq]
    exact ⟨hspec.1, by rw [length_partsL]; exact hspec.2⟩
  · intro n hn
    simp only [decide_eq_false_iff_not]
    intro h
    exact hmin' n hn ⟨h.1, by rw [← length_partsL]; exact h.2⟩

end RingCSP.Unif
