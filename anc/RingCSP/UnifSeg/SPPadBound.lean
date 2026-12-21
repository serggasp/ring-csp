module

public import RingCSP.UnifSeg.SNodeDefs
public import RingCSP.Unif.SLevel
public import RingCSP.Rcsp.SqrtParams

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

private theorem SPPadBound_firstTrue_le (p : ℕ → Bool) (N : ℕ) : firstTrue p N ≤ N := by
  unfold firstTrue
  cases h : (List.range N).find? p with
  | none => simp
  | some i =>
    have := List.mem_range.1 (List.mem_of_find?_eq_some h)
    simp; omega

private theorem SPPadBound_firstTrue_false (p : ℕ → Bool) (N : ℕ) :
    ∀ i < firstTrue p N, p i = false := by
  intro i hi
  unfold firstTrue at hi
  cases h : (List.range N).find? p with
  | none =>
    rw [h] at hi
    have := List.find?_eq_none.1 h i (List.mem_range.2 (by simpa using hi))
    simpa using this
  | some k =>
    rw [h] at hi
    simp only [Option.getD_some] at hi
    rw [List.find?_range_eq_some] at h
    have := h.2.2 i hi
    simpa using this

private theorem SPPadBound_prod_le_one (l : List ℕ) (h : l.foldr max 1 ≤ 1) : l.prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, max_le_iff] at h
    simp only [List.prod_cons]
    have := ih h.2
    calc a * l.prod ≤ 1 * 1 := Nat.mul_le_mul h.1 this
      _ = 1 := by norm_num

private theorem SPPadBound_one_le_foldr (l : List ℕ) : 1 ≤ l.foldr max 1 := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons]; exact le_max_of_le_right ih

/-- **P08.** -/
theorem padTop_le (x0 cp : ℕ) (hx : 1 ≤ x0) : ∃ a d : ℕ, ∀ (sd : SData) (j : ℕ),
    jSel x0 sd = some j → 2 ^ (cp * lam0 x0 (j - 1)) ≤ a * (Nat.log 2 (Dtot sd) + 2) ^ d := by
  refine ⟨2 ^ (cp * lam0 x0 1), cp * 2 ^ (2 * x0), ?_⟩
  intro sd j hj
  set L := Nat.log 2 (Dtot sd) with hL
  have hpos : 1 ≤ (L + 2) ^ (cp * 2 ^ (2 * x0)) := Nat.one_le_pow _ _ (by omega)
  -- small `j`: constant bound
  have hsmall : j ≤ 2 → 2 ^ (cp * lam0 x0 (j - 1)) ≤ 2 ^ (cp * lam0 x0 1) *
      (L + 2) ^ (cp * 2 ^ (2 * x0)) := by
    intro h2
    have h1 : 2 ^ (cp * lam0 x0 (j - 1)) ≤ 2 ^ (cp * lam0 x0 1) := by
      apply Nat.pow_le_pow_right (by norm_num)
      apply Nat.mul_le_mul_left
      unfold lam0
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 ^ (cp * lam0 x0 (j - 1)) ≤ 2 ^ (cp * lam0 x0 1) := h1
      _ = 2 ^ (cp * lam0 x0 1) * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hpos
  unfold jSel at hj
  split_ifs at hj with h0
  simp only [Option.some.injEq] at hj
  set p : ℕ → Bool := fun i => levLt sd (RingCSP.Rcsp.Khat x0 (i + 1)) with hp
  set N := Nat.size (Nat.size (Dtot sd)) + 1 with hN
  have hjN : j ≤ N := hj ▸ SPPadBound_firstTrue_le p N
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · exact hsmall (by omega)
  have hpf : p (j - 1) = false := SPPadBound_firstTrue_false p N (j - 1) (by omega)
  simp only [hp, levLt, Nat.sub_add_cancel hj0, decide_eq_false_iff_not, not_lt] at hpf
  set K := Khat x0 j with hK
  have hM1 : 1 ≤ Dmax sd := SPPadBound_one_le_foldr _
  rcases Nat.lt_or_ge (Dmax sd) 2 with hM | hM
  · -- `Dmax = 1`: `Dtot ≤ 1`, so `j ≤ 2`
    have hD : Dtot sd ≤ 1 := SPPadBound_prod_le_one _ (by unfold Dmax at hM; omega)
    have hs1 : Nat.size (Dtot sd) ≤ 1 := Nat.size_le.2 (by omega)
    have hs2 : Nat.size (Nat.size (Dtot sd)) ≤ 1 := Nat.size_le.2 (by omega)
    exact hsmall (by omega)
  · -- `Dmax ≥ 2`: `K^30 < L + 1`
    have hKL : K ^ 30 < L + 1 := by
      by_contra hc
      push Not at hc
      rw [min_eq_right hc] at hpf
      have h1 : Dtot sd < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : 2 ^ (L + 1) ≤ Dmax sd ^ (L + 1) := Nat.pow_le_pow_left hM _
      omega
    have hK2 : 2 ^ (2 ^ (j - 1)) ≤ L + 2 := by
      have hk : 2 ^ (j - 1) ≤ kk x0 j := by
        have := kk_lower x0 j
        have h3 : 2 ^ (j - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4 : 2 ^ j ≤ x0 * 2 ^ j := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have h5 : 2 ^ (2 ^ (j - 1)) ≤ K := by
        rw [hK, Khat_eq]; exact Nat.pow_le_pow_right (by norm_num) hk
      have h6 : K ≤ K ^ 30 := Nat.le_self_pow (by norm_num) _
      omega
    have heq : cp * lam0 x0 (j - 1) = 2 ^ (j - 1) * (cp * 2 ^ (2 * x0)) := by
      unfold lam0; rw [pow_add]; ring
    rw [heq, pow_mul]
    calc (2 ^ 2 ^ (j - 1)) ^ (cp * 2 ^ (2 * x0)) ≤ (L + 2) ^ (cp * 2 ^ (2 * x0)) :=
          Nat.pow_le_pow_left hK2 _
      _ = 1 * (L + 2) ^ (cp * 2 ^ (2 * x0)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.one_le_two_pow)

end RingCSP.UnifSeg
