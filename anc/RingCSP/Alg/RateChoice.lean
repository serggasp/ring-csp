module

public import RingCSP.Alg.NodeDefs
public import RingCSP.Rcsp.RateArith

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp

/-- The fold defining `jOf`: the last `j < n` with `128·12^j ≤ N` (or `0`). -/
private lemma jfold_inv (N n : ℕ) :
    ∃ r, (List.range n).foldl (fun acc j => if 128 * 12 ^ j ≤ N then j else acc) 0 = r ∧
      (∀ j < n, 128 * 12 ^ j ≤ N → j ≤ r) ∧ (r = 0 ∨ (r < n ∧ 128 * 12 ^ r ≤ N)) := by
  induction n with
  | zero => exact ⟨0, rfl, fun j hj => absurd hj (Nat.not_lt_zero _), Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨r, hr, h1, h2⟩ := ih
    by_cases hc : 128 * 12 ^ n ≤ N
    · refine ⟨n, ?_, ?_, Or.inr ⟨Nat.lt_succ_self n, hc⟩⟩
      · rw [List.range_succ, List.foldl_append, hr]; simp [hc]
      · intro j hj hcj
        omega
    · refine ⟨r, ?_, ?_, ?_⟩
      · rw [List.range_succ, List.foldl_append, hr]; simp [hc]
      · intro j hj hcj
        rcases (show j < n ∨ j = n by omega) with h | h
        · exact h1 j h hcj
        · subst h; exact absurd hcj hc
      · rcases h2 with h | ⟨h, hc'⟩
        · exact Or.inl h
        · exact Or.inr ⟨by omega, hc'⟩

/-- Characterisation of `jOf`: maximal among the `j` with `128·12^j ≤ N`, and itself such
a `j` unless it is `0`. -/
private lemma jOf_props (L B : ℕ) :
    (∀ j, 128 * 12 ^ j ≤ Nat.log 2 (L / B) → j ≤ jOf L B) ∧
      (jOf L B = 0 ∨ 128 * 12 ^ jOf L B ≤ Nat.log 2 (L / B)) := by
  obtain ⟨r, hr, h1, h2⟩ := jfold_inv (Nat.log 2 (L / B)) (Nat.size (Nat.log 2 (L / B)))
  have hJ : jOf L B = r := by unfold jOf; exact hr
  have hsz : ∀ j, 128 * 12 ^ j ≤ Nat.log 2 (L / B) → j < Nat.size (Nat.log 2 (L / B)) := by
    intro j hj
    by_contra hcon
    push_neg at hcon
    have h2j : Nat.log 2 (L / B) < 2 ^ j := Nat.size_le.1 hcon
    have hp : 2 ^ j ≤ 12 ^ j := Nat.pow_le_pow_left (by norm_num) j
    omega
  rw [hJ]
  refine ⟨fun j hj => ?_, ?_⟩
  · exact h1 j (hsz j hj) hj
  · rcases h2 with h | ⟨_, hc⟩
    · exact Or.inl h
    · exact Or.inr hc

/-- If `jOf L B ≠ 0` then `L/B ≠ 0` and `2^(128·12^j) ≤ L/B`. -/
private lemma jOf_pow_le_div {L B : ℕ}
    (hc : 128 * 12 ^ jOf L B ≤ Nat.log 2 (L / B)) : 2 ^ (128 * 12 ^ jOf L B) ≤ L / B := by
  have hne : L / B ≠ 0 := by
    intro hz
    rw [hz, Nat.log_zero_right] at hc
    have : 0 < 12 ^ jOf L B := by positivity
    omega
  exact (Nat.pow_le_pow_right (by norm_num) hc).trans (Nat.pow_log_le_self 2 hne)

theorem jOf_zero_of_lt (L B : ℕ) (h : Nat.log 2 (L / B) < 128) : jOf L B = 0 := by
  rcases (jOf_props L B).2 with h0 | hc
  · exact h0
  · exfalso
    have : 1 ≤ 12 ^ jOf L B := Nat.one_le_pow _ _ (by norm_num)
    omega

theorem jOf_spec (L B : ℕ) (h : 128 ≤ Nat.log 2 (L / B)) :
    128 * 12 ^ jOf L B ≤ Nat.log 2 (L / B) ∧ Nat.log 2 (L / B) < 128 * 12 ^ (jOf L B + 1) := by
  obtain ⟨hmax, hcase⟩ := jOf_props L B
  have hc : 128 * 12 ^ jOf L B ≤ Nat.log 2 (L / B) := by
    rcases hcase with h0 | hc
    · rw [h0]; simpa using h
    · exact hc
  refine ⟨hc, ?_⟩
  by_contra hcon
  push_neg at hcon
  have := hmax (jOf L B + 1) hcon
  omega

theorem le_jOf (L B j : ℕ) (h : 128 * 12 ^ j ≤ Nat.log 2 (L / B)) : j ≤ jOf L B :=
  (jOf_props L B).1 j h

theorem jOf_mono (L B L' B' : ℕ) (h : L / B ≤ L' / B') : jOf L B ≤ jOf L' B' := by
  have hN : Nat.log 2 (L / B) ≤ Nat.log 2 (L' / B') := Nat.log_mono_right h
  obtain ⟨_, h2⟩ := jOf_props L B
  rcases h2 with h0 | hc
  · rw [h0]; exact Nat.zero_le _
  · exact (jOf_props L' B').1 _ (hc.trans hN)

theorem Kseq_jOf_pow_le (L B : ℕ) : Kseq (jOf L B) ^ 16 ≤ max (2 ^ 128) (L / B) := by
  obtain ⟨_, hcase⟩ := jOf_props L B
  rcases hcase with h0 | hc
  · rw [h0]
    have : Kseq 0 ^ 16 ≤ 2 ^ 128 := by norm_num [Kseq]
    exact this.trans (le_max_left _ _)
  · have e : Kseq (jOf L B) ^ 16 = 2 ^ (128 * 12 ^ jOf L B) := by
      rw [Kseq_eq, ← pow_mul]; congr 1; ring
    rw [e]
    exact (jOf_pow_le_div hc).trans (le_max_right _ _)

theorem Kseq_jOf_le (L B : ℕ) : Kseq (jOf L B) ≤ 256 + L / B := by
  obtain ⟨_, hcase⟩ := jOf_props L B
  rcases hcase with h0 | hc
  · rw [h0]
    show (256:ℕ) ≤ 256 + L / B
    exact Nat.le_add_right _ _
  · have h1 : 1 ≤ 12 ^ jOf L B := Nat.one_le_pow _ _ (by norm_num)
    have h128 : 128 ≤ 128 * 12 ^ jOf L B := by omega
    have hbig : 2 ^ 128 ≤ L / B :=
      (Nat.pow_le_pow_right (by norm_num) h128).trans (jOf_pow_le_div hc)
    have hmax : max (2 ^ 128) (L / B) = L / B := max_eq_right hbig
    have hK := Kseq_jOf_pow_le L B
    rw [hmax] at hK
    exact ((Nat.le_self_pow (by norm_num) _).trans hK).trans (Nat.le_add_left _ _)

/-- `K_j^7 ≤ √ℓ` (for `ℓ ≥ 2^128`): the scan `2^{K_j^7}` is `2^{O(√ℓ)}`. -/
theorem Kseq_jOf_pow7_sq_le (L B : ℕ) : (Kseq (jOf L B) ^ 7) ^ 2 ≤ max (2 ^ 128) (L / B) := by
  have hpos : 0 < Kseq (jOf L B) := by rw [Kseq_eq]; positivity
  calc (Kseq (jOf L B) ^ 7) ^ 2 = Kseq (jOf L B) ^ 14 := by ring
    _ ≤ Kseq (jOf L B) ^ 16 := Nat.pow_le_pow_right hpos (by norm_num)
    _ ≤ max (2 ^ 128) (L / B) := Kseq_jOf_pow_le L B

theorem eseq_jOf_le (L B : ℕ) :
    eseq (jOf L B) * ((Nat.log 2 (L / B) : ℕ) : ℝ) ^ ((1 : ℝ) / 61) ≤ 0.6 := by
  have hN1536 : Nat.log 2 (L / B) < 1536 * 12 ^ jOf L B := by
    by_cases hN : Nat.log 2 (L / B) < 128
    · have : 1 ≤ 12 ^ jOf L B := Nat.one_le_pow _ _ (by norm_num)
      omega
    · have h := (jOf_spec L B (by omega)).2
      rw [pow_succ] at h
      omega
  have hcast : ((Nat.log 2 (L / B) : ℕ) : ℝ) ≤ 1536 * (12:ℝ) ^ jOf L B := by
    have : ((Nat.log 2 (L / B) : ℕ) : ℝ) ≤ ((1536 * 12 ^ jOf L B : ℕ) : ℝ) := by
      exact_mod_cast hN1536.le
    push_cast at this; exact this
  have hx0 : (0:ℝ) ≤ ((Nat.log 2 (L / B) : ℕ) : ℝ) ^ ((1:ℝ) / 61) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx61 : (((Nat.log 2 (L / B) : ℕ) : ℝ) ^ ((1:ℝ) / 61)) ^ 61 =
      ((Nat.log 2 (L / B) : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hpow : ((0.96:ℝ) ^ jOf L B) ^ 61 = ((0.96:ℝ) ^ 61) ^ jOf L B := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h96 : (0.96:ℝ) ^ 61 ≤ 1 / 12 := by norm_num
  have hdec : ((0.96:ℝ) ^ 61) ^ jOf L B ≤ (1 / 12) ^ jOf L B :=
    pow_le_pow_left₀ (by norm_num) h96 _
  have hcancel : (1 / 12 : ℝ) ^ jOf L B * 12 ^ jOf L B = 1 := by
    rw [← mul_pow]; norm_num
  have hy61 : ((0.96:ℝ) ^ jOf L B * ((Nat.log 2 (L / B) : ℕ) : ℝ) ^ ((1:ℝ) / 61)) ^ 61 ≤ 1536 := by
    calc ((0.96:ℝ) ^ jOf L B * ((Nat.log 2 (L / B) : ℕ) : ℝ) ^ ((1:ℝ) / 61)) ^ 61
        = ((0.96:ℝ) ^ jOf L B) ^ 61 * ((Nat.log 2 (L / B) : ℕ) : ℝ) := by
          rw [mul_pow, hx61]
      _ = ((0.96:ℝ) ^ 61) ^ jOf L B * ((Nat.log 2 (L / B) : ℕ) : ℝ) := by rw [hpow]
      _ ≤ (1 / 12) ^ jOf L B * ((Nat.log 2 (L / B) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hdec (Nat.cast_nonneg _)
      _ ≤ (1 / 12) ^ jOf L B * (1536 * (12:ℝ) ^ jOf L B) :=
          mul_le_mul_of_nonneg_left hcast (by positivity)
      _ = 1536 := by
          rw [show (1 / 12 : ℝ) ^ jOf L B * (1536 * (12:ℝ) ^ jOf L B)
              = 1536 * ((1 / 12 : ℝ) ^ jOf L B * 12 ^ jOf L B) by ring, hcancel, mul_one]
  have hfin : (0.51 * ((0.96:ℝ) ^ jOf L B * ((Nat.log 2 (L / B) : ℕ) : ℝ) ^ ((1:ℝ) / 61))) ^ 61
      ≤ (0.6:ℝ) ^ 61 := by
    rw [mul_pow]
    have h51 : (0.51:ℝ) ^ 61 * 1536 ≤ 0.6 ^ 61 := by norm_num
    calc (0.51:ℝ) ^ 61 * ((0.96:ℝ) ^ jOf L B * ((Nat.log 2 (L / B) : ℕ) : ℝ) ^ ((1:ℝ) / 61)) ^ 61
        ≤ (0.51:ℝ) ^ 61 * 1536 := mul_le_mul_of_nonneg_left hy61 (by norm_num)
      _ ≤ (0.6:ℝ) ^ 61 := h51
  have hle : 0.51 * ((0.96:ℝ) ^ jOf L B * ((Nat.log 2 (L / B) : ℕ) : ℝ) ^ ((1:ℝ) / 61)) ≤ 0.6 :=
    le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hfin
  have hE := mul_le_mul_of_nonneg_right (eseq_le (jOf L B)) hx0
  nlinarith [hE, hle]

theorem scan_le (j : ℕ) : Kseq j ^ (Kseq j ^ 6) + 1 ≤ 2 ^ (Kseq j ^ 7) := by
  have hK : Kseq j = 2 ^ (8 * 12 ^ j) := Kseq_eq j
  have he : 8 * 12 ^ j < Kseq j := by rw [hK]; exact Nat.lt_two_pow_self
  have hpos : 0 < Kseq j := lt_of_le_of_lt (Nat.zero_le _) he
  have h6 : 0 < Kseq j ^ 6 := pow_pos hpos 6
  have h1 : Kseq j ^ (Kseq j ^ 6) = 2 ^ (8 * 12 ^ j * Kseq j ^ 6) := by
    rw [hK]; exact (pow_mul (2:ℕ) (8 * 12 ^ j) (((2:ℕ) ^ (8 * 12 ^ j)) ^ 6)).symm
  have key : 8 * 12 ^ j * Kseq j ^ 6 + 1 ≤ Kseq j ^ 7 := by
    have h3 : (8 * 12 ^ j + 1) * Kseq j ^ 6 ≤ Kseq j * Kseq j ^ 6 := Nat.mul_le_mul_right _ he
    have h4 : Kseq j * Kseq j ^ 6 = Kseq j ^ 7 := by ring
    have h5 : (8 * 12 ^ j + 1) * Kseq j ^ 6 = 8 * 12 ^ j * Kseq j ^ 6 + Kseq j ^ 6 := by ring
    omega
  rw [h1]
  calc 2 ^ (8 * 12 ^ j * Kseq j ^ 6) + 1
      ≤ 2 ^ (8 * 12 ^ j * Kseq j ^ 6) + 2 ^ (8 * 12 ^ j * Kseq j ^ 6) := by
        have := pow_pos (by norm_num : (0:ℕ) < 2) (8 * 12 ^ j * Kseq j ^ 6)
        omega
    _ = 2 ^ (8 * 12 ^ j * Kseq j ^ 6 + 1) := by ring
    _ ≤ 2 ^ (Kseq j ^ 7) := Nat.pow_le_pow_right (by norm_num) key

theorem natLog_div_le_logb (L B : ℕ) (hB : 0 < B) (h : 1 ≤ L / B) :
    ((Nat.log 2 (L / B) : ℕ) : ℝ) ≤ Real.logb 2 ((L : ℝ) / B) ∧
      Real.logb 2 ((L : ℝ) / B) < (Nat.log 2 (L / B) : ℕ) + 1 := by
  have hfl : ⌊(L : ℝ) / (B : ℝ)⌋₊ = L / B := Nat.floor_div_eq_div L B
  have hm0 : L / B ≠ 0 := Nat.one_le_iff_ne_zero.1 h
  have hlow : ((L / B : ℕ) : ℝ) ≤ (L : ℝ) / B := by
    have := Nat.floor_le (show (0:ℝ) ≤ (L:ℝ) / B by positivity)
    rwa [hfl] at this
  have hup : (L : ℝ) / B < ((L / B : ℕ) : ℝ) + 1 := by
    have := Nat.lt_floor_add_one ((L : ℝ) / B)
    rwa [hfl] at this
  have h1r : (1:ℝ) ≤ ((L / B : ℕ) : ℝ) := by exact_mod_cast h
  have hpos : (0:ℝ) < (L:ℝ) / B := by linarith
  have hA : 2 ^ Nat.log 2 (L / B) ≤ L / B := Nat.pow_log_le_self 2 hm0
  have hC : L / B < 2 ^ (Nat.log 2 (L / B) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  constructor
  · rw [Real.le_logb_iff_rpow_le one_lt_two hpos, Real.rpow_natCast]
    have : ((2 ^ Nat.log 2 (L / B) : ℕ) : ℝ) ≤ ((L / B : ℕ) : ℝ) := by exact_mod_cast hA
    push_cast at this
    linarith
  · rw [Real.logb_lt_iff_lt_rpow one_lt_two hpos]
    have h2r : ((L / B : ℕ) : ℝ) + 1 ≤ (2:ℝ) ^ (Nat.log 2 (L / B) + 1) := by
      have h2 : L / B + 1 ≤ 2 ^ (Nat.log 2 (L / B) + 1) := hC
      exact_mod_cast h2
    have e : (2:ℝ) ^ (((Nat.log 2 (L / B) : ℕ) : ℝ) + 1) = (2:ℝ) ^ (Nat.log 2 (L / B) + 1) := by
      rw [← Real.rpow_natCast]; norm_cast
    rw [e]
    linarith

end RingCSP.Alg
