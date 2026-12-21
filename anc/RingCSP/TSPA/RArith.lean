module

public import RingCSP.TSPA.Defs

@[expose] public section

namespace RingCSP.TSPA

open RingCSPSpecCont RingCSPSpecHamSparse RingCSP.Cont

theorem RArith_log_ge {n : ℕ} (hn : 4 ≤ n) : 2 ≤ Nat.log 2 n := by
  have h := Nat.log_mono_right (b := 2) hn
  have h4 : Nat.log 2 4 = 2 := by
    have := Nat.log_pow (b := 2) (by norm_num) 2
    simpa using this
  omega

theorem aS_pos (n : ℕ) : 1 ≤ aS n := by
  unfold aS
  exact le_max_left _ _

theorem RArith_aS_zero : aS 0 = 1 := by
  simp [aS]

theorem RArith_div_le (n s : ℕ) (hs : 1 ≤ s) (hn : n = 0 → s = 1) : (n + s - 1) / s ≤ n := by
  apply Nat.div_le_of_le_mul
  rcases Nat.eq_zero_or_pos n with h | h
  · have hs1 := hn h
    subst h
    subst hs1
    simp
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have e : n + (t + 1) - 1 = n + t := by omega
    rw [e]
    have h1 : 1 ≤ n := h
    nlinarith [Nat.mul_le_mul_left t h1]

theorem rA_le (n : ℕ) : rA n ≤ n := by
  unfold rA
  exact RArith_div_le n (aS n) (aS_pos n) (fun h => by subst h; exact RArith_aS_zero)

theorem rA_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ rA n := by
  unfold rA
  exact Nat.div_pos (by have := aS_pos n; omega) (aS_pos n)

theorem RArith_ceil (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (n + (n + s - 1) / s - 1) / ((n + s - 1) / s) ≤ s := by
  have hdm := Nat.div_add_mod (n + s - 1) s
  have hlt := Nat.mod_lt (n + s - 1) (show 0 < s by omega)
  have hr1 : 1 ≤ (n + s - 1) / s := Nat.div_pos (by omega) (by omega)
  generalize hr : (n + s - 1) / s = r at *
  have hsr : n ≤ s * r := by omega
  have hlt' : (n + r - 1) / r < s + 1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    have e : (s + 1) * r = s * r + r := by ring
    rw [e]
    omega
  omega

/-- `⌈n / r⌉ ≤ s` for `r = ⌈n / s⌉`. -/
theorem ceil_rA_le {n : ℕ} (hn : 1 ≤ n) : (n + rA n - 1) / rA n ≤ aS n := by
  unfold rA
  exact RArith_ceil n (aS n) hn (aS_pos n)

/-- The degree bound of ALSX at `r = rA n` is at most `tDeg n = (⌊log₂ n⌋ + 1)^4` (`n ≥ 4`). -/
theorem alsxD_rA_le {n : ℕ} (hn : 4 ≤ n) : alsxD n (rA n) ≤ tDeg n := by
  have hL := RArith_log_ge hn
  have hq := ceil_rA_le (n := n) (by omega)
  have hsdef : aS n = (Nat.log 2 n + 1) ^ 2 / 6 := by
    unfold aS
    apply max_eq_right
    exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by nlinarith)
  have h6 : 6 * aS n ≤ (Nat.log 2 n + 1) ^ 2 := by
    rw [hsdef]
    have := Nat.div_mul_le_self ((Nat.log 2 n + 1) ^ 2) 6
    omega
  have hq2 : ((n + rA n - 1) / rA n) ^ 2 ≤ (aS n) ^ 2 := Nat.pow_le_pow_left hq 2
  unfold alsxD tDeg
  calc 36 * ((n + rA n - 1) / rA n) ^ 2 ≤ 36 * (aS n) ^ 2 := Nat.mul_le_mul_left 36 hq2
    _ = (6 * aS n) ^ 2 := by ring
    _ ≤ ((Nat.log 2 n + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h6 2
    _ = (Nat.log 2 n + 1) ^ 4 := by ring

/-- `r = O(n / log² n)`: `r (⌊log₂ n⌋ + 1)² ≤ 12 n + 2 (⌊log₂ n⌋ + 1)²`. -/
theorem rA_mul_le (n : ℕ) : rA n * (Nat.log 2 n + 1) ^ 2 ≤ 12 * n + 2 * (Nat.log 2 n + 1) ^ 2 := by
  have hs := aS_pos n
  rcases Nat.lt_or_ge (Nat.log 2 n + 1) 3 with hL | hL
  · have hL2 : (Nat.log 2 n + 1) ^ 2 ≤ 9 := by nlinarith
    have hs1 : aS n = 1 := by
      unfold aS
      apply max_eq_left
      omega
    have hr : rA n = n := by
      unfold rA
      rw [hs1]
      simp
    rw [hr]
    nlinarith
  · have hsdef : aS n = (Nat.log 2 n + 1) ^ 2 / 6 := by
      unfold aS
      apply max_eq_right
      exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by nlinarith)
    have h6 : 6 * aS n ≤ (Nat.log 2 n + 1) ^ 2 := by
      rw [hsdef]
      have := Nat.div_mul_le_self ((Nat.log 2 n + 1) ^ 2) 6
      omega
    have hlt6 : (Nat.log 2 n + 1) ^ 2 < 6 * aS n + 6 := by
      rw [hsdef]
      have h1 := Nat.div_add_mod ((Nat.log 2 n + 1) ^ 2) 6
      have h2 := Nat.mod_lt ((Nat.log 2 n + 1) ^ 2) (show 6 > 0 by norm_num)
      omega
    have hL11 : (Nat.log 2 n + 1) ^ 2 ≤ 11 * aS n := by omega
    have hrs : rA n * aS n ≤ n + aS n - 1 := by
      unfold rA
      exact Nat.div_mul_le_self _ _
    have h1 : rA n * (Nat.log 2 n + 1) ^ 2 ≤ rA n * (11 * aS n) :=
      Nat.mul_le_mul_left _ hL11
    have h2 : rA n * (11 * aS n) = 11 * (rA n * aS n) := by ring
    omega

end RingCSP.TSPA
