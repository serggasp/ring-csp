module

public import RingCSP.OS.Defs

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify RingCSPSpecSpace2

theorem polyR_mono {c c' e e' : ℕ} (hc : c ≤ c') (he : e ≤ e') {x : ℝ} (hx : 0 ≤ x) :
    polyR c e x ≤ polyR c' e' x := by
  unfold polyR
  have h1 : (1 : ℝ) ≤ x + 1 := by linarith
  have h2 : (x + 1) ^ e ≤ (x + 1) ^ e' := pow_le_pow_right₀ h1 he
  have h3 : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h4 : (0 : ℝ) ≤ (x + 1) ^ e := by positivity
  have h5 : (0 : ℝ) ≤ c' := by positivity
  calc (c : ℝ) * (x + 1) ^ e ≤ (c' : ℝ) * (x + 1) ^ e := mul_le_mul_of_nonneg_right h3 h4
    _ ≤ (c' : ℝ) * (x + 1) ^ e' := mul_le_mul_of_nonneg_left h2 h5

/-- `geo j x ≤ j (x + 1)^j`. -/
theorem FinalArith_geo_le (j x : ℕ) : geo j x ≤ j * (x + 1) ^ j := by
  induction j with
  | zero => simp [geo]
  | succ j ih =>
    have h1 : x ^ j ≤ (x + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ x) j
    have h2 : (x + 1) ^ j ≤ (x + 1) ^ (j + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ j)
    have h3 : (j + 1) * (x + 1) ^ j ≤ (j + 1) * (x + 1) ^ (j + 1) := Nat.mul_le_mul_left _ h2
    simp only [geo]
    nlinarith

/-- `Cc k M ≤ 4 k (3M + 1)^k`. -/
theorem FinalArith_Cc_le (k M : ℕ) : Cc k M ≤ 4 * k * (3 * M + 1) ^ k := by
  unfold Cc
  have h1 : geo (k - 1) (3 * M) ≤ (k - 1) * (3 * M + 1) ^ (k - 1) := FinalArith_geo_le _ _
  have h2 : (3 * M + 1) ^ (k - 1) ≤ (3 * M + 1) ^ k :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le k 1)
  have h3 : (k - 1) * (3 * M + 1) ^ (k - 1) ≤ k * (3 * M + 1) ^ k :=
    Nat.mul_le_mul (Nat.sub_le k 1) h2
  nlinarith

theorem final_arith (k c₀ : ℕ) (hk : 2 ≤ k) : ∃ c e : ℕ, ∀ n p q M : ℕ, 1 ≤ p → p ≤ q →
    (M : ℝ) ≤ c₀ * oaiOrder p q → ((Cc k M * n + 1 : ℕ) : ℝ) ≤ oaiD c e n p q := by
  refine ⟨4 * k * (12 * c₀ + 1) ^ k + 1, 2 * k + 1, ?_⟩
  intro n p q M hp hpq hM
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (q : ℝ) / p := ⟨_, rfl⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have hs1 : 1 ≤ s := by
    rw [hs, le_div_iff₀ hp']; linarith
  have hs0 : 0 ≤ s := by linarith
  have h2s : 2 * (q : ℝ) / p = 2 * s := by rw [hs]; ring
  have hord : oaiOrder p q = s * Real.logb 2 (2 * s) := by
    unfold oaiOrder; rw [h2s, hs]
  have hlog : Real.logb 2 (2 * s) ≤ 4 * s := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * s)
    have h2 := Real.log_two_gt_d9
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 h2.le)]
  have hMs : (M : ℝ) ≤ 4 * c₀ * s ^ 2 := by
    rw [hord] at hM
    have h1 : (c₀ : ℝ) * (s * Real.logb 2 (2 * s)) ≤ c₀ * (s * (4 * s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hs0) (Nat.cast_nonneg _)
    nlinarith
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
  have h3M : (3 * (M : ℝ) + 1) ≤ (12 * c₀ + 1) * s ^ 2 := by
    nlinarith [(Nat.cast_nonneg c₀ : (0 : ℝ) ≤ c₀)]
  have hCc : ((Cc k M : ℕ) : ℝ) ≤ 4 * (k : ℝ) * (3 * (M : ℝ) + 1) ^ k := by
    exact_mod_cast FinalArith_Cc_le k M
  have hpow : (3 * (M : ℝ) + 1) ^ k ≤ ((12 * c₀ + 1) * s ^ 2) ^ k :=
    pow_le_pow_left₀ (by positivity) h3M k
  have hD : ((12 * c₀ + 1) * s ^ 2) ^ k = (12 * (c₀ : ℝ) + 1) ^ k * s ^ (2 * k) := by
    rw [mul_pow, ← pow_mul, mul_comm 2 k]
  set A : ℝ := 4 * (k : ℝ) * (12 * (c₀ : ℝ) + 1) ^ k with hA
  have hA0 : 0 ≤ A := by positivity
  have hCc2 : ((Cc k M : ℕ) : ℝ) ≤ A * s ^ (2 * k) := by
    have : 4 * (k : ℝ) * (3 * (M : ℝ) + 1) ^ k ≤ 4 * (k : ℝ) * ((12 * (c₀ : ℝ) + 1) ^ k * s ^ (2 * k)) :=
      mul_le_mul_of_nonneg_left (hpow.trans hD.le) (by positivity)
    rw [hA]; linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n : ℝ) + s + 1 := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnx : (n : ℝ) ≤ x := by rw [hx]; linarith
  have hsx : s ≤ x := by rw [hx]; linarith
  have hx1 : 1 ≤ x := by rw [hx]; linarith
  have hs2k : s ^ (2 * k) ≤ x ^ (2 * k) := pow_le_pow_left₀ hs0 hsx _
  have hx2k : 1 ≤ x ^ (2 * k + 1) := one_le_pow₀ hx1
  have hxpow : x ^ (2 * k + 1) = x ^ (2 * k) * x := pow_succ x (2 * k)
  have hterm : ((Cc k M : ℕ) : ℝ) * n ≤ A * x ^ (2 * k + 1) := by
    have h1 : ((Cc k M : ℕ) : ℝ) * n ≤ (A * s ^ (2 * k)) * x :=
      mul_le_mul hCc2 hnx hn0 (by positivity)
    have h2 : (A * s ^ (2 * k)) * x ≤ (A * x ^ (2 * k)) * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2k hA0) (by linarith)
    rw [hxpow]; linarith [mul_assoc A (x ^ (2 * k)) x]
  have hgoal : ((Cc k M * n + 1 : ℕ) : ℝ) = ((Cc k M : ℕ) : ℝ) * n + 1 := by push_cast; ring
  rw [hgoal]
  unfold oaiD polyR
  have hc : ((4 * k * (12 * c₀ + 1) ^ k + 1 : ℕ) : ℝ) = A + 1 := by
    rw [hA]; push_cast; ring
  rw [hc, ← hs]
  have hxe : (n : ℝ) + s + 1 = x := hx.symm
  rw [show (n : ℝ) + s + 1 = x from hxe]
  nlinarith

end RingCSP.OS
