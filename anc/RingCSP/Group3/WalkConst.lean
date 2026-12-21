module

public import RingCSP.Group3.WalkTime
public import RingCSP.Main.ConstArith

@[expose] public section

namespace RingCSP.Group3

open Groundwork RingCSP.Front RingCSP.Main UniformInK

/-- **Group3-11.** For every `ε > 0` a constant precision `s₀` makes the walk on `b · n` variables
take `2^{ε n + O(1)}` steps. -/
theorem walk_const_time (k b : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ s₀ : ℕ, s0U k ≤ s₀ ∧ ∃ K : ℝ, ∀ (n : ℕ) (ψ : RCNF),
      (∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < b * n) →
      (walkTR k s₀ (b * n) ψ : ℝ) + 2 ≤ 2 ^ (ε * n + K) := by
  obtain ⟨c₃, hc₃, hW⟩ := walkTR_le
  set m : ℕ := ⌈4 * b / ε⌉₊ with hm
  set s₀ : ℕ := s0U k + Nat.clog 2 m with hs₀
  set γ : ℕ := 2 ^ betaU k s₀ * b with hγ
  obtain ⟨C₁, hC₁⟩ := leafExp_le_eps c₃ k γ (ε / 2) (by positivity)
  refine ⟨s₀, Nat.le_add_right _ _, |C₁| + c₃ + 2, ?_⟩
  intro n ψ hψ
  have hpow : 4 * b / ε ≤ (2 : ℝ) ^ s₀ := by
    have h1 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
    have h2 : 2 ^ Nat.clog 2 m ≤ 2 ^ s₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (4 * b / ε) ≤ (m : ℝ) := Nat.le_ceil _
    have h4 : (m : ℝ) ≤ ((2 ^ s₀ : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
    push_cast at h4; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hq : ((((b * n) / 2 ^ s₀ : ℕ) : ℝ)) ≤ ε / 4 * n := by
    have h1 : ((((b * n) / 2 ^ s₀ : ℕ) : ℝ)) ≤ ((b * n : ℕ) : ℝ) / ((2 ^ s₀ : ℕ) : ℝ) :=
      Nat.cast_div_le
    have hp : (0 : ℝ) < (2 : ℝ) ^ s₀ := by positivity
    push_cast at h1
    have h2 : (b : ℝ) * n / (2 : ℝ) ^ s₀ ≤ ε / 4 * n := by
      rw [div_le_iff₀ hp]
      have : (b : ℝ) ≤ ε / 4 * (2 : ℝ) ^ s₀ := by
        rw [div_le_iff₀ hε] at hpow; linarith
      nlinarith
    linarith
  have hE := hC₁ n
  have hγn : 2 ^ betaU k s₀ * (b * n) = γ * n := by rw [hγ, mul_assoc]
  have hTle := hW k s₀ (b * n) ψ hk (Nat.le_add_right _ _) hψ
  rw [hγn] at hTle
  set Y : ℝ := ε * n + |C₁| + c₃ with hY
  have hTY : (walkTR k s₀ (b * n) ψ : ℝ) ≤ (2 : ℝ) ^ Y := by
    refine hTle.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have := le_abs_self C₁
    rw [hY]; nlinarith
  have hY0 : 0 ≤ Y := by positivity
  have h1Y : 1 ≤ (2 : ℝ) ^ Y := Real.one_le_rpow (by norm_num) hY0
  have heq : (2 : ℝ) ^ (ε * n + (|C₁| + c₃ + 2)) = (2 : ℝ) ^ Y * 4 := by
    rw [show ε * n + (|C₁| + c₃ + 2) = Y + 2 by rw [hY]; ring,
      Real.rpow_add (by norm_num)]
    norm_num
  rw [heq]; linarith

end RingCSP.Group3
