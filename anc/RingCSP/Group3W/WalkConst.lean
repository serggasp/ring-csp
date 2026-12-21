module

public import RingCSP.Group3W.WalkTime
public import RingCSP.Main.ConstArith

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSP.Front RingCSP.Main UniformInK

/-- **Constant precision.** For every `ε > 0` a constant precision `s₀` makes the weighted walk
take `2^{ε p + O(1)}` steps whenever `n ≤ p` and `|Ct| ≤ p`. -/
theorem walkTW_const (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ s₀ : ℕ, s0U k ≤ s₀ ∧ ∃ K : ℝ, ∀ (n p : ℕ) (ψ Ct : RCNF), n ≤ p → Ct.length ≤ p →
      (∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n) → CtOK k n Ct →
      (walkTW k s₀ n ψ Ct : ℝ) + 2 ≤ 2 ^ (ε * p + K) := by
  obtain ⟨c₃, hc₃, hW⟩ := walkTW_le
  set m : ℕ := ⌈4 / ε⌉₊ with hm
  set s₀ : ℕ := s0U k + Nat.clog 2 m with hs₀
  set γ : ℕ := 2 ^ betaU k s₀ + 1 with hγ
  obtain ⟨C₁, hC₁⟩ := leafExp_le_eps c₃ k γ (ε / 2) (by positivity)
  refine ⟨s₀, Nat.le_add_right _ _, |C₁| + c₃ + 2, ?_⟩
  intro n p ψ Ct hnp hCt hψ hCtOK
  have hpow : 4 / ε ≤ (2 : ℝ) ^ s₀ := by
    have h1 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
    have h2 : 2 ^ Nat.clog 2 m ≤ 2 ^ s₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (4 / ε) ≤ (m : ℝ) := Nat.le_ceil _
    have h4 : (m : ℝ) ≤ ((2 ^ s₀ : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
    push_cast at h4; linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hnpR : (n : ℝ) ≤ p := by exact_mod_cast hnp
  have hq : (((n / 2 ^ s₀ : ℕ) : ℝ)) ≤ ε / 4 * p := by
    have h1 : (((n / 2 ^ s₀ : ℕ) : ℝ)) ≤ ((n : ℕ) : ℝ) / ((2 ^ s₀ : ℕ) : ℝ) :=
      Nat.cast_div_le
    have hp : (0 : ℝ) < (2 : ℝ) ^ s₀ := by positivity
    push_cast at h1
    have h2 : (n : ℝ) / (2 : ℝ) ^ s₀ ≤ ε / 4 * p := by
      rw [div_le_iff₀ hp]
      have : (1 : ℝ) ≤ ε / 4 * (2 : ℝ) ^ s₀ := by
        rw [div_le_iff₀ hε] at hpow; linarith
      nlinarith
    linarith
  have hE := hC₁ p
  have hle : 2 ^ betaU k s₀ * n + Ct.length ≤ γ * p := by
    rw [hγ, add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hnp) hCt
  have hmono := leafExp_mono c₃ hc₃.le k hk hle
  have hTle := hW k s₀ n ψ Ct hk (Nat.le_add_right _ _) hψ hCtOK
  set Y : ℝ := ε * p + |C₁| + c₃ with hY
  have hTY : (walkTW k s₀ n ψ Ct : ℝ) ≤ (2 : ℝ) ^ Y := by
    refine hTle.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have := le_abs_self C₁
    have : 0 ≤ ε * p := by positivity
    rw [hY]; nlinarith
  have hY0 : 0 ≤ Y := by positivity
  have h1Y : 1 ≤ (2 : ℝ) ^ Y := Real.one_le_rpow (by norm_num) hY0
  have heq : (2 : ℝ) ^ (ε * p + (|C₁| + c₃ + 2)) = (2 : ℝ) ^ Y * 4 := by
    rw [show ε * p + (|C₁| + c₃ + 2) = Y + 2 by rw [hY]; ring,
      Real.rpow_add (by norm_num)]
    norm_num
  rw [heq]; linarith

end RingCSP.Group3W
