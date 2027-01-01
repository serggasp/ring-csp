module

public import RingCSP.Value.VDefs

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

private theorem FinalArith_arith (C q e' : ℕ) : ∃ e : ℕ, ∀ X L t Sz : ℕ, 2 ≤ X → L ≤ X →
    t ≤ X ^ e' → Sz ≤ X ^ e' →
    C * (q * (t + 1) * (L + Sz + 1) ^ q + L + 1) ^ 2 ≤ X ^ e := by
  set K := C * (q * 3 ^ q + 2) ^ 2 with hK
  refine ⟨(e' + 1) * (K + 2 * q + 2), fun X L t Sz hX hL ht hSz => ?_⟩
  set Y := X ^ (e' + 1) with hY
  have hXY : X ≤ Y := Nat.le_self_pow (by omega) X
  have hX1 : 1 ≤ X := by omega
  have hY1 : X ^ e' ≤ Y := Nat.pow_le_pow_right hX1 (by omega)
  have hY2 : 2 ≤ Y := le_trans hX hXY
  have h1 : t + 1 ≤ Y := by
    have : X ^ e' * 2 ≤ Y := by
      rw [hY, pow_succ]; exact Nat.mul_le_mul_left _ hX
    have : 1 ≤ X ^ e' := Nat.one_le_pow _ _ (by omega)
    omega
  have h2 : L + Sz + 1 ≤ 3 * Y := by omega
  have h3 : (L + Sz + 1) ^ q ≤ 3 ^ q * Y ^ q := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left h2 q
  have h4 : q * (t + 1) * (L + Sz + 1) ^ q ≤ q * 3 ^ q * Y ^ (q + 1) := by
    calc q * (t + 1) * (L + Sz + 1) ^ q ≤ q * Y * (3 ^ q * Y ^ q) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h3
      _ = q * 3 ^ q * Y ^ (q + 1) := by ring
  have hYq : Y ≤ Y ^ (q + 1) := Nat.le_self_pow (by omega) Y
  have h5 : q * (t + 1) * (L + Sz + 1) ^ q + L + 1 ≤ (q * 3 ^ q + 2) * Y ^ (q + 1) := by
    nlinarith
  have h6 : C * (q * (t + 1) * (L + Sz + 1) ^ q + L + 1) ^ 2 ≤ K * Y ^ (2 * q + 2) := by
    calc _ ≤ C * ((q * 3 ^ q + 2) * Y ^ (q + 1)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 2)
      _ = K * Y ^ (2 * q + 2) := by rw [hK]; ring
  have h7 : K ≤ Y ^ K := by
    calc K ≤ 2 ^ K := (Nat.lt_two_pow_self).le
      _ ≤ Y ^ K := Nat.pow_le_pow_left hY2 K
  calc _ ≤ K * Y ^ (2 * q + 2) := h6
    _ ≤ Y ^ K * Y ^ (2 * q + 2) := Nat.mul_le_mul_right _ h7
    _ = X ^ ((e' + 1) * (K + 2 * q + 2)) := by rw [hY, ← pow_add, ← pow_mul]; ring_nf

/-- **V18.** `c₀` depends only on the machine constants `C, q, e'` and on `c`. -/
theorem final_arith (C q e' : ℕ) (c : ℝ) (hc : 0 < c) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ Cl : ℕ,
    ∃ c' e : ℕ, ∀ (Λ X t Sz : ℕ) (ρ : ℝ), 0 ≤ ρ → 1 ≤ Λ →
      (Λ : ℝ) ≤ Cl * (2 : ℝ) ^ ((c + 1) * ρ) →
      t ≤ (Λ * (X + 1)) ^ e' → Sz ≤ (Λ * (X + 1)) ^ e' →
      C * (q * (t + 1) * (X + Sz + 1) ^ q + X + 1) ^ 2 ≤
        c' * ⌈(2 : ℝ) ^ (c₀ * ρ)⌉₊ + c' * (X + 1) ^ e := by
  obtain ⟨e0, har⟩ := FinalArith_arith C q e'
  set E := e0 + 1 with hE
  refine ⟨2 * E * (c + 1), by positivity, fun Cl => ⟨2 ^ E * (Cl ^ (2 * E) + 1), 2 * E,
    fun Λ X t Sz ρ hρ hΛ hΛr ht hSz => ?_⟩⟩
  set Y := 2 * (Λ * (X + 1)) with hY
  have hm1 : 1 ≤ Λ * (X + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hY2 : 2 ≤ Y := by omega
  have hXY : X ≤ Y := by nlinarith
  have hpe : (Λ * (X + 1)) ^ e' ≤ Y ^ e' := Nat.pow_le_pow_left (by omega) e'
  have h1 := har Y X t Sz hY2 hXY (ht.trans hpe) (hSz.trans hpe)
  have h2 : Y ^ e0 ≤ Y ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : Y ^ E ≤ 2 ^ E * (Λ ^ (2 * E) + (X + 1) ^ (2 * E)) := by
    rw [hY, mul_pow, mul_pow, mul_comm 2 E, pow_mul, pow_mul]
    apply Nat.mul_le_mul_left
    generalize Λ ^ E = a
    generalize (X + 1) ^ E = b
    rcases le_total a b with h | h
    · have := Nat.mul_le_mul_right b h
      nlinarith
    · have := Nat.mul_le_mul_left a h
      nlinarith
  -- real part
  have hΛ2 : ((Λ ^ (2 * E) : ℕ) : ℝ) ≤ (Cl : ℝ) ^ (2 * E) * ⌈(2 : ℝ) ^ (2 * E * (c + 1) * ρ)⌉₊ := by
    push_cast
    have h0 : (0 : ℝ) ≤ Λ := by positivity
    calc (Λ : ℝ) ^ (2 * E) ≤ ((Cl : ℝ) * (2 : ℝ) ^ ((c + 1) * ρ)) ^ (2 * E) :=
          pow_le_pow_left₀ h0 hΛr _
      _ = (Cl : ℝ) ^ (2 * E) * (2 : ℝ) ^ (2 * E * (c + 1) * ρ) := by
          rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((c + 1) * ρ)), ← Real.rpow_mul (by norm_num)]
          congr 2; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have hΛ3 : Λ ^ (2 * E) ≤ Cl ^ (2 * E) * ⌈(2 : ℝ) ^ (2 * E * (c + 1) * ρ)⌉₊ := by
    exact_mod_cast hΛ2
  have hceil : 1 ≤ ⌈(2 : ℝ) ^ (2 * E * (c + 1) * ρ)⌉₊ := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h0
    rw [Nat.ceil_eq_zero] at h0
    have : 0 < (2 : ℝ) ^ (2 * E * (c + 1) * ρ) := by positivity
    linarith
  set N := ⌈(2 : ℝ) ^ (2 * E * (c + 1) * ρ)⌉₊
  calc _ ≤ Y ^ e0 := h1
    _ ≤ 2 ^ E * (Λ ^ (2 * E) + (X + 1) ^ (2 * E)) := h2.trans h3
    _ ≤ 2 ^ E * (Cl ^ (2 * E) * N + (X + 1) ^ (2 * E)) := by
        apply Nat.mul_le_mul_left; omega
    _ ≤ 2 ^ E * (Cl ^ (2 * E) + 1) * N + 2 ^ E * (Cl ^ (2 * E) + 1) * (X + 1) ^ (2 * E) := by
        rw [mul_assoc, mul_assoc, ← Nat.mul_add]
        apply Nat.mul_le_mul_left
        generalize Cl ^ (2 * E) = B
        generalize (X + 1) ^ (2 * E) = P
        nlinarith

end RingCSP.Value
