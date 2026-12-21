module

public import RingCSP.Chrom.ChDefs

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private theorem FinalArith_nat (C q k e : ℕ) (N X m T S Λ : ℕ) (hN : 1 ≤ N) (hm : m ≤ X)
    (hΛ : Λ ≤ 2 * N)
    (hT : T ≤ (2 * m + 2) * ((Λ * (m + 2)) ^ e + 1) + 1)
    (hS : S ≤ (Λ * (m + 2)) ^ e + k * (X + 1) ^ k) :
    C * (q * (T + 1) * (X + S + 1) ^ q + X + 1) ^ 2 ≤
      (C * (6 * q * (k + 2) ^ q + 1) ^ 2 * 4 ^ (e * (2 * q + 2))) * N ^ (e * (2 * q + 2)) *
        (X + 1) ^ (2 + 2 * ((k + 1) * q) + e * (2 * q + 2)) := by
  set Y := X + 1 with hY
  have hY1 : 1 ≤ Y := by omega
  set B := (4 * N * Y) ^ e with hBdef
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by positivity)
  have hLB : (Λ * (m + 2)) ^ e ≤ B := by
    apply Nat.pow_le_pow_left
    have : m + 2 ≤ 2 * Y := by omega
    calc Λ * (m + 2) ≤ (2 * N) * (2 * Y) := Nat.mul_le_mul hΛ this
      _ = 4 * N * Y := by ring
  have hT' : T + 1 ≤ 6 * Y * B := by
    have h2 : (2 * m + 2) * ((Λ * (m + 2)) ^ e + 1) ≤ (2 * Y) * (B + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hYk : 1 ≤ Y ^ k := Nat.one_le_pow _ _ hY1
  have hS' : X + S + 1 ≤ (k + 2) * B * Y ^ (k + 1) := by
    have e1 : Y ≤ B * Y ^ (k + 1) := by
      rw [pow_succ]; nlinarith
    have e2 : B ≤ B * Y ^ (k + 1) := Nat.le_mul_of_pos_right _ (by positivity)
    have e3 : k * Y ^ k ≤ k * (B * Y ^ (k + 1)) := by
      apply Nat.mul_le_mul_left
      rw [pow_succ]
      calc Y ^ k = 1 * (Y ^ k * 1) := by ring
        _ ≤ B * (Y ^ k * Y) := Nat.mul_le_mul hB1 (Nat.mul_le_mul_left _ hY1)
    nlinarith
  set K := 6 * q * (k + 2) ^ q + 1
  have hin : q * (T + 1) * (X + S + 1) ^ q + X + 1 ≤ K * B ^ (q + 1) * Y ^ (1 + (k + 1) * q) := by
    have p1 : (X + S + 1) ^ q ≤ (k + 2) ^ q * B ^ q * Y ^ ((k + 1) * q) := by
      calc (X + S + 1) ^ q ≤ ((k + 2) * B * Y ^ (k + 1)) ^ q := Nat.pow_le_pow_left hS' q
        _ = _ := by rw [mul_pow, mul_pow, pow_mul Y (k + 1) q]
    have p2 : q * (T + 1) * (X + S + 1) ^ q ≤
        q * (6 * Y * B) * ((k + 2) ^ q * B ^ q * Y ^ ((k + 1) * q)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hT') p1
    have p3 : q * (6 * Y * B) * ((k + 2) ^ q * B ^ q * Y ^ ((k + 1) * q)) =
        (6 * q * (k + 2) ^ q) * B ^ (q + 1) * Y ^ (1 + (k + 1) * q) := by ring
    have p4 : Y ≤ B ^ (q + 1) * Y ^ (1 + (k + 1) * q) := by
      have : 1 ≤ B ^ (q + 1) := Nat.one_le_pow _ _ hB1
      have : Y ≤ Y ^ (1 + (k + 1) * q) := by
        calc Y = Y ^ 1 := (pow_one Y).symm
          _ ≤ _ := Nat.pow_le_pow_right hY1 (by omega)
      nlinarith
    have : K * B ^ (q + 1) * Y ^ (1 + (k + 1) * q) =
        (6 * q * (k + 2) ^ q) * B ^ (q + 1) * Y ^ (1 + (k + 1) * q) +
          B ^ (q + 1) * Y ^ (1 + (k + 1) * q) := by ring
    omega
  calc C * (q * (T + 1) * (X + S + 1) ^ q + X + 1) ^ 2
      ≤ C * (K * B ^ (q + 1) * Y ^ (1 + (k + 1) * q)) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin 2)
    _ = _ := by
        rw [hBdef]
        simp only [mul_pow, ← pow_mul]
        ring

private theorem FinalArith_ceil (a R : ℝ) (J : ℕ) (ha : 0 < a) (hR : 0 ≤ R) :
    ((⌈(2:ℝ) ^ (a * R)⌉₊ : ℕ) : ℝ) ^ J ≤ 2 ^ J * ⌈(2 : ℝ) ^ ((a * J + 1) * R)⌉₊ := by
  have h1 : (1:ℝ) ≤ (2:ℝ) ^ (a * R) := Real.one_le_rpow (by norm_num) (by positivity)
  have hN : ((⌈(2:ℝ) ^ (a * R)⌉₊ : ℕ) : ℝ) ≤ 2 * (2:ℝ) ^ (a * R) := by
    have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (2:ℝ) ^ (a * R) by positivity)
    linarith
  have hP : ((2:ℝ) ^ (a * R)) ^ J ≤ (2 : ℝ) ^ ((a * J + 1) * R) := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  calc ((⌈(2:ℝ) ^ (a * R)⌉₊ : ℕ) : ℝ) ^ J ≤ (2 * (2:ℝ) ^ (a * R)) ^ J :=
        pow_le_pow_left₀ (by positivity) hN J
    _ = 2 ^ J * ((2:ℝ) ^ (a * R)) ^ J := mul_pow _ _ _
    _ ≤ 2 ^ J * ⌈(2 : ℝ) ^ ((a * J + 1) * R)⌉₊ := by
        gcongr; exact hP.trans (Nat.le_ceil _)

/-- **H25.** -/
theorem final_arith (C q k e : ℕ) (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c' e' : ℕ, ∀ (X m T S Λ : ℕ) (R : ℝ), 0 ≤ R → m ≤ X →
      (Λ : ℝ) ≤ 2 * (2 : ℝ) ^ (A * (c + 1) * R) →
      T ≤ (2 * m + 2) * ((Λ * (m + 2)) ^ e + 1) + 1 →
      S ≤ (Λ * (m + 2)) ^ e + k * (X + 1) ^ k →
      C * (q * (T + 1) * (X + S + 1) ^ q + X + 1) ^ 2 ≤
        c' * ⌈(2 : ℝ) ^ (c₀ * R)⌉₊ * (X + 1) ^ e' := by
  set a := A * (c + 1) with ha_def
  have ha : 0 < a := by positivity
  set J := e * (2 * q + 2)
  refine ⟨a * J + 1, by positivity, C * (6 * q * (k + 2) ^ q + 1) ^ 2 * 4 ^ J * 2 ^ J,
    2 + 2 * ((k + 1) * q) + J, ?_⟩
  intro X m T S Λ R hR hm hΛ hT hS
  set N := ⌈(2:ℝ) ^ (a * R)⌉₊ with hNdef
  have h1 : (1:ℝ) ≤ (2:ℝ) ^ (a * R) := Real.one_le_rpow (by norm_num) (by positivity)
  have hN1 : 1 ≤ N := by
    rw [hNdef, Nat.one_le_ceil_iff]; linarith
  have hΛN : Λ ≤ 2 * N := by
    have : (Λ : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
      push_cast
      have := Nat.le_ceil ((2:ℝ) ^ (a * R))
      rw [← hNdef] at this
      linarith
    exact_mod_cast this
  have key := FinalArith_nat C q k e N X m T S Λ hN1 hm hΛN hT hS
  have hc : N ^ J ≤ 2 ^ J * ⌈(2 : ℝ) ^ ((a * J + 1) * R)⌉₊ := by
    have := FinalArith_ceil a R J ha hR
    rw [← hNdef] at this
    exact_mod_cast this
  calc _ ≤ _ := key
    _ ≤ C * (6 * q * (k + 2) ^ q + 1) ^ 2 * 4 ^ J *
          (2 ^ J * ⌈(2 : ℝ) ^ ((a * J + 1) * R)⌉₊) * (X + 1) ^ (2 + 2 * ((k + 1) * q) + J) := by
        gcongr
    _ = _ := by ring

end RingCSP.Chrom
