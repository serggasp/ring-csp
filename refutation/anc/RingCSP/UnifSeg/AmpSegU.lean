module

public import RingCSP.UnifSeg.AmpSegArith
public import RingCSP.Unif.UZArith

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

/-- Pulling the factor `t+2` out of `costS (tC (…) ((t+2)x))` (copy of `UZArith_pull`). -/
private lemma AmpSegU_pull (F a g u L : ℕ) :
    F * (a * (g * ((u + 1) * L + 1) + 2) + 1 + 2) + 2 ≤
      (u + 1) * (F * (a * (g * (L + 1) + 2) + 1 + 2) + 2) := by
  have : (u + 1) * (F * (a * (g * (L + 1) + 2) + 1 + 2) + 2) =
      F * (a * (g * ((u + 1) * L + 1) + 2) + 1 + 2) + 2 +
        u * (F * a * g + 2 * F * a + 3 * F + 2) := by ring
  omega

private lemma AmpSegU_fac (N Kg cA u : ℕ) :
    N * (Kg + 1 + (u + 1) * cA) ≤ (u + 1) * ((Kg + 1) * (N * (cA + 1))) := by
  have : (u + 1) * ((Kg + 1) * (N * (cA + 1))) =
      N * (Kg + 1 + (u + 1) * cA) + N * ((u + 1) * Kg * cA + u * Kg + u) := by ring
  omega

set_option maxHeartbeats 800000 in
/-- **A04.** -/
theorem ampSegU_arith (c₀ : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (K g lam lam'' l0 n : ℕ) (e D ζ : ℝ),
    2 ≤ K → K ≤ g → 1 ≤ lam → 1 ≤ l0 → 0 ≤ e → e ≤ 1 → 0 ≤ D → 0 < ζ → ζ ≤ 1 / 32 →
    1 / (g : ℝ) ≤ ζ → (c₀ : ℝ) + 1 ≤ (g : ℝ) ^ 4 / K → n ≤ (2 * segLen lam l0) ^ c₀ →
    lam ≤ lam'' → ∀ t : ℕ,
      2 + n ^ (nSeg lam (segLen lam l0) * nRect g) * (K ^ g + 1 +
          costS K e D (lamC (WampS g lam l0 c₀) (Pamp g lam) g K ζ)
            (tC (WampS g lam l0 c₀) (Pamp g lam) g K ζ ((t + 2) * lineT g lam (c₀ + 1)))) ≤
        costS (g * g) ((1 / Real.sqrt 2 + 8 * ζ + qCl c₀ l0) * e + 4 / K + qCl c₀ l0)
          (C * (g : ℝ) ^ 4 * (D + 1)) lam'' t := by
  obtain ⟨CA, hCA1, hCA⟩ := amplifySeg_arith c₀
  refine ⟨CA + 2, by linarith, ?_⟩
  intro K g lam lam'' l0 n e D ζ hK hKg hlam hl0 he0 he1 hD hζ0 hζ hζg hc₀ hn hll t
  have hY := hCA K g lam l0 n e D ζ hK hKg hlam hl0 he0 he1 hD hζ0 hζ hζg hc₀ hn
  rw [card_rect] at hY
  set W := WampS g lam l0 c₀
  set P := Pamp g lam
  set L := lineT g lam (c₀ + 1)
  set lc := lamC W P g K ζ
  set cA := costS K e D lc (tC W P g K ζ L) with hcA
  set N := n ^ (nSeg lam (segLen lam l0) * nRect g) with hN
  set E := (1 / Real.sqrt 2 + 8 * ζ + qCl c₀ l0) * e + 4 / K + qCl c₀ l0 with hE
  -- step 1
  have h1 : costS K e D lc (tC W P g K ζ ((t + 2) * L)) ≤ (t + 2) * cA := by
    rw [hcA]
    unfold costS tC
    exact AmpSegU_pull _ _ g (t + 1) L
  -- step 2
  have h2 : 2 + N * (K ^ g + 1 + costS K e D lc (tC W P g K ζ ((t + 2) * L))) ≤
      2 + (t + 2) * ((K ^ g + 1) * (N * (cA + 1))) := by
    have : N * (K ^ g + 1 + (t + 2) * cA) ≤ (t + 2) * ((K ^ g + 1) * (N * (cA + 1))) :=
      AmpSegU_fac N (K ^ g) cA (t + 1)
    have h3 : N * (K ^ g + 1 + costS K e D lc (tC W P g K ζ ((t + 2) * L))) ≤
        N * (K ^ g + 1 + (t + 2) * cA) := Nat.mul_le_mul_left _ (by omega)
    omega
  -- real facts
  have hg2 : 2 ≤ g := le_trans hK hKg
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg2
  have hlR : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hllR : (lam : ℝ) ≤ lam'' := by exact_mod_cast hll
  have hφ1 : (1 : ℝ) ≤ phi (lam : ℝ) := one_le_phi hlR
  have hφm : phi (lam : ℝ) ≤ phi (lam'' : ℝ) := phi_mono hlR hllR
  have hKpos : (0 : ℝ) < K := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hE0 : 0 ≤ E := by
    rw [hE]
    have : 0 ≤ 1 / Real.sqrt 2 := by positivity
    have : 0 ≤ 4 / (K : ℝ) := by positivity
    have : 0 ≤ qCl c₀ l0 := qCl_nonneg c₀ l0
    have : 0 ≤ (1 / Real.sqrt 2 + 8 * ζ + qCl c₀ l0) * e := by
      apply mul_nonneg _ he0
      linarith
    linarith
  -- K^g + 1 ≤ 2^(g*g+1)
  have hKg1 : K ^ g + 1 ≤ 2 ^ (g * g + 1) := by
    have a1 : K ^ g ≤ g ^ g := Nat.pow_le_pow_left hKg g
    have a2 : g ^ g ≤ (2 ^ g) ^ g := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le g
    rw [← pow_mul] at a2
    have a3 : 1 ≤ 2 ^ (g * g) := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  set B : ℝ := 2 * (g : ℝ) ^ 4 * (D + 1) * phi (lam : ℝ) with hB
  have hKgB : ((K ^ g + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ B := by
    have c1 : ((K ^ g + 1 : ℕ) : ℝ) ≤ ((2 ^ (g * g + 1) : ℕ) : ℝ) := by exact_mod_cast hKg1
    refine c1.trans ?_
    rw [show ((2 ^ (g * g + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (((g * g + 1 : ℕ) : ℝ)) by
      rw [Real.rpow_natCast]; push_cast; ring]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have g2 : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
    have g4 : (g : ℝ) ^ 2 + 1 ≤ 2 * (g : ℝ) ^ 4 := by nlinarith
    have d1 : (1 : ℝ) ≤ (D + 1) * phi (lam : ℝ) := by nlinarith
    have g40 : (0 : ℝ) ≤ 2 * (g : ℝ) ^ 4 := by positivity
    have : 2 * (g : ℝ) ^ 4 ≤ 2 * (g : ℝ) ^ 4 * ((D + 1) * phi (lam : ℝ)) :=
      le_mul_of_one_le_right g40 d1
    rw [hB]
    linarith [g4, this]
  -- main real inequality
  have hmain : (((K ^ g + 1) * (N * (cA + 1)) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (E * (((g * g : ℕ) : ℝ)) ^ 2 * lam'' + (CA + 2) * (g : ℝ) ^ 4 * (D + 1) *
        phi lam'') := by
    have hX : ((N * (cA + 1) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (E * (((g * g : ℕ) : ℝ)) ^ 2 * lam + CA * (g : ℝ) ^ 4 * (D + 1) *
          phi lam) := by
      rw [hN]
      push_cast
      push_cast at hY
      have : (0 : ℝ) ≤ (n : ℝ) ^ (nSeg lam (segLen lam l0) * nRect g) * ((cA : ℝ) + 1) := by
        positivity
      linarith
    have hpos : (0 : ℝ) ≤ ((N * (cA + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_mul]
    calc ((K ^ g + 1 : ℕ) : ℝ) * ((N * (cA + 1) : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ B * (2 : ℝ) ^ (E * (((g * g : ℕ) : ℝ)) ^ 2 * lam + CA * (g : ℝ) ^ 4 *
            (D + 1) * phi lam) :=
          mul_le_mul hKgB hX hpos (by positivity)
      _ = (2 : ℝ) ^ (E * (((g * g : ℕ) : ℝ)) ^ 2 * lam + (CA + 2) * (g : ℝ) ^ 4 * (D + 1) *
            phi lam) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          rw [hB]
          ring
      _ ≤ _ := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have q0 : (0 : ℝ) ≤ E * (((g * g : ℕ) : ℝ)) ^ 2 := by positivity
          have q1 : (0 : ℝ) ≤ (CA + 2) * (g : ℝ) ^ 4 * (D + 1) := by
            have : (0 : ℝ) ≤ CA + 2 := by linarith
            have : (0 : ℝ) ≤ D + 1 := by linarith
            positivity
          have := mul_le_mul_of_nonneg_left hllR q0
          have := mul_le_mul_of_nonneg_left hφm q1
          linarith
  have hfl := Nat.le_floor hmain
  refine h2.trans ?_
  unfold costS
  have := Nat.mul_le_mul_left (t + 2) hfl
  rw [Nat.mul_comm _ (t + 2)]
  omega

end RingCSP.UnifSeg
