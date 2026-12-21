module

public import RingCSP.Main.LeafTime
public import RingCSP.Main.Basics

@[expose] public section

namespace RingCSP.Main

open Groundwork RingCSP.Front UniformInK Algolean.Problems.SAT

/-- **K05a.** The leaf exponent is `o(n)` for a constant clause factor `γ`. -/
theorem leafExp_le_eps (c : ℝ) (k γ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, leafExp c k (γ * n) ≤ ε * n + C := by
  set A : ℝ := |c| * k * γ with hA
  have hA0 : 0 ≤ A := by positivity
  set B : ℝ := (A / ε) ^ (61 : ℕ) with hB
  refine ⟨|c| * k * (2 : ℝ) ^ B, fun n => ?_⟩
  have hm0 : (0 : ℝ) ≤ ((γ * n : ℕ) : ℝ) := Nat.cast_nonneg _
  set L : ℝ := Real.logb 2 (2 + ((γ * n : ℕ) : ℝ)) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    rw [Real.rpow_one]; linarith
  set Dn : ℝ := L ^ ((1 : ℝ) / 61) with hDn
  have hD1 : 1 ≤ Dn := Real.one_le_rpow hL1 (by norm_num)
  have hDpos : 0 < Dn := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hcast : ((γ * n : ℕ) : ℝ) = (γ : ℝ) * n := by push_cast; ring
  -- leafExp ≤ A n / Dn
  have h1 : leafExp c k (γ * n) ≤ A * n / Dn := by
    unfold leafExp
    rw [← hL, ← hDn]
    apply div_le_div_of_nonneg_right _ hDpos.le
    rw [hcast, hA]
    have : c * ((k : ℝ) * ((γ : ℝ) * n)) ≤ |c| * ((k : ℝ) * ((γ : ℝ) * n)) :=
      mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    linarith [this]
  by_cases hcase : B ≤ L
  · -- large n
    have hDge : A / ε ≤ Dn := by
      have := Real.rpow_le_rpow (by positivity) hcase (by norm_num : (0 : ℝ) ≤ 1 / 61)
      have hpr := Real.pow_rpow_inv_natCast (x := A / ε) (n := 61) (by positivity) (by norm_num)
      push_cast at hpr
      rw [hB, one_div, hpr] at this
      rw [hDn, one_div]; exact this
    have hAD : A ≤ ε * Dn := by
      rw [div_le_iff₀ hε] at hDge; linarith
    have : A * n / Dn ≤ ε * n := by
      rw [div_le_iff₀ hDpos]
      nlinarith
    have hC : 0 ≤ |c| * k * (2 : ℝ) ^ B := by positivity
    linarith
  · rw [not_le] at hcase
    have h2 : 2 + ((γ * n : ℕ) : ℝ) = (2 : ℝ) ^ L := by
      rw [hL, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    have h3 : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ B :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hcase.le
    have hgn : (γ : ℝ) * n ≤ (2 : ℝ) ^ B := by rw [← hcast]; linarith
    have h4 : A * n / Dn ≤ A * n := div_le_self (by positivity) hD1
    have h5 : A * n ≤ |c| * k * (2 : ℝ) ^ B := by
      have : A * n = (|c| * k) * ((γ : ℝ) * n) := by rw [hA]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hgn (by positivity)
    have : 0 ≤ ε * n := by positivity
    linarith

/-- **K05a. The time bound for a constant precision.** For every `δ > 0` there is a precision
`s₀ ≥ s0U k` such that the bound of `mainM_singleTape` (K04b) with `sch = fun _ => s₀` is at most
`timeBound Γ δ c d`, for every `C D` and suitable `c d`. -/
theorem const_time (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s₀ : ℕ, s0U k ≤ s₀ ∧ ∀ C D : ℕ, ∃ c d : ℕ,
      ∀ (Γ : Type) [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
        (F : RingCSPSpec.Formula), RingCSPSpec.IsKCNF k F →
        C * ((mainT k (fun _ => s₀) F + 1) *
          (encLen F + 2 ^ betaU k s₀ + s₀ + 2) ^ D) ^ 2 ≤ RingCSPSpec.timeBound Γ δ c d F := by
  obtain ⟨c₃, hc₃, hmain⟩ := mainT_le
  set m : ℕ := ⌈8 / δ⌉₊ with hm
  set s₀ : ℕ := s0U k + Nat.clog 2 m with hs₀
  set γ : ℕ := 2 ^ betaU k s₀ with hγ
  obtain ⟨C₁, hC₁⟩ := leafExp_le_eps c₃ k γ (δ / 8) (by positivity)
  refine ⟨s₀, Nat.le_add_right _ _, fun C D => ?_⟩
  set K : ℝ := |C₁| + c₃ with hK
  have hK0 : 0 ≤ K := by positivity
  set G : ℕ := γ + s₀ + 2 with hG
  refine ⟨⌈(C : ℝ) * (2 : ℝ) ^ (2 * K + 2) * (G : ℝ) ^ (2 * D)⌉₊, 2 * D, ?_⟩
  intro Γ _ _ _ _ F hF
  -- 2^s₀ ≥ 8/δ
  have hpow : 8 / δ ≤ (2 : ℝ) ^ s₀ := by
    have h1 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
    have h2 : 2 ^ Nat.clog 2 m ≤ 2 ^ s₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (8 / δ) ≤ (m : ℝ) := Nat.le_ceil _
    have h4 : (m : ℝ) ≤ ((2 ^ s₀ : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
    push_cast at h4; linarith
  set n : ℕ := nVars F with hn
  set e : ℕ := encLen F with he
  set T : ℕ := mainT k (fun _ => s₀) F with hT
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- the floor term
  have hq : (((n / 2 ^ s₀ : ℕ) : ℝ)) ≤ δ / 8 * n := by
    have h1 : (((n / 2 ^ s₀ : ℕ) : ℝ)) ≤ (n : ℝ) / ((2 ^ s₀ : ℕ) : ℝ) := Nat.cast_div_le
    have hp : (0 : ℝ) < (2 : ℝ) ^ s₀ := by positivity
    push_cast at h1
    have h2 : (n : ℝ) / (2 : ℝ) ^ s₀ ≤ δ / 8 * n := by
      rw [div_le_iff₀ hp]
      have : 1 ≤ δ / 8 * (2 : ℝ) ^ s₀ := by
        rw [div_le_iff₀ hδ] at hpow; linarith
      nlinarith
    linarith
  have hE := hC₁ n
  have hTle : (T : ℝ) ≤ (2 : ℝ) ^ (((n / 2 ^ s₀ : ℕ) : ℝ) +
      leafExp c₃ k (γ * n) + c₃) := hmain k (fun _ => s₀) F hk (fun _ => Nat.le_add_right _ _) hF
  set Y : ℝ := δ / 4 * n + K with hY
  have hTY : (T : ℝ) ≤ (2 : ℝ) ^ Y := by
    refine hTle.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have := le_abs_self C₁
    rw [hY, hK]; linarith
  have hY0 : 0 ≤ Y := by positivity
  have h1Y : 1 ≤ (2 : ℝ) ^ Y := Real.one_le_rpow (by norm_num) hY0
  have hT1 : (T : ℝ) + 1 ≤ (2 : ℝ) ^ (Y + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; linarith
  have hT2 : ((T : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (δ * n) * (2 : ℝ) ^ (2 * K + 2) := by
    have hsq : ((T : ℝ) + 1) ^ 2 ≤ ((2 : ℝ) ^ (Y + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hT1 2
    have heq : ((2 : ℝ) ^ (Y + 1)) ^ 2 = (2 : ℝ) ^ (δ / 2 * n) * (2 : ℝ) ^ (2 * K + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; rw [hY]; push_cast; ring
    have hmono : (2 : ℝ) ^ (δ / 2 * n) ≤ (2 : ℝ) ^ (δ * n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * K + 2) := by positivity
    calc ((T : ℝ) + 1) ^ 2 ≤ _ := hsq
      _ = _ := heq
      _ ≤ _ := mul_le_mul_of_nonneg_right hmono this
  -- the polynomial factor
  set len : ℕ := ((encodingOver (Γ := Γ)).encode F).length with hlen
  have hlen8 : len = 8 * e := length_encodingOver Γ F
  have hX : e + 2 ^ betaU k s₀ + s₀ + 2 ≤ G * (len + 1) := by
    rw [hlen8, hG]
    have : e + γ + s₀ + 2 ≤ (γ + s₀ + 2) * (e + 1) := by nlinarith
    have h2 : (γ + s₀ + 2) * (e + 1) ≤ (γ + s₀ + 2) * (8 * e + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    exact this.trans h2
  have hX2 : (e + 2 ^ betaU k s₀ + s₀ + 2) ^ (2 * D) ≤ G ^ (2 * D) * (len + 1) ^ (2 * D) := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hX _
  have hX2R : (((e + 2 ^ betaU k s₀ + s₀ + 2) ^ (2 * D) : ℕ) : ℝ) ≤
      (G : ℝ) ^ (2 * D) * ((len : ℝ) + 1) ^ (2 * D) := by
    exact_mod_cast hX2
  -- assemble
  have hcard : (RingCSPSpec.vars F).card = n := Front.vars_card F
  unfold RingCSPSpec.timeBound
  rw [hcard, ← hlen]
  have hL : C * ((T + 1) * (e + 2 ^ betaU k s₀ + s₀ + 2) ^ D) ^ 2 =
      C * (T + 1) ^ 2 * (e + 2 ^ betaU k s₀ + s₀ + 2) ^ (2 * D) := by ring
  rw [hL]
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  set P : ℝ := ((e : ℝ) + 2 ^ betaU k s₀ + s₀ + 2) ^ (2 * D) with hP
  have hPle : P ≤ (G : ℝ) ^ (2 * D) * ((len : ℝ) + 1) ^ (2 * D) := by
    rw [hP]; push_cast at hX2R; exact hX2R
  have hP0 : 0 ≤ P := by positivity
  have hceil1 := Nat.le_ceil ((C : ℝ) * (2 : ℝ) ^ (2 * K + 2) * (G : ℝ) ^ (2 * D))
  have hceil2 := Nat.le_ceil ((2 : ℝ) ^ (δ * n))
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  calc (C : ℝ) * ((T : ℝ) + 1) ^ 2 * P
      ≤ (C : ℝ) * ((2 : ℝ) ^ (δ * n) * (2 : ℝ) ^ (2 * K + 2)) *
          ((G : ℝ) ^ (2 * D) * ((len : ℝ) + 1) ^ (2 * D)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hT2 hC0) hPle hP0 (by positivity)
    _ = ((C : ℝ) * (2 : ℝ) ^ (2 * K + 2) * (G : ℝ) ^ (2 * D)) * (2 : ℝ) ^ (δ * n) *
          ((len : ℝ) + 1) ^ (2 * D) := by ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul hceil1 hceil2 (by positivity) (by positivity)

end RingCSP.Main
