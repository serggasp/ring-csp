/-
Paper II, Appendix A, proof of `enc:reduction` (Part G): the scope bound of `enc:parameters`,
`c(N+1)^{3/4} 2^{cλ³} (ℓ+1)^c`, is at most `N^{3/4+ε}` for `N` large (`scope_asympG`):
`λ = ⌈log₂(2ℓ)⌉` has `λ⁴ < 1024 ℓ`, so `cλ³ = o(ℓ) = o(log N)`.
-/
import PaperII.Proofs.Enc8ParamsG24

namespace PaperII.Batch8.G.Enc8RedG

open PaperII

/-- `k⁴ ≤ 2^{k+8}`. -/
lemma pow4_le : ∀ k : ℕ, k ^ 4 ≤ 2 ^ (k + 8)
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | 4 => by norm_num
  | 5 => by norm_num
  | 6 => by norm_num
  | k + 7 => by
    have ih := pow4_le (k + 6)
    have h : (k + 7) ^ 4 ≤ 2 * (k + 6) ^ 4 := by
      obtain ⟨y, hy⟩ : ∃ y, y = k + 6 := ⟨_, rfl⟩
      have hy6 : 6 ≤ y := by omega
      have e : k + 7 = y + 1 := by omega
      rw [e, ← hy]
      have h1 : 6 * y ^ 3 ≤ y ^ 4 := by
        calc 6 * y ^ 3 ≤ y * y ^ 3 := Nat.mul_le_mul_right _ hy6
          _ = y ^ 4 := by ring
      have h2 : 6 * y ^ 2 ≤ y ^ 3 := by
        calc 6 * y ^ 2 ≤ y * y ^ 2 := Nat.mul_le_mul_right _ hy6
          _ = y ^ 3 := by ring
      have h3 : 6 * y ≤ y ^ 2 := by
        calc 6 * y ≤ y * y := Nat.mul_le_mul_right _ hy6
          _ = y ^ 2 := by ring
      have e2 : (y + 1) ^ 4 = y ^ 4 + 4 * y ^ 3 + 6 * y ^ 2 + 4 * y + 1 := by ring
      omega
    calc (k + 7) ^ 4 ≤ 2 * (k + 6) ^ 4 := h
      _ ≤ 2 * 2 ^ (k + 6 + 8) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (k + 7 + 8) := by ring

/-- `λ⁴ < 1024 ℓ` for `λ = ⌈log₂(2ℓ)⌉`. -/
lemma lam4_lt (N : ℕ) : lam N ^ 4 < 1024 * ell N := by
  have hl := Enc8Final.ell_pos' N
  have h1 : 2 ^ (lam N).pred < 2 * ell N := by
    show 2 ^ (Nat.clog 2 (2 * ell N)).pred < 2 * ell N
    exact Nat.pow_pred_clog_lt_self 2 (by omega)
  have hlp := Enc8Final.lam_pos N
  have h2 : 2 ^ lam N = 2 * 2 ^ (lam N).pred := by
    have e : lam N = (lam N).pred + 1 := (Nat.succ_pred_eq_of_pos hlp).symm
    conv_lhs => rw [e]
    rw [pow_succ]; ring
  have h3 := pow4_le (lam N)
  rw [pow_add, h2] at h3
  omega

/-- `λ` is large once `N` is large. -/
lemma lam_ge (L : ℕ) (N : ℕ) (hN : 2 ^ (2 ^ L + 1) ≤ N) : L < lam N := by
  have h1 : 2 ^ L < ell N := by
    by_contra h
    push Not at h
    have : N + 2 ≤ 2 ^ ell N := Nat.le_pow_clog (by norm_num) _
    have : 2 ^ ell N ≤ 2 ^ (2 ^ L) := Nat.pow_le_pow_right (by norm_num) h
    have : 2 ^ (2 ^ L) < 2 ^ (2 ^ L + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  by_contra h
  push Not at h
  have : 2 * ell N ≤ 2 ^ lam N := Nat.le_pow_clog (by norm_num) _
  have : 2 ^ lam N ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) h
  omega

/-- `ℓ ≤ log₂ N + 2` for `N ≥ 2`. -/
lemma ell_le_logb (N : ℕ) (hN : 2 ≤ N) : (ell N : ℝ) ≤ Real.logb 2 N + 2 := by
  have hl := Enc8Final.ell_pos' N
  have h1 : 2 ^ (ell N).pred < N + 2 := by
    show 2 ^ (Nat.clog 2 (N + 2)).pred < N + 2
    exact Nat.pow_pred_clog_lt_self 2 (by omega)
  have h2 : ((ell N).pred : ℝ) ≤ Real.logb 2 ((N : ℝ) + 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast h1.le
  have h3 : Real.logb 2 ((N : ℝ) + 2) ≤ Real.logb 2 N + 1 := by
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : Real.logb 2 ((N : ℝ) + 2) ≤ Real.logb 2 (2 * N) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at this
    linarith
  have h4 : (ell N : ℝ) = ((ell N).pred : ℝ) + 1 := by
    have e : ell N = (ell N).pred + 1 := (Nat.succ_pred_eq_of_pos hl).symm
    conv_lhs => rw [e]
    push_cast; ring
  linarith

/-- **The scope bound is `N^{3/4+o(1)}`.** -/
theorem scope_asympG {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) : ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N →
    c * ((N : ℝ) + 1) ^ ((3 : ℝ) / 4) * (2 : ℝ) ^ (c * ((lam N : ℕ) : ℝ) ^ 3) *
      ((ell N : ℝ) + 1) ^ c ≤ (N : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  set η := ε / 4 with hη
  have hηp : 0 < η := by positivity
  set L0 : ℕ := ⌈2048 * c / η⌉₊ with hL0
  set M : ℝ := 2 * c * (2 : ℝ) ^ (2 * η) with hM
  have hMp : 0 < M := by positivity
  set N2 : ℕ := ⌈M ^ (4 / (3 * ε))⌉₊
  refine ⟨max (max 2 (2 ^ (2 ^ L0 + 1))) N2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNL : 2 ^ (2 ^ L0 + 1) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNM : N2 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  set l := (lam N : ℝ) with hl
  set ℓ := (ell N : ℝ) with hℓ
  have hl1 : (1 : ℝ) ≤ l := by rw [hl]; exact_mod_cast Enc8Final.lam_pos N
  -- `(ℓ + 1)^c ≤ 2^{cλ³}`
  have s1 : (ℓ + 1) ^ c ≤ (2 : ℝ) ^ (c * l ^ 3) := by
    have h1 : 2 * ell N ≤ 2 ^ lam N := Nat.le_pow_clog (by norm_num) _
    have h2 : ℓ + 1 ≤ (2 : ℝ) ^ l := by
      have : (1 : ℝ) ≤ ℓ := by rw [hℓ]; exact_mod_cast Enc8Final.ell_pos' N
      have : 2 * ℓ ≤ (2 : ℝ) ^ (lam N) := by rw [hℓ]; exact_mod_cast h1
      rw [hl, Real.rpow_natCast]; linarith
    calc (ℓ + 1) ^ c ≤ ((2 : ℝ) ^ l) ^ c := Real.rpow_le_rpow (by positivity) h2 hc.le
      _ = (2 : ℝ) ^ (c * l) := by rw [← Real.rpow_mul (by norm_num), mul_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left (by
            have : 1 ≤ l ^ 2 := one_le_pow₀ hl1
            nlinarith) hc.le)
  -- `(N + 1)^{3/4} ≤ 2 N^{3/4}`
  have s2 : ((N : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    calc ((N : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤ (2 * (N : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = 2 ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) := Real.mul_rpow (by norm_num) hN0.le
      _ ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
          gcongr
          calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  -- `2cλ³ ≤ ηℓ`
  have s3 : 2 * c * l ^ 3 ≤ η * ℓ := by
    have hL : L0 < lam N := lam_ge L0 N hNL
    have h4 : l ^ 4 ≤ 1024 * ℓ := by rw [hl, hℓ]; exact_mod_cast (lam4_lt N).le
    have hL0r : 2048 * c / η ≤ (L0 : ℝ) := Nat.le_ceil _
    have hLr : (L0 : ℝ) ≤ l := by rw [hl]; exact_mod_cast hL.le
    have h5 : 2048 * c / η ≤ l := hL0r.trans hLr
    have h6 : 2048 * c ≤ η * l := by rw [div_le_iff₀ hηp] at h5; linarith
    have hl3 : 0 ≤ l ^ 3 := by positivity
    have : 2048 * c * l ^ 3 ≤ η * l ^ 4 := by
      calc 2048 * c * l ^ 3 ≤ η * l * l ^ 3 := mul_le_mul_of_nonneg_right h6 hl3
        _ = η * l ^ 4 := by ring
    have : η * l ^ 4 ≤ η * (1024 * ℓ) := mul_le_mul_of_nonneg_left h4 hηp.le
    nlinarith
  -- `2^{ηℓ} ≤ 4^η N^η`
  have s4 : (2 : ℝ) ^ (η * ℓ) ≤ (2 : ℝ) ^ (2 * η) * (N : ℝ) ^ η := by
    have h1 := ell_le_logb N hN2
    calc (2 : ℝ) ^ (η * ℓ) ≤ (2 : ℝ) ^ (η * (Real.logb 2 N + 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left h1 hηp.le)
      _ = (2 : ℝ) ^ (2 * η) * ((2 : ℝ) ^ Real.logb 2 N) ^ η := by
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
      _ = _ := by rw [Real.rpow_logb (by norm_num) (by norm_num) hN0]
  -- `M ≤ N^{3ε/4}`
  have s5 : M ≤ (N : ℝ) ^ (3 * ε / 4) := by
    have hc' : M ^ (4 / (3 * ε)) ≤ (N : ℝ) := by
      have : (N2 : ℝ) ≤ N := by exact_mod_cast hNM
      exact (Nat.le_ceil _).trans this
    calc M = (M ^ (4 / (3 * ε))) ^ (3 * ε / 4) := by
          rw [← Real.rpow_mul hMp.le]; field_simp; rw [Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hc' (by positivity)
  -- assemble
  have e1 : (N : ℝ) ^ ((3 : ℝ) / 4 + ε) =
      (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ η * (N : ℝ) ^ (3 * ε / 4) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; rw [hη]; ring
  have p1 : (2 : ℝ) ^ (c * l ^ 3) * (ℓ + 1) ^ c ≤ (2 : ℝ) ^ (2 * η) * (N : ℝ) ^ η := by
    calc (2 : ℝ) ^ (c * l ^ 3) * (ℓ + 1) ^ c ≤ (2 : ℝ) ^ (c * l ^ 3) * (2 : ℝ) ^ (c * l ^ 3) :=
          mul_le_mul_of_nonneg_left s1 (by positivity)
      _ = (2 : ℝ) ^ (2 * c * l ^ 3) := by rw [← Real.rpow_add (by norm_num)]; ring_nf
      _ ≤ (2 : ℝ) ^ (η * ℓ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) s3
      _ ≤ _ := s4
  have q0 : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by positivity
  have q1 : 0 ≤ (N : ℝ) ^ η := by positivity
  calc c * ((N : ℝ) + 1) ^ ((3 : ℝ) / 4) * (2 : ℝ) ^ (c * l ^ 3) * (ℓ + 1) ^ c
      = c * ((N : ℝ) + 1) ^ ((3 : ℝ) / 4) * ((2 : ℝ) ^ (c * l ^ 3) * (ℓ + 1) ^ c) := by ring
    _ ≤ c * (2 * (N : ℝ) ^ ((3 : ℝ) / 4)) * ((2 : ℝ) ^ (2 * η) * (N : ℝ) ^ η) := by
        gcongr
    _ = M * ((N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ η) := by rw [hM]; ring
    _ ≤ (N : ℝ) ^ (3 * ε / 4) * ((N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ η) := by gcongr
    _ = _ := by rw [e1]; ring

end PaperII.Batch8.G.Enc8RedG

#print axioms PaperII.Batch8.G.Enc8RedG.scope_asympG
