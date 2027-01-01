import PaperII.Proofs.Enc7PFNum

/-! `enc:parameters-fixed`: real estimates for `J`, `log₂(2λ)`, `𝔡` and `ℓ`. -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

variable {x : RedInput}

/-! ### The number of blocks -/

lemma J_le_t : (J x : ℝ) ≤ (x.Nfix : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
  have ht : 0 ≤ (x.Nfix : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold J
  push_cast
  exact max_le (by linarith) (Nat.ceil_lt_add_one ht).le

lemma t_sq : ((x.Nfix : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt x.Nfix := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num

lemma sqrt_le_N1 : Real.sqrt (x.Nfix : ℝ) ≤ ((x.Nfix : ℝ) + 1) / 2 := by
  have h0 : (0 : ℝ) ≤ x.Nfix := Nat.cast_nonneg _
  have := Real.sq_sqrt h0
  nlinarith [sq_nonneg (Real.sqrt x.Nfix - 1), Real.sqrt_nonneg (x.Nfix : ℝ)]

lemma J_sq_le : J x * J x ≤ 3 * (x.Nfix + 1) := by
  have h1 := J_le_t (x := x)
  have h2 := t_sq (x := x)
  have h3 := sqrt_le_N1 (x := x)
  have ht : 0 ≤ (x.Nfix : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hJ0 : (0 : ℝ) ≤ J x := Nat.cast_nonneg _
  have : ((J x * J x : ℕ) : ℝ) ≤ ((3 * (x.Nfix + 1) : ℕ) : ℝ) := by
    push_cast
    have : (J x : ℝ) * J x ≤ ((x.Nfix : ℝ) ^ ((1 : ℝ) / 4) + 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((x.Nfix : ℝ) ^ ((1 : ℝ) / 4) - 1)]
  exact_mod_cast this

/-- If there are at least two blocks, then `N ≥ 2` and `J ≤ 2 N^{1/4}`, so `J² ≤ 4 √N`. -/
lemma J_two (hJ : J x ≠ 1) :
    2 ≤ x.Nfix ∧ (J x : ℝ) * J x ≤ 4 * Real.sqrt x.Nfix ∧ (J x : ℝ) ≤ 2 * Real.sqrt x.Nfix := by
  set t := (x.Nfix : ℝ) ^ ((1 : ℝ) / 4) with htd
  have ht : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hJ2 : 2 ≤ J x := by have : 1 ≤ J x := J_pos; omega
  have hc : 2 ≤ ⌈t⌉₊ := by
    unfold J at hJ2
    rcases le_total 1 ⌈t⌉₊ with h | h
    · rw [max_eq_right h] at hJ2; exact hJ2
    · rw [max_eq_left h] at hJ2; omega
  have ht1 : 1 < t := by
    by_contra h; push Not at h
    have : ⌈t⌉₊ ≤ 1 := Nat.ceil_le.2 (by exact_mod_cast h)
    omega
  have h4 : t ^ 4 = x.Nfix := by
    rw [htd, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hN : (1 : ℝ) < x.Nfix := by rw [← h4]; exact one_lt_pow₀ ht1 (by norm_num)
  have hN2 : 2 ≤ x.Nfix := by
    have : 1 < x.Nfix := by exact_mod_cast hN
    omega
  have h1 := J_le_t (x := x)
  have h2 := t_sq (x := x)
  rw [← htd] at h1 h2
  have hJ0 : (0 : ℝ) ≤ J x := Nat.cast_nonneg _
  have hJt : (J x : ℝ) ≤ 2 * t := by linarith
  refine ⟨hN2, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-! ### `log₂(2λ)` and `𝔡` -/

/-- `L₂ = log₂(2λ)`. -/
noncomputable abbrev L2 (x : RedInput) : ℝ := Real.logb 2 (2 * (x.lamR : ℝ))

lemma L2_ge_one : 1 ≤ L2 x := by
  have hl : (1 : ℝ) ≤ x.lamR := by exact_mod_cast lam_pos x
  rw [L2, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  norm_num; exact lam_pos x

lemma L2_le_lam : L2 x ≤ x.lamR := by
  have hl := lam_pos x
  have h := two_mul_le_two_pow _ hl
  rw [L2, Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  exact_mod_cast h

lemma L2_le_ℓ0 : L2 x ≤ 5 * ℓ0 x := by
  have hl := lam_pos x
  have h := lam_lt (x := x)
  have h1 := ℓ0_pos (x := x)
  have : 2 * x.lamR < 2 ^ (2 * ℓ0 x + 3) := by
    have e : 2 ^ (2 * ℓ0 x + 3) = 2 * 4 ^ (ℓ0 x + 1) := by
      rw [show 2 * ℓ0 x + 3 = 1 + 2 * (ℓ0 x + 1) by ring, pow_add, pow_mul]; norm_num
    omega
  have h2 : L2 x ≤ 2 * ℓ0 x + 3 := by
    rw [L2, Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    have : (2 * (x.lamR : ℝ)) ≤ (2 : ℝ) ^ (2 * ℓ0 x + 3) := by exact_mod_cast this.le
    calc _ ≤ _ := this
      _ = (2 : ℝ) ^ ((2 * ℓ0 x + 3 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ = _ := by push_cast; ring_nf
  have : (1 : ℝ) ≤ ℓ0 x := by exact_mod_cast h1
  linarith

lemma dd_le : ((dd x : ℕ) : ℝ) + 1 ≤ 12 * x.lamR / L2 x := by
  have hL1 := L2_ge_one (x := x)
  have hLl := L2_le_lam (x := x)
  have hL0 := L2_le_ℓ0 (x := x)
  have h1 := ℓ0_pos (x := x)
  have hl : (1 : ℝ) ≤ x.lamR := by exact_mod_cast lam_pos x
  have hK : (Kmax x : ℝ) ≤ 2 * x.lamR := by exact_mod_cast Kmax_le (x := x)
  have hℓ0 : (0 : ℝ) < ℓ0 x := by exact_mod_cast h1
  have hdiv : ((Nat.log 2 (Be x) / ℓ0 x : ℕ) : ℝ) ≤ (Kmax x : ℝ) / ℓ0 x := Nat.cast_div_le
  have e : (dd x : ℝ) = ((Nat.log 2 (Be x) / ℓ0 x : ℕ) : ℝ) + 1 := by
    simp [dd, Asm.dd]
  rw [e]
  have h2 : (Kmax x : ℝ) / ℓ0 x ≤ 10 * x.lamR / L2 x := by
    rw [div_le_div_iff₀ hℓ0 (by linarith)]
    nlinarith
  have h3 : (1 : ℝ) ≤ x.lamR / L2 x := by rw [le_div_iff₀ (by linarith)]; linarith
  have : 12 * (x.lamR : ℝ) / L2 x = 10 * x.lamR / L2 x + 2 * (x.lamR / L2 x) := by ring
  linarith

/-- `(𝔡 + 1)((N + 1)λ + μ') ≤ 24((Nλ² + λμ')/log₂(2λ) + 1)`. -/
lemma ddA_le : (((dd x + 1) * AA x : ℕ) : ℝ) ≤
    24 * (((x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ') / L2 x + 1) := by
  have hd := dd_le (x := x)
  have hL1 := L2_ge_one (x := x)
  have hl : (1 : ℝ) ≤ x.lamR := by exact_mod_cast lam_pos x
  set N : ℝ := (x.Nfix : ℝ) with hNd
  set lam : ℝ := (x.lamR : ℝ) with hld
  set μ : ℝ := (x.μ' : ℝ) with hμd
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hμ : 0 ≤ μ := Nat.cast_nonneg _
  have hA : ((AA x : ℕ) : ℝ) = (N + 1) * lam + μ := by simp [AA, hNd, hld, hμd]
  have hsmall : lam ^ 2 / L2 x ≤ N * lam ^ 2 / L2 x + 1 := by
    rcases Nat.eq_zero_or_pos x.Nfix with h0 | h0
    · have hl1 := lam_of_N0 x h0
      have : lam = 1 := by rw [hld, hl1]; simp
      have hL : L2 x = 1 := by rw [L2, hl1]; norm_num
      have hN0 : N = 0 := by rw [hNd, h0]; simp
      rw [this, hL, hN0]; norm_num
    · have : (1 : ℝ) ≤ N := by rw [hNd]; exact_mod_cast h0
      have : lam ^ 2 / L2 x ≤ N * lam ^ 2 / L2 x := by
        apply div_le_div_of_nonneg_right _ (by linarith); nlinarith
      linarith
  rw [Nat.cast_mul, Nat.cast_add, hA, Nat.cast_one]
  have hpos : 0 ≤ (N + 1) * lam + μ := by positivity
  calc ((dd x : ℝ) + 1) * ((N + 1) * lam + μ) ≤ 12 * lam / L2 x * ((N + 1) * lam + μ) :=
        mul_le_mul_of_nonneg_right hd hpos
    _ = 12 * ((N * lam ^ 2 + lam * μ) / L2 x) + 12 * (lam ^ 2 / L2 x) := by ring
    _ ≤ 12 * ((N * lam ^ 2 + lam * μ) / L2 x) + 12 * (N * lam ^ 2 / L2 x + 1) := by linarith
    _ ≤ 24 * ((N * lam ^ 2 + lam * μ) / L2 x + 1) := by
        have : N * lam ^ 2 / L2 x ≤ (N * lam ^ 2 + lam * μ) / L2 x :=
          div_le_div_of_nonneg_right (by nlinarith) (by linarith)
        linarith

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.ddA_le
