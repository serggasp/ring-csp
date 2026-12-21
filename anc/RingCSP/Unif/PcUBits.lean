module

public import RingCSP.Unif.PcUParts
public import RingCSP.Rcsp.PcBt4Bits

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

/-! ### Growth of `h` and `p(4h)` -/

private theorem PcUBits_size : ∃ c : ℕ, ∀ lam : ℕ, 1 ≤ lam →
    4 * hch lam ≤ 2 ^ (c * lam) ∧ pcount (4 * hch lam) ≤ 2 ^ (c * lam) := by
  obtain ⟨Ch, hCh⟩ := hch_le
  refine ⟨(4 * Ch + 2) + 4 * (4 * (3 * Ch + 1)), fun lam hl => ?_⟩
  have hlam : lam + 1 ≤ 2 ^ lam := Nat.lt_two_pow_self
  have hh := hCh lam hl
  constructor
  · have h1 : 4 * Ch < 2 ^ (4 * Ch) := Nat.lt_two_pow_self
    have h2 : 2 ^ (4 * Ch) ≤ 2 ^ (4 * Ch * lam) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hl)
    calc 4 * hch lam ≤ 4 * Ch * (lam + 1) ^ 2 := by nlinarith
      _ ≤ 2 ^ (4 * Ch * lam) * (2 ^ lam) ^ 2 := by
          apply Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hlam 2)
      _ = 2 ^ ((4 * Ch + 2) * lam) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  · set D : ℕ := 4 * (3 * Ch + 1) with hD
    have hP0 : (0 : ℝ) < pcount (4 * hch lam) := by
      exact_mod_cast (one_le_pcount _)
    have hlog := hr_upper (4 * hch lam)
    have hsq : Real.sqrt (2 * ((4 * hch lam : ℕ) : ℝ) / 3) ≤ ((3 * Ch + 1 : ℕ) : ℝ) * (lam + 1) := by
      rw [Real.sqrt_le_left (by positivity)]
      have : ((hch lam : ℕ) : ℝ) ≤ (Ch : ℝ) * ((lam : ℝ) + 1) ^ 2 := by exact_mod_cast hh
      push_cast
      have hl0 : (0 : ℝ) ≤ lam := by positivity
      have hC0 : (0 : ℝ) ≤ Ch := by positivity
      nlinarith [sq_nonneg ((lam : ℝ) + 1), mul_nonneg hC0 (sq_nonneg ((lam : ℝ) + 1)),
        mul_nonneg (mul_nonneg hC0 hC0) (sq_nonneg ((lam : ℝ) + 1))]
    have hx : Real.log (pcount (4 * hch lam)) ≤ ((2 * D * lam : ℕ) : ℝ) := by
      refine hlog.trans ?_
      have hpi := Real.pi_lt_four
      have hs0 : 0 ≤ Real.sqrt (2 * ((4 * hch lam : ℕ) : ℝ) / 3) := Real.sqrt_nonneg _
      have hlR : (1 : ℝ) ≤ lam := by exact_mod_cast hl
      calc Real.pi * Real.sqrt (2 * ((4 * hch lam : ℕ) : ℝ) / 3)
          ≤ 4 * (((3 * Ch + 1 : ℕ) : ℝ) * (lam + 1)) := by
            apply mul_le_mul hpi.le hsq hs0 (by norm_num)
        _ ≤ _ := by
            rw [hD]; push_cast; nlinarith
    have hR : (pcount (4 * hch lam) : ℝ) ≤ ((2 ^ (4 * D * lam) : ℕ) : ℝ) := by
      rw [← Real.exp_log hP0]
      calc Real.exp (Real.log (pcount (4 * hch lam)))
          ≤ Real.exp ((2 * D * lam : ℕ) : ℝ) := Real.exp_le_exp.mpr hx
        _ = Real.exp 1 ^ (2 * D * lam) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ (4 : ℝ) ^ (2 * D * lam) := by
            apply pow_le_pow_left₀ (Real.exp_pos 1).le
            have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
        _ = _ := by
            push_cast
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    have hN : pcount (4 * hch lam) ≤ 2 ^ (4 * D * lam) := by exact_mod_cast hR
    exact hN.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))

/-! ### Norm bounds for the ingredients -/

private theorem PcUBits_WtLe_of_mem {f : V} {E W : ℕ} (hf : f ∈ VE E) (hEW : E ≤ W) :
    WtLe f W := by
  intro m hm
  rw [(mem_VE_iff E f).mp hf m hm]
  exact hEW

private theorem PcUBits_WtLe_abr (a : V) (h i : ℕ) : WtLe (abr a h i) h := by
  classical
  intro m hm
  by_contra hlt'
  have hlt := not_le.mp hlt'
  apply (mem_support_iff.mp hm)
  unfold abr
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro h' hh'
  rw [MvPolynomial.coeff_smul, wcomp, coeff_weightedHomogeneousComponent]
  have : Finsupp.weight wt m ≠ h' := by
    have := Finset.mem_range.mp hh'
    unfold mwt at hlt
    omega
  simp [this]

private theorem PcUBits_vop_mem (a : V) (r : ℤ) (E : ℕ) (f : V) (hf : f ∈ VE E) :
    vop a r f ∈ VE ((E : ℤ) + r).toNat := by
  by_cases hr : 0 ≤ (E : ℤ) + r
  · exact vop_mem_VE a r E f hf hr
  · rw [vop_eq_zero a r E f hf (by omega)]
    exact Submodule.zero_mem _

/-- `G N = p(N) p(N)! (N!)^{p(N)}`. -/
private noncomputable def PcUBits_G (N : ℕ) : ℕ :=
  pcount N * (pcount N).factorial * N.factorial ^ pcount N

private theorem PcUBits_G_one (N : ℕ) : 1 ≤ PcUBits_G N := by
  unfold PcUBits_G
  have h1 := one_le_pcount N
  have h2 := Nat.factorial_pos (pcount N)
  have h3 : 0 < N.factorial ^ pcount N := pow_pos (Nat.factorial_pos N) _
  have : 0 < pcount N * (pcount N).factorial * N.factorial ^ pcount N := by positivity
  omega

private theorem PcUBits_G_mono {E N : ℕ} (h : E ≤ N) :
    (pcount E : ℚ) * (pcount E).factorial * (E.factorial : ℚ) ^ pcount E ≤ PcUBits_G N := by
  have hp := pcount_monotone h
  have hn : pcount E * (pcount E).factorial * E.factorial ^ pcount E ≤ PcUBits_G N := by
    unfold PcUBits_G
    apply Nat.mul_le_mul (Nat.mul_le_mul hp (Nat.factorial_le hp))
    calc E.factorial ^ pcount E ≤ N.factorial ^ pcount E :=
          Nat.pow_le_pow_left (Nat.factorial_le h) _
      _ ≤ _ := Nat.pow_le_pow_right (Nat.factorial_pos N) hp
  exact_mod_cast hn

private theorem PcUBits_coord {E N : ℕ} (h : E ≤ N) (ν : Nat.Partition E) (v : V) :
    |coordE E ν v| ≤ (N.factorial : ℚ) * PcUBits_G N * l1 v := by
  refine (abs_coordE_le E ν v).trans ?_
  have hF : (E.factorial : ℚ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le h
  have := PcUBits_G_mono h
  have h0 := l1_nonneg v
  have h1 : (0 : ℚ) ≤ (pcount E : ℚ) * (pcount E).factorial * (E.factorial : ℚ) ^ pcount E := by
    positivity
  gcongr

private theorem PcUBits_l1_bv (lam v : ℕ) : l1 (bv lam v) ≤ 1 := l1_eM_le _

private theorem PcUBits_l1_eP {E : ℕ} (σ : Nat.Partition E) : l1 (eP σ) ≤ 1 := l1_eM_le _

private theorem PcUBits_l1_abr (lam x i : ℕ) :
    l1 (abr (ax lam x) (hch lam) i) ≤ 8 ^ (4 * hch lam) * PcUBits_G (4 * hch lam) := by
  have h1 := l1_abr_le (ax lam x) (hch lam) i
  have h2 : l1 (ax lam x) ≤ 2 ^ hch lam * l1 (fx lam x) :=
    l1_Phi_le _ _ (PcUBits_WtLe_of_mem (fx_mem_VE lam x) le_rfl)
  have h3 : l1 (fx lam x) ≤ PcUBits_G (4 * hch lam) :=
    (l1_dualF_le _ _).trans (PcUBits_G_mono (by omega))
  have h4 : (4 : ℚ) ^ hch lam * 2 ^ hch lam ≤ 8 ^ (4 * hch lam) := by
    rw [← mul_pow, pow_mul]
    norm_num
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _ |>.trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h0 := l1_nonneg (fx lam x)
  have hG : (0 : ℚ) ≤ PcUBits_G (4 * hch lam) := by positivity
  calc l1 (abr (ax lam x) (hch lam) i) ≤ 4 ^ hch lam * (2 ^ hch lam * PcUBits_G (4 * hch lam)) := by
        refine h1.trans ?_
        gcongr
        exact h2.trans (by gcongr)
    _ = (4 ^ hch lam * 2 ^ hch lam) * PcUBits_G (4 * hch lam) := by ring
    _ ≤ _ := by gcongr

/-! ### The values -/

private noncomputable def PcUBits_K (N : ℕ) : ℚ := (((2 * N + 2) ^ 3 * 4 ^ N : ℕ) : ℚ)

private noncomputable def PcUBits_B (N : ℕ) : ℚ :=
  (N.factorial : ℚ) * PcUBits_G N * ((N : ℚ) + 1) *
    (PcUBits_K N ^ N * (8 ^ N * PcUBits_G N)) * PcUBits_K N ^ N

private theorem PcUBits_K_one (N : ℕ) : 1 ≤ PcUBits_K N := by
  unfold PcUBits_K
  have : 1 ≤ (2 * N + 2) ^ 3 * 4 ^ N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact_mod_cast this

private theorem PcUBits_le_B1 (N : ℕ) :
    (N.factorial : ℚ) * PcUBits_G N * (PcUBits_K N ^ N * (8 ^ N * PcUBits_G N)) ≤
      PcUBits_B N := by
  have hK : 1 ≤ PcUBits_K N ^ N := one_le_pow₀ (PcUBits_K_one N)
  have hG : (1 : ℚ) ≤ PcUBits_G N := by exact_mod_cast PcUBits_G_one N
  have h8 : (1 : ℚ) ≤ 8 ^ N := one_le_pow₀ (by norm_num)
  have hF : (1 : ℚ) ≤ N.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hX : 0 ≤ (N.factorial : ℚ) * PcUBits_G N * (PcUBits_K N ^ N * (8 ^ N * PcUBits_G N)) := by
    positivity
  have hY : (1 : ℚ) ≤ ((N : ℚ) + 1) * PcUBits_K N ^ N := by
    have : (1 : ℚ) ≤ (N : ℚ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℚ) ≤ N)]
    nlinarith
  calc _ ≤ ((N.factorial : ℚ) * PcUBits_G N * (PcUBits_K N ^ N * (8 ^ N * PcUBits_G N))) *
        (((N : ℚ) + 1) * PcUBits_K N ^ N) := le_mul_of_one_le_right hX hY
    _ = _ := by unfold PcUBits_B; ring

private theorem PcUBits_le_B0 (N : ℕ) :
    (N.factorial : ℚ) * PcUBits_G N * (PcUBits_K N ^ N * 1) ≤ PcUBits_B N := by
  refine le_trans ?_ (PcUBits_le_B1 N)
  have hG : (1 : ℚ) ≤ PcUBits_G N := by exact_mod_cast PcUBits_G_one N
  have h8 : (1 : ℚ) ≤ 8 ^ N := one_le_pow₀ (by norm_num)
  have hK : 0 ≤ PcUBits_K N ^ N := by have := PcUBits_K_one N; positivity
  have : (1 : ℚ) ≤ 8 ^ N * PcUBits_G N := by nlinarith
  gcongr

private theorem PcUBits_s (lam θ : ℕ) (hθ : θ < 4 * hch lam + 1) :
    -(2 * (hch lam : ℤ)) ≤ sθ lam θ ∧ sθ lam θ ≤ 2 * (hch lam : ℤ) := by
  unfold sθ; omega

/-- One application of `vop` with `a = a_x⟨i⟩`. -/
private theorem PcUBits_vopA (lam x i : ℕ) (r : ℤ) (E : ℕ) (f : V) (hf : f ∈ VE E)
    (hE : E ≤ 4 * hch lam) (hr : (E : ℤ) + r ≤ (4 * hch lam : ℕ)) :
    l1 (vop (abr (ax lam x) (hch lam) i) r f) ≤
      PcUBits_K (4 * hch lam) ^ (4 * hch lam) *
        (8 ^ (4 * hch lam) * PcUBits_G (4 * hch lam)) * l1 f := by
  have h := l1_vop_le (abr (ax lam x) (hch lam) i) (4 * hch lam) E r f
    (fun m hm => (PcUBits_WtLe_abr _ _ _ m hm).trans (by omega)) hf hE hr
  refine h.trans ?_
  have := l1_nonneg f
  have hK : 0 ≤ PcUBits_K (4 * hch lam) ^ (4 * hch lam) := by
    have := PcUBits_K_one (4 * hch lam); positivity
  unfold PcUBits_K at hK ⊢
  gcongr
  exact PcUBits_l1_abr lam x i

/-- One application of `vop` with `b = b_v`. -/
private theorem PcUBits_vopB (lam v : ℕ) (r : ℤ) (E : ℕ) (f : V) (hf : f ∈ VE E)
    (hE : E ≤ 4 * hch lam) (hr : (E : ℤ) + r ≤ (4 * hch lam : ℕ)) (hf1 : l1 f ≤ 1) :
    l1 (vop (bv lam v) r f) ≤ PcUBits_K (4 * hch lam) ^ (4 * hch lam) * 1 := by
  have h := l1_vop_le (bv lam v) (4 * hch lam) E r f
    (PcUBits_WtLe_of_mem (bv_mem_VE lam v) (by omega)) hf hE hr
  refine h.trans ?_
  have := l1_nonneg f
  have := l1_nonneg (bv lam v)
  have hK : 0 ≤ PcUBits_K (4 * hch lam) ^ (4 * hch lam) := by
    have := PcUBits_K_one (4 * hch lam); positivity
  unfold PcUBits_K at hK ⊢
  calc _ ≤ (((2 * (4 * hch lam) + 2) ^ 3 * 4 ^ (4 * hch lam) : ℕ) : ℚ) ^ (4 * hch lam) * 1 * 1 := by
        gcongr
        exact PcUBits_l1_bv lam v
    _ = _ := by ring

private theorem PcUBits_valA (lam θ : ℕ) (hθ : θ < 4 * hch lam + 1) (x y v : ℕ)
    (ν : Nat.Partition (hch lam)) :
    |coordE (hch lam) ν (Qs (ax lam x) (bv lam v) (hch lam) (sθ lam θ) (bv lam y))| ≤
      PcUBits_B (4 * hch lam) := by
  obtain ⟨hs1, hs2⟩ := PcUBits_s lam θ hθ
  refine (PcUBits_coord (N := 4 * hch lam) (by omega) ν _).trans ?_
  have hterm : ∀ i ∈ Finset.range (2 * hch lam + 1),
      l1 (((-1 : ℚ) ^ i) • vop (abr (ax lam x) (hch lam) i) (sθ lam θ - hch lam + i)
          (vop (bv lam v) ((hch lam : ℤ) - sθ lam θ - i) (bv lam y))) ≤
        PcUBits_K (4 * hch lam) ^ (4 * hch lam) * (8 ^ (4 * hch lam) * PcUBits_G (4 * hch lam)) * (PcUBits_K (4 * hch lam) ^ (4 * hch lam) * 1) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [l1_smul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hg := PcUBits_vop_mem (bv lam v) ((hch lam : ℤ) - sθ lam θ - i) (hch lam) (bv lam y) (bv_mem_VE lam y)
    have hg1 := PcUBits_vopB lam v ((hch lam : ℤ) - sθ lam θ - i) (hch lam) (bv lam y) (bv_mem_VE lam y) (by omega)
      (by push_cast; omega) (PcUBits_l1_bv lam y)
    refine (PcUBits_vopA lam x i (sθ lam θ - hch lam + i) _ _ hg (by omega) (by push_cast; omega)).trans ?_
    have : 0 ≤ PcUBits_K (4 * hch lam) ^ (4 * hch lam) * (8 ^ (4 * hch lam) * PcUBits_G (4 * hch lam)) := by
      have := PcUBits_K_one (4 * hch lam); positivity
    exact mul_le_mul_of_nonneg_left hg1 this
  have hsum : l1 (Qs (ax lam x) (bv lam v) (hch lam) (sθ lam θ) (bv lam y)) ≤
      ((2 * hch lam + 1 : ℕ) : ℚ) *
        (PcUBits_K (4 * hch lam) ^ (4 * hch lam) * (8 ^ (4 * hch lam) * PcUBits_G (4 * hch lam)) * (PcUBits_K (4 * hch lam) ^ (4 * hch lam) * 1)) := by
    have hQ : Qs (ax lam x) (bv lam v) (hch lam) (sθ lam θ) (bv lam y) =
        ∑ i ∈ Finset.range (2 * hch lam + 1),
          ((-1 : ℚ) ^ i) • vop (abr (ax lam x) (hch lam) i) (sθ lam θ - hch lam + i)
            (vop (bv lam v) ((hch lam : ℤ) - sθ lam θ - i) (bv lam y)) := by
      unfold Qs
      rw [LinearMap.sum_apply]
      rfl
    rw [hQ]
    refine (l1_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK := PcUBits_K_one (4 * hch lam)
  have hG : (1 : ℚ) ≤ PcUBits_G (4 * hch lam) := by exact_mod_cast PcUBits_G_one (4 * hch lam)
  have hc : ((2 * hch lam + 1 : ℕ) : ℚ) ≤ ((4 * hch lam : ℕ) : ℚ) + 1 := by
    have : 2 * hch lam + 1 ≤ (4 * hch lam) + 1 := by omega
    exact_mod_cast this
  calc ((4 * hch lam).factorial : ℚ) * PcUBits_G (4 * hch lam) * l1 (Qs (ax lam x) (bv lam v) (hch lam) (sθ lam θ) (bv lam y))
      ≤ ((4 * hch lam).factorial : ℚ) * PcUBits_G (4 * hch lam) * (((2 * hch lam + 1 : ℕ) : ℚ) *
        (PcUBits_K (4 * hch lam) ^ (4 * hch lam) * (8 ^ (4 * hch lam) * PcUBits_G (4 * hch lam)) * (PcUBits_K (4 * hch lam) ^ (4 * hch lam) * 1))) := by
        gcongr
    _ ≤ ((4 * hch lam).factorial : ℚ) * PcUBits_G (4 * hch lam) * ((((4 * hch lam : ℕ) : ℚ) + 1) *
        (PcUBits_K (4 * hch lam) ^ (4 * hch lam) * (8 ^ (4 * hch lam) * PcUBits_G (4 * hch lam)) * (PcUBits_K (4 * hch lam) ^ (4 * hch lam) * 1))) := by
        gcongr
    _ = _ := by unfold PcUBits_B; ring

private theorem PcUBits_valFr (lam θ : ℕ) (hθ : θ < 4 * hch lam + 1) (x y i : ℕ)
    (hi : i ≤ 2 * hch lam) (E : ℕ) (hE : E ≤ 4 * hch lam) (σ : Nat.Partition E) :
    |coordE E σ (vop (abr (ax lam x) (hch lam) i) (sθ lam θ - hch lam + i) (bv lam y))| ≤
      PcUBits_B (4 * hch lam) := by
  obtain ⟨hs1, hs2⟩ := PcUBits_s lam θ hθ
  refine (PcUBits_coord hE σ _).trans (le_trans ?_ (PcUBits_le_B1 _))
  have hvA := PcUBits_vopA lam x i (sθ lam θ - hch lam + i) (hch lam) (bv lam y) (bv_mem_VE lam y)
    (by omega) (by push_cast; omega)
  have hG : (0 : ℚ) ≤ PcUBits_G (4 * hch lam) := by positivity
  have hK := PcUBits_K_one (4 * hch lam)
  have h1 := PcUBits_l1_bv lam y
  have : 0 ≤ PcUBits_K (4 * hch lam) ^ (4 * hch lam) *
      (8 ^ (4 * hch lam) * PcUBits_G (4 * hch lam)) := by positivity
  gcongr
  exact hvA.trans (by nlinarith [l1_nonneg (bv lam y)])

private theorem PcUBits_eP_mem {E : ℕ} (σ : Nat.Partition E) : eP σ ∈ VE E := by
  have := eM_mem_VE σ.parts
  rwa [σ.parts_sum] at this

private theorem PcUBits_valHr (lam θ : ℕ) (hθ : θ < 4 * hch lam + 1) (v i : ℕ)
    (hi : i ≤ 2 * hch lam) (E : ℕ) (hE : E = (sθ lam θ + i).toNat) (σ : Nat.Partition E)
    (ν : Nat.Partition (hch lam)) :
    |coordE (hch lam) ν (vop (bv lam v) ((hch lam : ℤ) - sθ lam θ - i) (eP σ))| ≤
      PcUBits_B (4 * hch lam) := by
  obtain ⟨hs1, hs2⟩ := PcUBits_s lam θ hθ
  refine (PcUBits_coord (N := 4 * hch lam) (by omega) ν _).trans (le_trans ?_ (PcUBits_le_B0 _))
  have hvB := PcUBits_vopB lam v ((hch lam : ℤ) - sθ lam θ - i) E (eP σ) (PcUBits_eP_mem σ)
    (by omega) (by push_cast; omega) (PcUBits_l1_eP σ)
  have hG : (0 : ℚ) ≤ PcUBits_G (4 * hch lam) := by positivity
  gcongr

private theorem PcUBits_valHc (lam θ : ℕ) (hθ : θ < 4 * hch lam + 1) (y v i : ℕ)
    (_hi : i ≤ 2 * hch lam) (E : ℕ) (hE : E ≤ 4 * hch lam) (σ : Nat.Partition E) :
    |coordE E σ (vop (bv lam v) ((hch lam : ℤ) - sθ lam θ - i) (bv lam y))| ≤
      PcUBits_B (4 * hch lam) := by
  obtain ⟨hs1, hs2⟩ := PcUBits_s lam θ hθ
  refine (PcUBits_coord hE σ _).trans (le_trans ?_ (PcUBits_le_B0 _))
  have hvB := PcUBits_vopB lam v ((hch lam : ℤ) - sθ lam θ - i) (hch lam) (bv lam y)
    (bv_mem_VE lam y) (by omega) (by push_cast; omega) (PcUBits_l1_bv lam y)
  have hG : (0 : ℚ) ≤ PcUBits_G (4 * hch lam) := by positivity
  gcongr

private theorem PcUBits_valFc (lam θ : ℕ) (hθ : θ < 4 * hch lam + 1) (x i : ℕ)
    (hi : i ≤ 2 * hch lam) (E : ℕ) (hE : E = (2 * (hch lam : ℤ) - sθ lam θ - i).toNat)
    (σ : Nat.Partition E) (ν : Nat.Partition (hch lam)) :
    |coordE (hch lam) ν (vop (abr (ax lam x) (hch lam) i) (sθ lam θ - hch lam + i) (eP σ))| ≤
      PcUBits_B (4 * hch lam) := by
  obtain ⟨hs1, hs2⟩ := PcUBits_s lam θ hθ
  refine (PcUBits_coord (N := 4 * hch lam) (by omega) ν _).trans
    (le_trans ?_ (PcUBits_le_B1 _))
  have hvA := PcUBits_vopA lam x i (sθ lam θ - hch lam + i) E (eP σ) (PcUBits_eP_mem σ)
    (by omega) (by push_cast; omega)
  have hG : (0 : ℚ) ≤ PcUBits_G (4 * hch lam) := by positivity
  have hK := PcUBits_K_one (4 * hch lam)
  have h1 := PcUBits_l1_eP σ
  have : 0 ≤ PcUBits_K (4 * hch lam) ^ (4 * hch lam) *
      (8 ^ (4 * hch lam) * PcUBits_G (4 * hch lam)) := by positivity
  gcongr
  exact hvA.trans (by nlinarith [l1_nonneg (eP σ)])

/-- Integrality: `|toZ q| = |q|` for the values. -/
private theorem PcUBits_toZ {v : V} (hv : v ∈ Lam) (E : ℕ) (ν : Nat.Partition E) (M : ℕ)
    (h : |coordE E ν v| ≤ (2 : ℚ) ^ M) : |toZ (coordE E ν v)| ≤ (2 : ℤ) ^ M := by
  have h1 := toZ_coordE hv E ν
  have h2 : |((toZ (coordE E ν v) : ℤ) : ℚ)| ≤ (2 : ℚ) ^ M := by rw [h1]; exact h
  exact_mod_cast h2

/-- The crude size bound. -/
private theorem PcUBits_big (N P Q : ℕ) (hQ : 1 ≤ Q) (hN : N ≤ Q) (hP : P ≤ Q) :
    N.factorial * (P * P.factorial * N.factorial ^ P) * (N + 1) *
        ((2 * N + 2) ^ 3 * 4 ^ N) ^ (2 * N) * 8 ^ N * (P * P.factorial * N.factorial ^ P)
      ≤ 2 ^ (32 * Q ^ 3) := by
  have hQQ : Q ≤ 2 ^ Q := (Nat.lt_two_pow_self).le
  have hN1 : N + 1 ≤ 2 ^ Q := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) hN)
  have hF : N.factorial ≤ 2 ^ (Q * Q) := by
    calc N.factorial ≤ N ^ N := Nat.factorial_le_pow N
      _ ≤ (2 ^ Q) ^ Q := by
          calc N ^ N ≤ (2 ^ Q) ^ N := Nat.pow_le_pow_left (hN.trans hQQ) N
            _ ≤ _ := Nat.pow_le_pow_right (Nat.two_pow_pos _) hN
      _ = _ := by rw [← pow_mul]
  have hPf : P.factorial ≤ 2 ^ (Q * Q) := by
    calc P.factorial ≤ P ^ P := Nat.factorial_le_pow P
      _ ≤ (2 ^ Q) ^ Q := by
          calc P ^ P ≤ (2 ^ Q) ^ P := Nat.pow_le_pow_left (hP.trans hQQ) P
            _ ≤ _ := Nat.pow_le_pow_right (Nat.two_pow_pos _) hP
      _ = _ := by rw [← pow_mul]
  have hFP : N.factorial ^ P ≤ 2 ^ (Q * Q * Q) := by
    calc N.factorial ^ P ≤ (2 ^ (Q * Q)) ^ P := Nat.pow_le_pow_left hF P
      _ ≤ (2 ^ (Q * Q)) ^ Q := Nat.pow_le_pow_right (Nat.two_pow_pos _) hP
      _ = _ := by rw [← pow_mul]
  have hG : P * P.factorial * N.factorial ^ P ≤ 2 ^ (Q + Q * Q + Q * Q * Q) := by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hP.trans hQQ) hPf) hFP
  have h2N : 2 * N + 2 ≤ 2 ^ (Q + 1) := by rw [pow_succ]; omega
  have hK : (2 * N + 2) ^ 3 * 4 ^ N ≤ 2 ^ (3 * (Q + 1) + 2 * Q) := by
    rw [pow_add]
    apply Nat.mul_le_mul
    · rw [mul_comm 3, pow_mul]
      exact Nat.pow_le_pow_left h2N 3
    · rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hN)
  have hK2 : ((2 * N + 2) ^ 3 * 4 ^ N) ^ (2 * N) ≤ 2 ^ ((3 * (Q + 1) + 2 * Q) * (2 * Q)) := by
    rw [pow_mul 2 (3 * (Q + 1) + 2 * Q)]
    calc ((2 * N + 2) ^ 3 * 4 ^ N) ^ (2 * N) ≤ (2 ^ (3 * (Q + 1) + 2 * Q)) ^ (2 * N) :=
          Nat.pow_le_pow_left hK _
      _ ≤ _ := Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.mul_le_mul_left _ hN)
  have h8 : 8 ^ N ≤ 2 ^ (3 * Q) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc _ ≤ 2 ^ (Q * Q) * 2 ^ (Q + Q * Q + Q * Q * Q) * 2 ^ Q *
        2 ^ ((3 * (Q + 1) + 2 * Q) * (2 * Q)) * 2 ^ (3 * Q) * 2 ^ (Q + Q * Q + Q * Q * Q) := by
        gcongr
    _ = 2 ^ (Q * Q + (Q + Q * Q + Q * Q * Q) + Q + (3 * (Q + 1) + 2 * Q) * (2 * Q) + 3 * Q +
          (Q + Q * Q + Q * Q * Q)) := by simp only [pow_add]
    _ ≤ _ := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h1 : Q ≤ Q * Q := Nat.le_mul_of_pos_left _ hQ
        have h2 : Q * Q ≤ Q * Q * Q := Nat.le_mul_of_pos_right _ hQ
        nlinarith

private theorem PcUBits_B_le : ∃ c₁ : ℕ, ∀ lam : ℕ, 1 ≤ lam →
    PcUBits_B (4 * hch lam) ≤ (2 : ℚ) ^ (2 ^ (c₁ * lam)) := by
  obtain ⟨c, hc⟩ := PcUBits_size
  refine ⟨5 + 3 * c, fun lam hl => ?_⟩
  obtain ⟨h1, h2⟩ := hc lam hl
  have hQ : 1 ≤ 2 ^ (c * lam) := Nat.one_le_two_pow
  have hbig := PcUBits_big (4 * hch lam) (pcount (4 * hch lam)) (2 ^ (c * lam)) hQ h1 h2
  have hexp : 32 * (2 ^ (c * lam)) ^ 3 ≤ 2 ^ ((5 + 3 * c) * lam) := by
    rw [← pow_mul, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hnat := hbig.trans (Nat.pow_le_pow_right (by norm_num) hexp)
  have hq : PcUBits_B (4 * hch lam) =
      (((4 * hch lam).factorial * (pcount (4 * hch lam) * (pcount (4 * hch lam)).factorial *
          (4 * hch lam).factorial ^ pcount (4 * hch lam)) * (4 * hch lam + 1) *
        ((2 * (4 * hch lam) + 2) ^ 3 * 4 ^ (4 * hch lam)) ^ (2 * (4 * hch lam)) *
          8 ^ (4 * hch lam) *
        (pcount (4 * hch lam) * (pcount (4 * hch lam)).factorial *
          (4 * hch lam).factorial ^ pcount (4 * hch lam)) : ℕ) : ℚ) := by
    unfold PcUBits_B PcUBits_G PcUBits_K
    push_cast
    ring
  rw [hq]
  exact_mod_cast hnat

/-! ### The explicit enumeration reduces to Part A's -/

private theorem PcUBits_muU (lam x : ℕ) : ∃ x', muP lam x' = muU lam x := by
  refine ⟨(Fintype.equivFin _ (muU lam x)).val, ?_⟩
  unfold muP
  have h := (Fintype.equivFin (Nat.Partition (hch lam)) (muU lam x)).isLt
  have : (⟨(Fintype.equivFin _ (muU lam x)).val % Fintype.card (Nat.Partition (hch lam)),
      Nat.mod_lt _ Fintype.card_pos⟩ : Fin _) = Fintype.equivFin _ (muU lam x) := by
    ext; exact Nat.mod_eq_of_lt h
  rw [this, Equiv.symm_apply_apply]

private theorem PcUBits_ax (lam x : ℕ) : ∃ x', axU lam x = ax lam x' ∧ bvU lam x = bv lam x' := by
  obtain ⟨x', hx'⟩ := PcUBits_muU lam x
  exact ⟨x', by unfold axU ax fx; rw [hx'], by unfold bvU bv; rw [hx']⟩

private theorem PcUBits_rowL_fst (h : ℕ) (s : ℤ) (ℓ : ℕ) (hℓ : ℓ < (rowL h s).length) :
    ((rowL h s).getD ℓ (0, [])).1 ≤ 2 * h := by
  rw [List.getD_eq_getElem _ _ hℓ]
  have := ((mem_rowL h s _).mp (List.getElem_mem hℓ)).1
  omega

private theorem PcUBits_colL_fst (h : ℕ) (s : ℤ) (ℓ : ℕ) (hℓ : ℓ < (colL h s).length) :
    ((colL h s).getD ℓ (0, [])).1 ≤ 2 * h := by
  rw [List.getD_eq_getElem _ _ hℓ]
  have := ((mem_colL h s _).mp (List.getElem_mem hℓ)).1
  omega

/-- **PU05.** All values have at most `2^{c₁λ}` bits. -/
theorem piecesU_bits : ∃ c₁ : ℕ, ∀ lam : ℕ, 1 ≤ lam → ∀ θ : ℕ, θ < 4 * hch lam + 1 →
    ∀ a b ℓ x y u v : ℕ,
      |ApcU lam θ x y u v| ≤ (2 : ℤ) ^ (2 ^ (c₁ * lam)) ∧
      |frU lam θ a b ℓ| ≤ (2 : ℤ) ^ (2 ^ (c₁ * lam)) ∧
      |hrU lam θ a b ℓ| ≤ (2 : ℤ) ^ (2 ^ (c₁ * lam)) ∧
      |fcU lam θ a b ℓ| ≤ (2 : ℤ) ^ (2 ^ (c₁ * lam)) ∧
      |hcU lam θ a b ℓ| ≤ (2 : ℤ) ^ (2 ^ (c₁ * lam)) := by
  obtain ⟨c₁, hc₁⟩ := PcUBits_B_le
  refine ⟨c₁, fun lam hl θ hθ a b ℓ x y u v => ?_⟩
  have hB := hc₁ lam hl
  obtain ⟨hs1, hs2⟩ := PcUBits_s lam θ hθ
  have h0 : |(0 : ℤ)| ≤ (2 : ℤ) ^ (2 ^ (c₁ * lam)) := by rw [abs_zero]; positivity
  obtain ⟨a', ha1, ha2⟩ := PcUBits_ax lam a
  obtain ⟨b', hb1, hb2⟩ := PcUBits_ax lam b
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold ApcU
    obtain ⟨x', hx1, -⟩ := PcUBits_ax lam x
    obtain ⟨y', -, hy2⟩ := PcUBits_ax lam y
    obtain ⟨v', -, hv2⟩ := PcUBits_ax lam v
    split_ifs
    · rw [hx1, hy2, hv2]
      exact PcUBits_toZ (Qs_mem_Lam (ax_mem_Lam lam x') (bv_mem_Lam lam v') (bv_mem_Lam lam y') _ _)
        _ _ _ ((PcUBits_valA lam θ hθ x' y' v' _).trans hB)
    · exact h0
  · unfold frU
    split_ifs with hℓ
    · have hi := PcUBits_rowL_fst _ _ _ hℓ.1
      generalize (rowL (hch lam) (sθ lam θ)).getD ℓ (0, []) = p at hi ⊢
      obtain ⟨i, σ⟩ := p
      dsimp only at hi ⊢
      rw [ha1, hb2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact PcUBits_toZ (claim1 (abr_mem_Lam (ax_mem_Lam lam a') _ _) _ (bv_mem_Lam lam b'))
        _ _ _ ((PcUBits_valFr lam θ hθ a' b' i hi _ (by omega) _).trans hB)
    · exact h0
  · unfold hrU
    split_ifs with hℓ
    · have hi := PcUBits_rowL_fst _ _ _ hℓ.1
      generalize (rowL (hch lam) (sθ lam θ)).getD ℓ (0, []) = p at hi ⊢
      obtain ⟨i, σ⟩ := p
      dsimp only at hi ⊢
      rw [hb2]
      exact PcUBits_toZ (claim1 (bv_mem_Lam lam b') _ (eM_mem_Lam _))
        _ _ _ ((PcUBits_valHr lam θ hθ b' i hi _ rfl _ _).trans hB)
    · exact h0
  · unfold fcU
    split_ifs with hℓ
    · have hi := PcUBits_colL_fst _ _ _ hℓ.1
      generalize (colL (hch lam) (sθ lam θ)).getD ℓ (0, []) = p at hi ⊢
      obtain ⟨i, σ⟩ := p
      dsimp only at hi ⊢
      rw [ha1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact PcUBits_toZ (claim1 (abr_mem_Lam (ax_mem_Lam lam a') _ _) _ (eM_mem_Lam _))
        _ _ _ ((PcUBits_valFc lam θ hθ a' i hi _ rfl _ _).trans hB)
    · exact h0
  · unfold hcU
    split_ifs with hℓ
    · have hi := PcUBits_colL_fst _ _ _ hℓ.1
      generalize (colL (hch lam) (sθ lam θ)).getD ℓ (0, []) = p at hi ⊢
      obtain ⟨i, σ⟩ := p
      dsimp only at hi ⊢
      rw [ha2, hb2]
      exact PcUBits_toZ (claim1 (bv_mem_Lam lam b') _ (bv_mem_Lam lam a'))
        _ _ _ ((PcUBits_valHc lam θ hθ a' b' i hi _ (by omega) _).trans hB)
    · exact h0

end RingCSP.Unif
