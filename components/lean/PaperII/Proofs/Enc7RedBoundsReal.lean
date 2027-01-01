import PaperII.Proofs.Enc7RedBoundsLen

/-! Bounds half of `RedF.EncReductionFixedExplicit`: `K`, `E_1` and the real estimates (the
number of pairs, the number of variables of `𝒬_∅`, scopes of `N^{3/4 + ε}` variables). -/

namespace PaperII.Batch7.Proofs.RedBounds

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.RedF PaperII.Batch7.Proofs

open Classical

noncomputable section

variable (x : RedInput)

/-! ### `K` and `E_1` (no normal-form hypothesis needed) -/

section K

variable {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C)
include hC h

lemma Kf_E1_nat : Kf x C ≤ 72 * (K0 B C * ((x.Nfix + 1) * x.lamR)) + 7 * x.μ' ∧
    E1 x C ≤ 23 * (K0 B C * ((x.Nfix + 1) * x.lamR)) + 2 * x.μ' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := basic_bounds hC x h
  have hc := ceil_nV_le x
  set P := K0 B C * ((x.Nfix + 1) * x.lamR)
  have hR1 : R1 x C ≤ 22 * P + 2 * x.μ' := by
    unfold R1 H' H0; omega
  refine ⟨?_, ?_⟩
  · unfold Kf H' H0
    have : M1 x * (2 * lν x + 1) = 2 * (M1 x * lν x) + M1 x := by ring
    omega
  · unfold E1; omega

lemma Kf_real : (Kf x C : ℝ) ≤ (144 * K0 B C + 7 : ℕ) * ((x.Nfix : ℝ) * x.lamR + x.μ' + 1) := by
  have hKf := (Kf_E1_nat x hC h).1
  have hNl := Nlam_le x
  set P := K0 B C * ((x.Nfix + 1) * x.lamR) with hP
  have hPr : (P : ℝ) ≤ K0 B C * (2 * ((x.Nfix : ℝ) * x.lamR + 1)) := by
    rw [hP]; push_cast
    have : (((x.Nfix + 1) * x.lamR : ℕ) : ℝ) ≤ ((2 * (x.Nfix * x.lamR + 1) : ℕ) : ℝ) := by
      exact_mod_cast hNl
    push_cast at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hpos : (0 : ℝ) ≤ (x.Nfix : ℝ) * x.lamR := by positivity
  have hμ : (0 : ℝ) ≤ x.μ' := by positivity
  have hK : (1 : ℝ) ≤ K0 B C := by exact_mod_cast (show 1 ≤ K0 B C by unfold K0; omega)
  have : (Kf x C : ℝ) ≤ 72 * P + 7 * x.μ' := by exact_mod_cast hKf
  rw [Nat.cast_add, Nat.cast_mul]
  generalize (K0 B C : ℝ) = kk at *
  norm_num
  nlinarith

lemma Kf_Q : Kf x C ≤ (72 * K0 B C + 7) * Qp x ^ 2 := by
  have hKf := (Kf_E1_nat x hC h).1
  have hl := lam_Q x hC h
  rw [pow_one] at hl
  have h1 : (x.Nfix + 1) * x.lamR ≤ Qp x ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by unfold Qp; omega) (by omega)
  have h2 : x.μ' ≤ Qp x ^ 2 := le_trans (by unfold Qp; omega) (Nat.le_self_pow (by norm_num) _)
  have := Nat.mul_le_mul_left (K0 B C) h1
  nlinarith

lemma E1_Q : E1 x C + 1 ≤ (23 * K0 B C + 3) * Qp x ^ 2 := by
  have hE := (Kf_E1_nat x hC h).2
  have hl := lam_Q x hC h
  rw [pow_one] at hl
  have h1 : (x.Nfix + 1) * x.lamR ≤ Qp x ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by unfold Qp; omega) (by omega)
  have h2 : x.μ' + 1 ≤ Qp x ^ 2 := le_trans (by unfold Qp; omega) (Nat.le_self_pow (by norm_num) _)
  have := Nat.mul_le_mul_left (K0 B C) h1
  nlinarith

/-- The factor `(D |V(Γ)| + 1) · 2 (E_1 + 1)` of the number of pairs. -/
lemma classes_Q : (D x C * nV x + 1) * (2 * (E1 x C + 1)) ≤
    ((10 * (max B 2) ^ 2 * (C + 2) + 1) * (2 * (23 * K0 B C + 3))) * Qp x ^ (2 + 2) := by
  have hQ : 1 ≤ Qp x := by have := Q_two x hC h; omega
  refine cmb_mul ?_ ?_
  · have := cmb_mul (D_Q x hC h) (nV_Q x hC h)
    have h1 := cmb_const (a := 1 + 1) hQ 1
    rw [mul_comm (D x C)] at *
    have := cmb_add (cmb_mul (nV_Q x hC h) (D_Q x hC h)) h1
    calc _ ≤ _ := this
      _ = _ := by ring_nf
  · have := E1_Q x hC h
    rw [mul_assoc 2]; omega

end K

/-! ### Real estimates -/

lemma logb_two_pow_nat (m : ℕ) : Real.logb 2 ((2 : ℝ) ^ m) = m := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

lemma logb_le_of_le_two_pow {y : ℝ} {m : ℕ} (hy : 0 < y) (h : y ≤ 2 ^ m) : Real.logb 2 y ≤ m := by
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hy h
  rwa [logb_two_pow_nat] at this

lemma N2_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) : x.Nfix + 2 ≤ 2 ^ ((C + 2) * ellR x) := by
  have hN := Nfix_le x h
  have hL := n0_le_LL x
  have hL1 := LL_pos x
  have h1 : x.I0.n0 ^ C ≤ (2 ^ LL x) ^ C := Nat.pow_le_pow_left (by omega) _
  have h2 : x.I0.n0 + 2 ≤ (2 ^ LL x) ^ C :=
    hL.trans (by calc 2 ^ LL x = (2 ^ LL x) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_two_pow) hC)
  have e : (2 : ℕ) ^ ((C + 2) * ellR x) = 2 ^ (2 * ellR x) * (2 ^ LL x) ^ C := by
    rw [ellR_eq, ← pow_mul, ← pow_add]; congr 1; ring
  have h3 : 4 ≤ 2 ^ (2 * ellR x) := by
    rw [ellR_eq]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [e]
  nlinarith

lemma logbN_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) :
    Real.logb 2 ((x.Nfix : ℝ) + 2) ≤ ((C + 2) * ellR x : ℕ) := by
  apply logb_le_of_le_two_pow (by positivity)
  exact_mod_cast N2_le x hC h

lemma one_le_logbN : (1 : ℝ) ≤ Real.logb 2 ((x.Nfix : ℝ) + 2) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  simp

lemma N_div_ell_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) :
    (x.Nfix : ℝ) / ellR x ≤ (C + 2) * ((x.Nfix : ℝ) / Real.logb 2 ((x.Nfix : ℝ) + 2)) := by
  have h1 := logbN_le x hC h
  have h2 := one_le_logbN x
  have hl : (0 : ℝ) < ellR x := by have := LL_pos x; rw [ellR_eq]; exact_mod_cast this
  push_cast at h1
  rw [div_le_iff₀ hl, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  have hN : (0 : ℝ) ≤ x.Nfix := by positivity
  nlinarith

lemma logb_two_lam_pos : (1 : ℝ) ≤ Real.logb 2 (2 * (x.lamR : ℝ)) := by
  have := lam_pos x
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  have : (1 : ℝ) ≤ x.lamR := by exact_mod_cast this
  simp; linarith

lemma logb_two_lam_le : Real.logb 2 (2 * (x.lamR : ℝ)) ≤ 2 * x.lamR := by
  have hl : (1 : ℝ) ≤ x.lamR := by exact_mod_cast lam_pos x
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
  have : (2 : ℝ) * x.lamR ≤ 2 ^ ((2 : ℝ) * x.lamR) := by
    have hn : 2 * x.lamR ≤ 2 ^ (2 * x.lamR) := Nat.lt_two_pow_self.le
    have : ((2 * x.lamR : ℕ) : ℝ) ≤ ((2 ^ (2 * x.lamR) : ℕ) : ℝ) := by exact_mod_cast hn
    rw [show (2 : ℝ) * x.lamR = ((2 * x.lamR : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast hn
  exact this

/-- `N ≤ 2((Nλ² + λμ')/log₂(2λ) + 1)`. -/
lemma N_le_nXbound :
    (x.Nfix : ℝ) ≤ 2 * (((x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ') /
      Real.logb 2 (2 * (x.lamR : ℝ)) + 1) := by
  have h1 := logb_two_lam_pos x
  have h2 := logb_two_lam_le x
  have hl : (1 : ℝ) ≤ x.lamR := by exact_mod_cast lam_pos x
  have hN : (0 : ℝ) ≤ x.Nfix := by positivity
  have hμ : (0 : ℝ) ≤ (x.lamR : ℝ) * x.μ' := by positivity
  set L := Real.logb 2 (2 * (x.lamR : ℝ))
  have : (x.Nfix : ℝ) * L ≤ 2 * ((x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ') := by
    have e1 : (x.Nfix : ℝ) * L ≤ (x.Nfix : ℝ) * (2 * x.lamR) := mul_le_mul_of_nonneg_left h2 hN
    have e2 : (x.Nfix : ℝ) * x.lamR ≤ (x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hN; nlinarith
    nlinarith
  have : (x.Nfix : ℝ) / 2 ≤ ((x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ') / L := by
    rw [le_div_iff₀ (by linarith)]; linarith
  linarith

lemma Qp_real_pow (a : ℕ) :
    ((Qp x ^ a : ℕ) : ℝ) = (2 : ℝ) ^ (Real.logb 2 ((x.Nfix : ℝ) + x.μ' + 2) * a) := by
  have hq : (0 : ℝ) < (x.Nfix : ℝ) + x.μ' + 2 := by positivity
  rw [Real.rpow_mul_natCast (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hq]
  unfold Qp; push_cast; ring

lemma nat_le_two_rpow (K : ℕ) : (K : ℝ) ≤ (2 : ℝ) ^ (K : ℝ) := by
  rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le

/-- The number of pairs of the main branch, from the number of outer indices. -/
lemma pairs_real {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) (hN : 1 ≤ x.Nfix) {c1 : ℝ} (hc1 : 0 < c1)
    {K a X Y : ℕ} (hX : X ≤ K * Qp x ^ a * Y)
    (hY : (Y : ℝ) ≤ (2 : ℝ) ^ (c1 * ((x.Nfix : ℝ) / ellR x +
      Real.sqrt x.Nfix * x.lamR * Real.logb 2 ((x.Nfix : ℝ) + x.μ' + 2) + 1))) :
    (X : ℝ) ≤ (2 : ℝ) ^ ((c1 * (C + 2) + c1 + a + K) * ((x.Nfix : ℝ) / Real.logb 2 (x.Nfix + 2) +
      Real.sqrt x.Nfix * x.lamR * Real.logb 2 ((x.Nfix : ℝ) + x.μ' + 2) + 1)) := by
  set L := Real.logb 2 ((x.Nfix : ℝ) + x.μ' + 2)
  set S := Real.sqrt x.Nfix * x.lamR * L
  set u := (x.Nfix : ℝ) / Real.logb 2 (x.Nfix + 2)
  have hL : 1 ≤ L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; simp; positivity
  have hsq : 1 ≤ Real.sqrt x.Nfix := by
    rw [Real.one_le_sqrt]; exact_mod_cast hN
  have hl : (1 : ℝ) ≤ x.lamR := by exact_mod_cast lam_pos x
  have hS : L ≤ S := by
    have : 1 ≤ Real.sqrt x.Nfix * x.lamR := by nlinarith
    unfold S; nlinarith
  have hu : 0 ≤ u := by
    have := one_le_logbN x; unfold u; positivity
  have hNl := N_div_ell_le x hC h
  have hNl0 : 0 ≤ (x.Nfix : ℝ) / ellR x := by positivity
  have h1 : (X : ℝ) ≤ (K : ℝ) * ((Qp x ^ a : ℕ) : ℝ) * Y := by exact_mod_cast hX
  rw [Qp_real_pow] at h1
  have h2 : (X : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) + L * a + c1 * ((x.Nfix : ℝ) / ellR x + S + 1)) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
    refine h1.trans ?_
    gcongr
    exact nat_le_two_rpow K
  refine h2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have e1 : c1 * ((x.Nfix : ℝ) / ellR x) ≤ c1 * (C + 2) * u := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hNl hc1.le
  have e2 : L * a ≤ a * S := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hS (by positivity)
  have hK : (0 : ℝ) ≤ K := by positivity
  have ha : (0 : ℝ) ≤ a := by positivity
  have hC' : (0 : ℝ) ≤ C := by positivity
  have hS0 : 0 ≤ S := by linarith
  nlinarith [mul_nonneg hK hu, mul_nonneg hK hS0, mul_nonneg ha hu, mul_nonneg hc1.le hu,
    mul_nonneg (mul_nonneg hc1.le hC') hS0, mul_nonneg (mul_nonneg hc1.le hC') hu,
    mul_nonneg ha hS0]

/-! ### Scopes of `N^{3/4 + ε}` variables -/

/-- `ℓ + 1 ≤ 3 + log₂ N` for `N ≥ 2`. -/
lemma ell_succ_le (hN : 2 ≤ x.Nfix) : (ellR x : ℝ) + 1 ≤ 3 + Real.logb 2 x.Nfix := by
  set m := Nat.clog 2 (x.Nfix + 2)
  have h1 : ellR x ≤ m := by
    rw [ellR_eq]; unfold LL ell
    exact Nat.clog_mono_right 2 (by unfold RedInput.Nfix; omega)
  have h2 : 2 ^ m.pred < x.Nfix + 2 := Nat.pow_pred_clog_lt_self 2 (by omega)
  have h3 : 2 ^ m.pred < 2 * x.Nfix := by omega
  have hNr : (2 : ℝ) ≤ x.Nfix := by exact_mod_cast hN
  have h4 : (m.pred : ℝ) < Real.logb 2 (2 * x.Nfix) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast h3
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at h4
  have h5 : (m : ℝ) ≤ m.pred + 1 := by
    have : m ≤ m.pred + 1 := by rw [Nat.pred_eq_sub_one]; omega
    exact_mod_cast this
  have h6 : (ellR x : ℝ) ≤ m := by exact_mod_cast h1
  linarith

lemma ell_succ_le_rpow (hN : 2 ≤ x.Nfix) {δ : ℝ} (hδ : 0 < δ) :
    (ellR x : ℝ) + 1 ≤ (3 + 1 / (δ * Real.log 2)) * (x.Nfix : ℝ) ^ δ := by
  have h1 := ell_succ_le x hN
  have hNr : (2 : ℝ) ≤ x.Nfix := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : Real.logb 2 x.Nfix ≤ (x.Nfix : ℝ) ^ δ / (δ * Real.log 2) := by
    unfold Real.logb
    rw [div_le_div_iff₀ hl2 (by positivity)]
    have := Real.log_le_rpow_div (x := x.Nfix) (by positivity) hδ
    rw [le_div_iff₀ hδ] at this
    nlinarith
  have h3 : 1 ≤ (x.Nfix : ℝ) ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have : (x.Nfix : ℝ) ^ δ / (δ * Real.log 2) = 1 / (δ * Real.log 2) * (x.Nfix : ℝ) ^ δ := by ring
  rw [this] at h2
  nlinarith

lemma scope_asymp {c1 : ℝ} (hc1 : 0 < c1) {ε : ℝ} (hε : 0 < ε) : ∃ N1 : ℕ, 2 ≤ N1 ∧
    ∀ x : RedInput, N1 ≤ x.Nfix →
      c1 * ((x.Nfix : ℝ) + 1) ^ ((3 : ℝ) / 4) * ((ellR x : ℝ) + 1) ^ c1 ≤
        (x.Nfix : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  set δ := ε / (2 * c1) with hδ
  have hδp : 0 < δ := by positivity
  set A := 3 + 1 / (δ * Real.log 2)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := by positivity
  set M := 2 * c1 * A ^ c1
  have hM : 0 < M := by positivity
  refine ⟨max 2 ⌈M ^ (2 / ε)⌉₊, le_max_left _ _, fun x hN => ?_⟩
  have hN2 : 2 ≤ x.Nfix := le_trans (le_max_left _ _) hN
  have hNr : (2 : ℝ) ≤ x.Nfix := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) ≤ x.Nfix := by linarith
  -- `(ℓ + 1)^c₁ ≤ A^c₁ N^{ε/2}`
  have h1 : ((ellR x : ℝ) + 1) ^ c1 ≤ A ^ c1 * (x.Nfix : ℝ) ^ (ε / 2) := by
    have := ell_succ_le_rpow x hN2 hδp
    calc ((ellR x : ℝ) + 1) ^ c1 ≤ (A * (x.Nfix : ℝ) ^ δ) ^ c1 :=
          Real.rpow_le_rpow (by positivity) this hc1.le
      _ = A ^ c1 * (x.Nfix : ℝ) ^ (ε / 2) := by
          rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul hN0]
          congr 2; rw [hδ]; field_simp
  -- `(N + 1)^{3/4} ≤ 2 N^{3/4}`
  have h2 : ((x.Nfix : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤ 2 * (x.Nfix : ℝ) ^ ((3 : ℝ) / 4) := by
    calc ((x.Nfix : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤ (2 * (x.Nfix : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = 2 ^ ((3 : ℝ) / 4) * (x.Nfix : ℝ) ^ ((3 : ℝ) / 4) := Real.mul_rpow (by norm_num) hN0
      _ ≤ 2 * (x.Nfix : ℝ) ^ ((3 : ℝ) / 4) := by
          gcongr
          calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  -- `M ≤ N^{ε/2}`
  have h3 : M ≤ (x.Nfix : ℝ) ^ (ε / 2) := by
    have hc : M ^ (2 / ε) ≤ (x.Nfix : ℝ) := by
      have : (⌈M ^ (2 / ε)⌉₊ : ℝ) ≤ x.Nfix := by exact_mod_cast le_trans (le_max_right _ _) hN
      exact (Nat.le_ceil _).trans this
    calc M = (M ^ (2 / ε)) ^ (ε / 2) := by
          rw [← Real.rpow_mul hM.le]; field_simp; rw [Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hc (by positivity)
  have e : (x.Nfix : ℝ) ^ ((3 : ℝ) / 4 + ε) =
      (x.Nfix : ℝ) ^ ((3 : ℝ) / 4) * (x.Nfix : ℝ) ^ (ε / 2) * (x.Nfix : ℝ) ^ (ε / 2) := by
    rw [mul_assoc, ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    congr 1; ring
  rw [e]
  have p1 : 0 ≤ (x.Nfix : ℝ) ^ ((3 : ℝ) / 4) := by positivity
  have p2 : 0 ≤ (x.Nfix : ℝ) ^ (ε / 2) := by positivity
  calc c1 * ((x.Nfix : ℝ) + 1) ^ ((3 : ℝ) / 4) * ((ellR x : ℝ) + 1) ^ c1
      ≤ c1 * (2 * (x.Nfix : ℝ) ^ ((3 : ℝ) / 4)) * (A ^ c1 * (x.Nfix : ℝ) ^ (ε / 2)) := by
        gcongr
    _ = M * ((x.Nfix : ℝ) ^ ((3 : ℝ) / 4) * (x.Nfix : ℝ) ^ (ε / 2)) := by unfold M; ring
    _ ≤ (x.Nfix : ℝ) ^ (ε / 2) * ((x.Nfix : ℝ) ^ ((3 : ℝ) / 4) * (x.Nfix : ℝ) ^ (ε / 2)) := by
        gcongr
    _ = _ := by ring

end

end PaperII.Batch7.Proofs.RedBounds

#print axioms PaperII.Batch7.Proofs.RedBounds.pairs_real
#print axioms PaperII.Batch7.Proofs.RedBounds.scope_asymp
