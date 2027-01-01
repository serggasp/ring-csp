/-
Paper II, Appendix A, Part G: the numbers of `enc:locality` for the standard parameters
(`t_i = 2^{2^i+i+1}`, `P_i = Π_{j<i} t_j`): the sums `Σ_i (i+1)² 4^i t_i n / P_i = O(n)`,
`m_ret`, `m_host`, `Σ e_i ⌊n/P_i⌋`, and the bounds on `h`.
-/
import PaperII.Proofs.Enc8Strip
import PaperII.Spec.Batch8c

namespace PaperII.Batch8

namespace G

namespace Enc8Numbers

open Finset

lemma poly_le : ∀ i, 4 ≤ i → (i + 2) ^ 2 * 8 ≤ (i + 1) ^ 2 * 2 ^ i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 3) ^ 2 ≤ 2 * (k + 2) ^ 2 := by nlinarith
    have h2 : (k + 1) ^ 2 ≤ (k + 2) ^ 2 := by nlinarith
    calc (k + 1 + 2) ^ 2 * 8 = (k + 3) ^ 2 * 8 := by ring
      _ ≤ 2 * (k + 2) ^ 2 * 8 := by nlinarith
      _ ≤ 2 * ((k + 1) ^ 2 * 2 ^ k) := by nlinarith
      _ ≤ 2 * ((k + 2) ^ 2 * 2 ^ k) := by nlinarith [Nat.one_le_two_pow (n := k)]
      _ = (k + 1 + 1) ^ 2 * 2 ^ (k + 1) := by ring

lemma PStd_succ (i : ℕ) : PStd (i + 1) = PStd i * tStd i := by
  unfold PStd; rw [prod_range_succ]

lemma tStd_succ (i : ℕ) : tStd (i + 1) * 2 ^ i = tStd i ^ 2 := by
  unfold tStd; rw [← pow_mul, ← pow_add]; congr 1; rw [pow_succ]; ring

/-- `(i+1)² 8^i t_i ≤ 2^{13} P_i`. -/
lemma key_le : ∀ i, (i + 1) ^ 2 * 8 ^ i * tStd i ≤ 2 ^ 13 * PStd i := by
  intro i
  rcases Nat.lt_or_ge i 4 with hi | hi
  · interval_cases i <;> simp [tStd, PStd, prod_range_succ]
  · induction i, hi using Nat.le_induction with
    | base => simp [tStd, PStd, prod_range_succ]
    | succ k hk ih =>
      have hp := poly_le k hk
      have ht := tStd_succ k
      have h2 : 0 < 2 ^ k := by positivity
      -- `(k+2)² 8^{k+1} t_{k+1} ≤ (k+1)² 8^k t_k²`
      have hstep : (k + 2) ^ 2 * 8 ^ (k + 1) * tStd (k + 1) ≤ (k + 1) ^ 2 * 8 ^ k * tStd k ^ 2 := by
        have : (k + 2) ^ 2 * 8 * (tStd (k + 1) * 2 ^ k) ≤ (k + 1) ^ 2 * 2 ^ k * (tStd (k + 1) * 2 ^ k) :=
          Nat.mul_le_mul_right _ hp
        rw [ht] at this
        have e1 : (k + 2) ^ 2 * 8 ^ (k + 1) * tStd (k + 1) * 2 ^ k =
            8 ^ k * ((k + 2) ^ 2 * 8 * tStd k ^ 2) := by rw [← ht]; ring
        have e2 : (k + 1) ^ 2 * 8 ^ k * tStd k ^ 2 * 2 ^ k = 8 ^ k * ((k + 1) ^ 2 * 2 ^ k * tStd k ^ 2) := by
          ring
        have : (k + 2) ^ 2 * 8 ^ (k + 1) * tStd (k + 1) * 2 ^ k ≤ (k + 1) ^ 2 * 8 ^ k * tStd k ^ 2 * 2 ^ k := by
          rw [e1, e2]; exact Nat.mul_le_mul_left _ this
        exact Nat.le_of_mul_le_mul_right this h2
      calc (k + 1 + 1) ^ 2 * 8 ^ (k + 1) * tStd (k + 1) = (k + 2) ^ 2 * 8 ^ (k + 1) * tStd (k + 1) := by ring
        _ ≤ (k + 1) ^ 2 * 8 ^ k * tStd k ^ 2 := hstep
        _ = ((k + 1) ^ 2 * 8 ^ k * tStd k) * tStd k := by ring
        _ ≤ 2 ^ 13 * PStd k * tStd k := Nat.mul_le_mul_right _ ih
        _ = 2 ^ 13 * PStd (k + 1) := by rw [PStd_succ]; ring

lemma PStd_pos (i : ℕ) : 0 < PStd i := prod_pos fun j _ => Nat.one_le_two_pow

lemma ratio_sq (i : ℕ) : ((i + 1) ^ 2 * 4 ^ i * tStd i : ℝ) / PStd i ≤ 2 ^ 13 * (1 / 2) ^ i := by
  have hk := key_le i
  have hP : (0 : ℝ) < PStd i := by exact_mod_cast PStd_pos i
  rw [div_le_iff₀ hP]
  have : ((i + 1) ^ 2 * 8 ^ i * tStd i : ℝ) ≤ 2 ^ 13 * PStd i := by exact_mod_cast hk
  have e : ((i + 1) ^ 2 * 4 ^ i * tStd i : ℝ) * 2 ^ i = (i + 1) ^ 2 * 8 ^ i * tStd i := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]; ring
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  have : ((i + 1) ^ 2 * 4 ^ i * tStd i : ℝ) ≤ 2 ^ 13 * PStd i / 2 ^ i := by
    rw [le_div_iff₀ h2, e]; exact this
  calc _ ≤ 2 ^ 13 * (PStd i : ℝ) / 2 ^ i := this
    _ = 2 ^ 13 * (1 / 2) ^ i * (PStd i : ℝ) := by rw [div_pow, one_pow]; field_simp

lemma ratio_4 (i : ℕ) : (4 ^ i * tStd i : ℝ) / PStd i ≤ 2 ^ 13 * (1 / 2) ^ i := by
  refine le_trans ?_ (ratio_sq i)
  have hP : (0 : ℝ) < PStd i := by exact_mod_cast PStd_pos i
  apply div_le_div_of_nonneg_right _ hP.le
  have : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ i := by positivity
    nlinarith
  have : (0 : ℝ) ≤ 4 ^ i * tStd i := by positivity
  nlinarith

lemma ratio_1 (i : ℕ) : (tStd i : ℝ) / PStd i ≤ 2 ^ 13 * (1 / 2) ^ i := by
  refine le_trans ?_ (ratio_4 i)
  have hP : (0 : ℝ) < PStd i := by exact_mod_cast PStd_pos i
  apply div_le_div_of_nonneg_right _ hP.le
  have : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
  have : (0 : ℝ) ≤ tStd i := by positivity
  nlinarith

lemma two_pow_le_PStd (i : ℕ) : 2 ^ i ≤ PStd i := Enc8Strip.PStd_ge_two_pow i

lemma inv_PStd (i : ℕ) : (1 : ℝ) / PStd i ≤ (1 / 2) ^ i := by
  rw [div_pow, one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast two_pow_le_PStd i

lemma geom (h : ℕ) : ∑ i ∈ range h, ((1 : ℝ) / 2) ^ i ≤ 2 := sum_geometric_two_le h

lemma nP_le (n i : ℕ) : ((n / PStd i : ℕ) : ℝ) ≤ n / PStd i := Nat.cast_div_le

lemma geom_mul (h : ℕ) (a : ℝ) (ha : 0 ≤ a) : ∑ i ∈ range h, a * ((1 : ℝ) / 2) ^ i ≤ 2 * a := by
  rw [← mul_sum]; nlinarith [geom h]

section Std

variable (K : KeyData) (ℓ N : ℕ)

lemma std_t : (GParams.std ℓ N).t = tStd := rfl

lemma std_Pp (i : ℕ) : (GParams.std ℓ N).Pp i = PStd i := rfl

lemma nP_std (i : ℕ) : nP K (GParams.std ℓ N) i = K.n / PStd i := rfl

lemma mRet_le : (mRet K (GParams.std ℓ N) : ℝ) ≤ 2 ^ 16 * K.n := by
  unfold mRet
  push_cast
  have hn : (0 : ℝ) ≤ K.n := by positivity
  calc ∑ i ∈ range (GParams.std ℓ N).h, (2 * ((GParams.std ℓ N).t i : ℝ) + 2) * (nP K (GParams.std ℓ N) i : ℝ)
      ≤ ∑ i ∈ range (GParams.std ℓ N).h, (4 * 2 ^ 13 * K.n) * ((1 : ℝ) / 2) ^ i := by
        apply sum_le_sum; intro i _
        rw [std_t, nP_std]
        have h1 := nP_le K.n i
        have h2 := ratio_1 i
        have ht : (1 : ℝ) ≤ tStd i := by exact_mod_cast Nat.one_le_two_pow
        have hP : (0 : ℝ) < PStd i := by exact_mod_cast PStd_pos i
        have h0 : (0 : ℝ) ≤ ((K.n / PStd i : ℕ) : ℝ) := by positivity
        calc (2 * (tStd i : ℝ) + 2) * ((K.n / PStd i : ℕ) : ℝ) ≤ 4 * tStd i * (K.n / PStd i) := by
              have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * tStd i)
              nlinarith
          _ = 4 * K.n * (tStd i / PStd i) := by ring
          _ ≤ 4 * K.n * (2 ^ 13 * (1 / 2) ^ i) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
    _ ≤ 2 * (4 * 2 ^ 13 * K.n) := geom_mul _ _ (by positivity)
    _ = 2 ^ 16 * K.n := by ring

lemma mHost_le : (mHost K (GParams.std ℓ N) : ℝ) ≤ 2 ^ 17 * K.n := by
  unfold mHost
  push_cast
  calc ∑ i ∈ range (GParams.std ℓ N).h,
        2 * 4 ^ i * (2 * ((GParams.std ℓ N).t i : ℝ) + 2) * (nP K (GParams.std ℓ N) i : ℝ)
      ≤ ∑ i ∈ range (GParams.std ℓ N).h, (8 * 2 ^ 13 * K.n) * ((1 : ℝ) / 2) ^ i := by
        apply sum_le_sum; intro i _
        rw [std_t, nP_std]
        have h1 := nP_le K.n i
        have h2 := ratio_4 i
        have ht : (1 : ℝ) ≤ tStd i := by exact_mod_cast Nat.one_le_two_pow
        have hP : (0 : ℝ) < PStd i := by exact_mod_cast PStd_pos i
        have h0 : (0 : ℝ) ≤ ((K.n / PStd i : ℕ) : ℝ) := by positivity
        have h4 : (0 : ℝ) ≤ 4 ^ i := by positivity
        calc 2 * 4 ^ i * (2 * (tStd i : ℝ) + 2) * ((K.n / PStd i : ℕ) : ℝ)
            ≤ 8 * 4 ^ i * tStd i * (K.n / PStd i) := by
              have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * 4 ^ i * tStd i)
              have : 2 * 4 ^ i * (2 * (tStd i : ℝ) + 2) ≤ 8 * 4 ^ i * tStd i := by nlinarith
              nlinarith
          _ = 8 * K.n * (4 ^ i * tStd i / PStd i) := by ring
          _ ≤ 8 * K.n * (2 ^ 13 * (1 / 2) ^ i) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
    _ ≤ 2 * (8 * 2 ^ 13 * K.n) := geom_mul _ _ (by positivity)
    _ = 2 ^ 17 * K.n := by ring

lemma sumSq_le : (∑ i ∈ range (GParams.std ℓ N).h,
    ((i + 1) ^ 2 * 4 ^ i * (GParams.std ℓ N).t i * K.n : ℕ) / ((GParams.std ℓ N).Pp i : ℝ)) ≤
      2 ^ 14 * K.n := by
  calc _ ≤ ∑ i ∈ range (GParams.std ℓ N).h, (2 ^ 13 * (K.n : ℝ)) * ((1 : ℝ) / 2) ^ i := by
        apply sum_le_sum; intro i _
        rw [std_t, std_Pp]
        have h2 := ratio_sq i
        push_cast
        calc ((i : ℝ) + 1) ^ 2 * 4 ^ i * tStd i * K.n / PStd i
            = (K.n : ℝ) * (((i : ℝ) + 1) ^ 2 * 4 ^ i * tStd i / PStd i) := by ring
          _ ≤ (K.n : ℝ) * (2 ^ 13 * (1 / 2) ^ i) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
    _ ≤ 2 * (2 ^ 13 * (K.n : ℝ)) := geom_mul _ _ (by positivity)
    _ = 2 ^ 14 * K.n := by ring

lemma eRec_sum_le : ((∑ i ∈ range (GParams.std ℓ N).h, eRec (GParams.std ℓ N) i *
    nP K (GParams.std ℓ N) i : ℕ) : ℝ) ≤
      (2 + 12 * 2 ^ 14 * Nat.clog 2 (4 * (GParams.std ℓ N).Δs + 2)) * K.n := by
  set c := Nat.clog 2 (4 * (GParams.std ℓ N).Δs + 2)
  push_cast
  calc _ ≤ ∑ i ∈ range (GParams.std ℓ N).h, ((1 + 12 * 2 ^ 13 * (c : ℝ)) * (K.n : ℝ)) * ((1 : ℝ) / 2) ^ i := by
        apply sum_le_sum; intro i _
        unfold eRec
        rw [std_t, nP_std]
        have h1 := nP_le K.n i
        have h2 := ratio_4 i
        have h3 := inv_PStd i
        have ht : (1 : ℝ) ≤ tStd i := by exact_mod_cast Nat.one_le_two_pow
        have hP : (0 : ℝ) < PStd i := by exact_mod_cast PStd_pos i
        have h0 : (0 : ℝ) ≤ ((K.n / PStd i : ℕ) : ℝ) := by positivity
        have h4 : (0 : ℝ) ≤ 4 ^ i := by positivity
        have hc : (0 : ℝ) ≤ c := by positivity
        push_cast
        have hA : (1 + (4 * (tStd i : ℝ) + 8) * 4 ^ i * c) ≤ 1 + 12 * c * (4 ^ i * tStd i) := by
          nlinarith [mul_nonneg h4 hc]
        have hB : ((K.n / PStd i : ℕ) : ℝ) ≤ K.n * (1 / 2) ^ i := by
          calc _ ≤ (K.n : ℝ) / PStd i := h1
            _ = K.n * (1 / PStd i) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
        calc (1 + (4 * (tStd i : ℝ) + 8) * 4 ^ i * c) * ((K.n / PStd i : ℕ) : ℝ)
            ≤ (1 + 12 * c * (4 ^ i * tStd i)) * ((K.n / PStd i : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hA h0
          _ = ((K.n / PStd i : ℕ) : ℝ) + 12 * c * (4 ^ i * tStd i) * ((K.n / PStd i : ℕ) : ℝ) := by ring
          _ ≤ K.n * (1 / 2) ^ i + 12 * c * (4 ^ i * tStd i) * (K.n / PStd i) := by
              have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 12 * c * (4 ^ i * tStd i))
              linarith
          _ = K.n * (1 / 2) ^ i + 12 * c * K.n * (4 ^ i * tStd i / PStd i) := by ring
          _ ≤ K.n * (1 / 2) ^ i + 12 * c * K.n * (2 ^ 13 * (1 / 2) ^ i) := by
              have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 12 * c * K.n)
              linarith
          _ ≤ _ := by
              have : (0 : ℝ) ≤ K.n * (1 / 2) ^ i := by positivity
              nlinarith
    _ ≤ 2 * ((1 + 12 * 2 ^ 13 * (c : ℝ)) * (K.n : ℝ)) := geom_mul _ _ (by positivity)
    _ = _ := by ring

end Std

/-! ### `ℓ`, `λ` and `h` -/

section Ell

variable {N : ℕ}

lemma ell_ge (hN : 1 ≤ N) : 2 ≤ ell N := by
  by_contra h
  have := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num) (x := N + 2) (y := 1)).1 (by unfold ell at h; omega)
  omega

lemma lam_ge (hN : 1 ≤ N) : 2 ≤ lam N := by
  by_contra h
  have := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num) (x := 2 * ell N) (y := 1)).1 (by unfold lam at h; omega)
  have := ell_ge hN
  omega

lemma two_ell_le : 2 * ell N ≤ 2 ^ lam N := Nat.le_pow_clog (by norm_num) _

lemma N_le_ell : N + 2 ≤ 2 ^ ell N := Nat.le_pow_clog (by norm_num) _

lemma pow_lam_lt (hN : 1 ≤ N) : 2 ^ lam N < 4 * ell N := by
  have hL := lam_ge hN
  have h : 2 ^ (lam N).pred < 2 * ell N :=
    Nat.pow_pred_clog_lt_self 2 (x := 2 * ell N) (by have := ell_ge hN; omega)
  have e : 2 ^ lam N = 2 * 2 ^ (lam N).pred := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos (by omega : 0 < lam N)]
    rw [pow_succ]; ring
  omega

lemma cube_le : ∀ x : ℕ, x ^ 3 ≤ 4 * 2 ^ x := by
  intro x
  rcases Nat.lt_or_ge x 6 with hx | hx
  · interval_cases x <;> norm_num
  · induction x, hx using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h6 : 6 * k ^ 2 ≤ k ^ 3 := by
        have := Nat.mul_le_mul_right (k ^ 2) hk
        calc 6 * k ^ 2 ≤ k * k ^ 2 := this
          _ = k ^ 3 := by ring
      have h3 : 3 * k + 1 ≤ 3 * k ^ 2 := by nlinarith
      have : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
        have e : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + (3 * k + 1) := by ring
        omega
      calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := this
        _ ≤ 2 * (4 * 2 ^ k) := by omega
        _ = 4 * 2 ^ (k + 1) := by ring

lemma lam_cube_le (hN : 1 ≤ N) : lam N ^ 3 ≤ 16 * ell N := by
  have := cube_le (lam N); have := pow_lam_lt hN; omega

lemma sq_le_lam : 4 * ell N ^ 2 + 2 ≤ 2 ^ (2 * lam N + 1) := by
  have h := two_ell_le (N := N)
  have h1 : (2 * ell N) ^ 2 ≤ (2 ^ lam N) ^ 2 := Nat.pow_le_pow_left h 2
  have h2 : 1 ≤ 2 ^ (2 * lam N) := Nat.one_le_two_pow
  have e : 2 ^ (2 * lam N + 1) = 2 * (2 ^ lam N) ^ 2 := by rw [← pow_mul, pow_succ]; ring
  have e2 : (2 ^ lam N) ^ 2 = 2 ^ (2 * lam N) := by rw [← pow_mul, mul_comm]
  have e3 : (2 * ell N) ^ 2 = 4 * ell N ^ 2 := by ring
  rw [e]; rw [e2] at h1 ⊢; rw [e3] at h1; omega

lemma clog_Δ (hN : 1 ≤ N) : Nat.clog 2 (4 * ell N ^ 2 + 2) ≤ 3 * lam N := by
  have := (Nat.clog_le_iff_le_pow (by norm_num)).2 (sq_le_lam (N := N))
  have := lam_ge hN; omega

lemma logb_Δ : Real.logb 2 (2 * (ell N ^ 2 : ℕ) + 1) ≤ 2 * lam N + 1 := by
  have h := sq_le_lam (N := N)
  have h' : ((2 * ell N ^ 2 + 1 : ℕ) : ℝ) ≤ 2 ^ (((2 * lam N + 1 : ℕ)) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast (by omega : 2 * ell N ^ 2 + 1 ≤ 2 ^ (2 * lam N + 1))
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
  push_cast at h' ⊢; exact h'

lemma two_pow_two_pow_le (i : ℕ) : 2 ^ (2 ^ i) ≤ 2 * PStd i := by
  induction i with
  | zero => simp [PStd]
  | succ k ih =>
    have ht : 2 ^ (2 ^ k) ≤ tStd k := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by rw [pow_succ, pow_mul, sq]
      _ ≤ 2 * PStd k * tStd k := Nat.mul_le_mul ih ht
      _ = 2 * PStd (k + 1) := by rw [PStd_succ]; ring

lemma PStd_lt_of_lt_h {ℓ i : ℕ} (hi : i < hStd ℓ) : PStd i < ℓ ^ 2 := by
  unfold hStd at hi
  cases hf : (List.range (ℓ ^ 2 + 1)).find? (fun i => decide (ℓ ^ 2 ≤ PStd i)) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 hf (ℓ ^ 2) (List.mem_range.2 (by omega))
    simp only [decide_eq_true_eq] at this
    exact this ((Nat.lt_two_pow_self).le.trans (Enc8Strip.PStd_ge_two_pow _))
  | some k =>
    rw [hf] at hi; simp only [Option.getD_some] at hi
    obtain ⟨-, j, hj, hjk, hall⟩ := List.find?_eq_some_iff_getElem.1 hf
    simp only [List.getElem_range] at hjk
    subst hjk
    have := hall i hi
    simp only [List.getElem_range, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, not_le] at this
    exact this

lemma two_pow_lt_h (hN : 1 ≤ N) {i : ℕ} (hi : i < hStd (ell N)) : 2 ^ i < 2 * lam N := by
  have h1 := PStd_lt_of_lt_h hi
  have h2 := two_pow_two_pow_le i
  have h3 := two_ell_le (N := N)
  have h4 : 4 * ell N ^ 2 ≤ 2 ^ (2 * lam N) := by
    have := Nat.pow_le_pow_left h3 2
    have e3 : (2 * ell N) ^ 2 = 4 * ell N ^ 2 := by ring
    have e4 : (2 ^ lam N) ^ 2 = 2 ^ (2 * lam N) := by rw [← pow_mul, mul_comm]
    rw [e3, e4] at this; exact this
  have h5 : 2 ^ (2 ^ i) < 2 ^ (2 * lam N) := by omega
  have h6 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h5
  omega

lemma i_lt_h (hN : 1 ≤ N) {i : ℕ} (hi : i < hStd (ell N)) : i < 2 * lam N :=
  lt_of_le_of_lt (Nat.lt_two_pow_self).le (two_pow_lt_h hN hi)

lemma h_le (hN : 1 ≤ N) : hStd (ell N) ≤ 2 * lam N := by
  rcases Nat.eq_zero_or_pos (hStd (ell N)) with h | h
  · omega
  · have := i_lt_h hN (i := hStd (ell N) - 1) (by omega); omega

lemma four_pow_lt_h (hN : 1 ≤ N) {i : ℕ} (hi : i < hStd (ell N)) : 4 ^ i ≤ 4 * lam N ^ 2 := by
  have := two_pow_lt_h hN hi
  have e : 4 ^ i = (2 ^ i) ^ 2 := by rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, mul_comm]
  have := Nat.pow_le_pow_left this.le 2
  rw [e]; calc (2 ^ i) ^ 2 ≤ (2 * lam N) ^ 2 := this
    _ = 4 * lam N ^ 2 := by ring

end Ell

/-! ### `V^pot_max`, `w_ν^G` and `D` -/

section Vpot

variable {N : ℕ}

lemma two_mul_le_two_pow (x : ℕ) : 2 * x ≤ 2 ^ x := by
  induction x with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega

lemma vpot_term (hN : 1 ≤ N) {i : ℕ} (hi : i < hStd (ell N)) :
    tStd i * (2 * ell N ^ 2 + 1) ^ (2 * 4 ^ i) ≤ 2 ^ (28 * lam N ^ 3) := by
  have hL := lam_ge hN
  have h1 := two_pow_lt_h hN hi
  have h2 := i_lt_h hN hi
  have h3 := four_pow_lt_h hN hi
  have ht : tStd i ≤ 2 ^ (4 * lam N) := by
    unfold tStd; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb : 2 * ell N ^ 2 + 1 ≤ 2 ^ (2 * lam N + 1) := by have := sq_le_lam (N := N); omega
  have hp : (2 * ell N ^ 2 + 1) ^ (2 * 4 ^ i) ≤ 2 ^ ((2 * lam N + 1) * (8 * lam N ^ 2)) := by
    calc (2 * ell N ^ 2 + 1) ^ (2 * 4 ^ i) ≤ (2 ^ (2 * lam N + 1)) ^ (2 * 4 ^ i) := Nat.pow_le_pow_left hb _
      _ = 2 ^ ((2 * lam N + 1) * (2 * 4 ^ i)) := by rw [← pow_mul]
      _ ≤ 2 ^ ((2 * lam N + 1) * (8 * lam N ^ 2)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  calc tStd i * (2 * ell N ^ 2 + 1) ^ (2 * 4 ^ i) ≤ 2 ^ (4 * lam N) * 2 ^ ((2 * lam N + 1) * (8 * lam N ^ 2)) :=
        Nat.mul_le_mul ht hp
    _ = 2 ^ (4 * lam N + (2 * lam N + 1) * (8 * lam N ^ 2)) := by rw [← pow_add]
    _ ≤ 2 ^ (28 * lam N ^ 3) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h1 : lam N ≤ lam N ^ 3 := by
          calc lam N = lam N ^ 1 := (pow_one _).symm
            _ ≤ lam N ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have h2 : lam N ^ 2 ≤ lam N ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
        nlinarith

lemma vpot_sum (hN : 1 ≤ N) :
    ∑ i ∈ range (hStd (ell N)), tStd i * (2 * ell N ^ 2 + 1) ^ (2 * 4 ^ i) ≤ 2 ^ (29 * lam N ^ 3) := by
  have hL := lam_ge hN
  calc _ ≤ ∑ _i ∈ range (hStd (ell N)), 2 ^ (28 * lam N ^ 3) :=
        sum_le_sum fun i hi => vpot_term hN (mem_range.1 hi)
    _ = hStd (ell N) * 2 ^ (28 * lam N ^ 3) := by simp
    _ ≤ 2 ^ lam N * 2 ^ (28 * lam N ^ 3) := Nat.mul_le_mul_right _ ((h_le hN).trans (two_mul_le_two_pow (lam N)))
    _ = 2 ^ (lam N + 28 * lam N ^ 3) := by rw [← pow_add]
    _ ≤ 2 ^ (29 * lam N ^ 3) := Nat.pow_le_pow_right (by norm_num) (by
        have : lam N ≤ lam N ^ 3 := by
          calc lam N = lam N ^ 1 := (pow_one _).symm
            _ ≤ lam N ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega)

lemma vpotMax_le (K : KeyData) (A : ℕ) (hN : 1 ≤ N) (hn : K.n ≤ 2 * N + 1) (hr : K.r' ≤ A * N) :
    VpotMax K (GParams.std (ell N) N) ≤ N * 2 ^ ((A + 33) * lam N ^ 3) := by
  have hL := lam_ge hN
  have hs := vpot_sum hN
  unfold VpotMax
  have e1 : (GParams.std (ell N) N).h = hStd (ell N) := rfl
  have e2 : (GParams.std (ell N) N).t = tStd := rfl
  have e3 : (GParams.std (ell N) N).Δs = ell N ^ 2 := rfl
  rw [e1, e2, e3]
  set S := ∑ i ∈ range (hStd (ell N)), tStd i * (2 * ell N ^ 2 + 1) ^ (2 * 4 ^ i)
  have hA : A + 1 ≤ 2 ^ A := Nat.lt_two_pow_self
  have h1 : 1 ≤ 2 ^ (29 * lam N ^ 3) := Nat.one_le_two_pow
  calc K.n + 2 * K.r' + 4 * K.n * S ≤ 3 * N + 2 * (A * N) + 4 * (3 * N) * 2 ^ (29 * lam N ^ 3) := by
        have : K.n ≤ 3 * N := by omega
        have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 this) hs
        omega
    _ ≤ N * (16 * 2 ^ A * 2 ^ (29 * lam N ^ 3)) := by
        have : 3 * N + 2 * (A * N) ≤ N * (4 * 2 ^ A) * 1 := by nlinarith
        have := Nat.mul_le_mul_left (N * (4 * 2 ^ A)) h1
        nlinarith
    _ = N * 2 ^ (4 + A + 29 * lam N ^ 3) := by rw [pow_add, pow_add]; ring
    _ ≤ N * 2 ^ ((A + 33) * lam N ^ 3) := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_right (by norm_num)
        have : 1 ≤ lam N ^ 3 := Nat.one_le_pow _ _ (by omega)
        nlinarith

lemma wNu_le (K : KeyData) (A : ℕ) (hN : 1 ≤ N) (hn : K.n ≤ 2 * N + 1) (hr : K.r' ≤ A * N) :
    wNu K (GParams.std (ell N) N) ≤ (16 * (A + 33) + 2) * ell N := by
  have hv := vpotMax_le K A hN hn hr
  have hc := lam_cube_le hN
  have hNl := N_le_ell (N := N)
  have hl := ell_ge hN
  unfold wNu
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  calc VpotMax K (GParams.std (ell N) N) + 1 ≤ N * 2 ^ ((A + 33) * lam N ^ 3) + 2 ^ ((A + 33) * lam N ^ 3) := by
        have := Nat.one_le_two_pow (n := (A + 33) * lam N ^ 3); omega
    _ = (N + 1) * 2 ^ ((A + 33) * lam N ^ 3) := by ring
    _ ≤ 2 ^ ell N * 2 ^ ((A + 33) * (16 * ell N)) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hc))
    _ = 2 ^ (ell N + (A + 33) * (16 * ell N)) := by rw [← pow_add]
    _ ≤ 2 ^ ((16 * (A + 33) + 2) * ell N) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

lemma clogD_le (D A ℓ L : ℕ) (hD : D ≤ A * ℓ) (hℓ : 2 * ℓ ≤ 2 ^ L) :
    Nat.clog 2 (2 * D) ≤ A + L ∧ Nat.clog 2 (D + 1) ≤ A + L := by
  have hA : A + 1 ≤ 2 ^ A := Nat.lt_two_pow_self
  have h : 2 * D + 1 ≤ 2 ^ (A + L) := by
    have h1 : 2 * D ≤ A * 2 ^ L := by nlinarith
    have h2 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    calc 2 * D + 1 ≤ A * 2 ^ L + 2 ^ L := by omega
      _ = (A + 1) * 2 ^ L := by ring
      _ ≤ 2 ^ A * 2 ^ L := Nat.mul_le_mul_right _ hA
      _ = 2 ^ (A + L) := by rw [pow_add]
  constructor
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]; omega
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]; omega

end Vpot

/-! ### The numbers of `enc:locality` (the last conjunct of `LocalityM`) -/

lemma wcol_le {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    (wcol (GParams.std (ell N) N) i : ℝ) ≤ 98 * 4 ^ i * lam N := by
  unfold wcol
  have h1 := logb_Δ (N := N)
  have hl : (2 : ℝ) ≤ lam N := by exact_mod_cast lam_ge hN
  have h4 : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
  have hx : 0 ≤ 32 * 4 ^ i * Real.logb 2 (2 * ((GParams.std (ell N) N).Δs : ℝ) + 1) := by
    have : (1 : ℝ) ≤ 2 * ((GParams.std (ell N) N).Δs : ℝ) + 1 := by
      have : (0 : ℝ) ≤ ((GParams.std (ell N) N).Δs : ℝ) := by positivity
      linarith
    have := Real.logb_nonneg (b := 2) (by norm_num) this
    positivity
  have hc := Nat.ceil_lt_add_one hx
  have e : ((GParams.std (ell N) N).Δs : ℝ) = ((ell N ^ 2 : ℕ) : ℝ) := rfl
  rw [e] at hc ⊢
  have : 32 * 4 ^ i * Real.logb 2 (2 * ((ell N ^ 2 : ℕ) : ℝ) + 1) ≤ 32 * 4 ^ i * (2 * lam N + 1) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  push_cast at hc this ⊢
  nlinarith

/-- The numbers of `enc:locality` (the last conjunct of `LocalityM`, without `K.Good`, which the
proof does not use). -/
theorem numbers_core : ∀ cK : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ (K : KeyData) (N : ℕ), 1 ≤ N →
    (K.n : ℝ) ≤ 2 * N + 1 → (K.r' : ℝ) ≤ cK * N → (K.D : ℝ) ≤ cK * ell N →
    let P := GParams.std (ell N) N
    (∀ i, (wcol P i : ℝ) ≤ c * 4 ^ i * lam N) ∧
    (mRet K P : ℝ) ≤ c * N ∧ (mHost K P : ℝ) ≤ c * N ∧ (Vmax K P : ℝ) ≤ c * N ∧
    (Mtr K P : ℝ) ≤ c * N ∧ (mTot K P : ℝ) ≤ c * N ∧
    (VpotMax K P : ℝ) ≤ N * 2 ^ (c * (lam N : ℝ) ^ 3) ∧ (wNu K P : ℝ) ≤ c * ell N ∧
    (∑ i ∈ range P.h, ((i + 1) ^ 2 * 4 ^ i * P.t i * K.n : ℕ) / (P.Pp i : ℝ)) ≤ c * K.n ∧
    ((∑ i ∈ range P.h, eRec P i * nP K P i : ℕ) : ℝ) ≤ c * K.n * lam N ∧
    (Hrec K P : ℝ) ≤ c * N * lam N := by
  intro cK
  set c0 := max cK 0
  set A := ⌈c0⌉₊
  have hA0 : (0 : ℝ) ≤ A := by positivity
  set a : ℝ := (A : ℝ) + 1 with ha
  have ha1 : (1 : ℝ) ≤ a := by linarith
  have haa : a ≤ a ^ 2 := by nlinarith only [ha1]
  refine ⟨2 ^ 25 * a ^ 2, by positivity, ?_⟩
  set c := 2 ^ 25 * a ^ 2 with hc
  have hcA1 : 2 ^ 20 * a ≤ c := by nlinarith only [haa, ha1]
  have hc1 : (2 ^ 20 : ℝ) ≤ c := by nlinarith only [hcA1, ha1]
  have hcA33 : (A : ℝ) + 33 ≤ c := by nlinarith only [hcA1, ha1, ha]
  have hc16 : 16 * ((A : ℝ) + 33) + 2 ≤ c := by nlinarith only [hcA1, ha1, ha]
  have hcsum : (3 * 2 ^ 20 : ℝ) + (2 ^ 18 + A) * a + 6 * a + (2 ^ 21 * a + 1) ≤ c := by
    nlinarith only [haa, ha1, ha]
  intro K N hN hn hr hD P
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hc0A : c0 ≤ A := Nat.le_ceil _
  have hnN : K.n ≤ 2 * N + 1 := by exact_mod_cast hn
  have hn3 : (K.n : ℝ) ≤ 3 * N := by linarith
  have hn0 : (0 : ℝ) ≤ K.n := by positivity
  have hrA : K.r' ≤ A * N := by
    have : (K.r' : ℝ) ≤ A * N :=
      hr.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hc0A) (by positivity))
    exact_mod_cast this
  have hDA : K.D ≤ A * ell N := by
    have : (K.D : ℝ) ≤ A * ell N :=
      hD.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hc0A) (by positivity))
    exact_mod_cast this
  have hrR : (K.r' : ℝ) ≤ A * N := by exact_mod_cast hrA
  have hr0 : (0 : ℝ) ≤ K.r' := by positivity
  have hlam : (2 : ℝ) ≤ lam N := by exact_mod_cast lam_ge hN
  have hell : (2 : ℝ) ≤ ell N := by exact_mod_cast ell_ge hN
  have hcN : ∀ x : ℝ, x ≤ c → x * N ≤ c * N := fun x hx => mul_le_mul_of_nonneg_right hx hN0
  have hmR' : (mRet K P : ℝ) ≤ 2 ^ 18 * N := by
    have : (mRet K P : ℝ) ≤ 2 ^ 16 * K.n := mRet_le K (ell N) N
    linarith
  have hmH' : (mHost K P : ℝ) ≤ 2 ^ 19 * N := by
    have : (mHost K P : ℝ) ≤ 2 ^ 17 * K.n := mHost_le K (ell N) N
    linarith
  have hAN : (A : ℝ) * N ≤ a * N := mul_le_mul_of_nonneg_right (by linarith) hN0
  have hVmax : (Vmax K P : ℝ) ≤ (2 ^ 20 * a) * N := by
    have e : (Vmax K P : ℝ) = K.n + 2 * ((mRet K P : ℝ) + K.r') := by unfold Vmax; push_cast; ring
    have : (2 ^ 20 * a) * N = 2 ^ 20 * (a * N) := by ring
    rw [e, this]; linarith
  have hD2 := clogD_le K.D A (ell N) (lam N) hDA two_ell_le
  have hcl : (Nat.clog 2 (4 * (GParams.std (ell N) N).Δs + 2) : ℝ) ≤ 3 * lam N := by
    exact_mod_cast clog_Δ hN
  have hE' : ((∑ i ∈ range P.h, eRec P i * nP K P i : ℕ) : ℝ) ≤ 2 ^ 20 * K.n * lam N := by
    refine (eRec_sum_le K (ell N) N).trans ?_
    have : (2 + 12 * 2 ^ 14 * (Nat.clog 2 (4 * (GParams.std (ell N) N).Δs + 2) : ℝ)) ≤ 2 ^ 20 * lam N := by
      linarith
    have := mul_le_mul_of_nonneg_right this hn0
    linarith
  refine ⟨fun i => (wcol_le hN i).trans ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : (0 : ℝ) ≤ 4 ^ i * lam N := by positivity
    have := mul_le_mul_of_nonneg_right (show (98 : ℝ) ≤ c by linarith) h0
    linarith
  · linarith [hcN (2 ^ 18) (by linarith)]
  · linarith [hcN (2 ^ 19) (by linarith)]
  · linarith [hcN (2 ^ 20 * a) hcA1]
  · -- `M_tr`
    have : (Mtr K P : ℝ) ≤ 3 * ((mRet K P : ℝ) + K.r') + K.n := by
      unfold Mtr
      have : 3 * (mRet K P + K.r') + K.n - 1 ≤ 3 * (mRet K P + K.r') + K.n := Nat.sub_le _ _
      exact_mod_cast this
    have h2 : (2 ^ 20 * a) * N = 2 ^ 20 * (a * N) := by ring
    linarith [hcN (2 ^ 20 * a) hcA1]
  · have : (mTot K P : ℝ) = K.n + 2 * K.r' + mHost K P := by unfold mTot; push_cast; ring
    have h2 : (2 ^ 20 * a) * N = 2 ^ 20 * (a * N) := by ring
    linarith [hcN (2 ^ 20 * a) hcA1]
  · -- `V^pot_max`
    have hv := vpotMax_le K A hN hnN hrA
    have hv' : (VpotMax K P : ℝ) ≤ N * (2 : ℝ) ^ (((A + 33) * lam N ^ 3 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hv
    refine hv'.trans (mul_le_mul_of_nonneg_left ?_ hN0)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have : (0 : ℝ) ≤ (lam N : ℝ) ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_right hcA33 this
  · have hw := wNu_le K A hN hnN hrA
    have hw' : (wNu K P : ℝ) ≤ (16 * ((A : ℝ) + 33) + 2) * ell N := by exact_mod_cast hw
    exact hw'.trans (mul_le_mul_of_nonneg_right hc16 (by positivity))
  · refine (sumSq_le K (ell N) N).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hn0
  · refine hE'.trans ?_
    have h0 : (0 : ℝ) ≤ K.n * lam N := by positivity
    have := mul_le_mul_of_nonneg_right hc1 h0
    have e1 : (2 : ℝ) ^ 20 * K.n * lam N = 2 ^ 20 * (K.n * lam N) := by ring
    have e2 : c * K.n * lam N = c * (K.n * lam N) := by ring
    linarith
  · -- `H_rec`
    unfold Hrec
    have hV0 : (0 : ℝ) ≤ Vmax K P := by positivity
    have hV3 : (⌈(Vmax K P : ℝ) * Real.logb 2 3⌉₊ : ℝ) ≤ 2 * Vmax K P + 1 := by
      have hl3 : Real.logb 2 3 ≤ 2 := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
      have hl0 : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
      have hx : 0 ≤ (Vmax K P : ℝ) * Real.logb 2 3 := by positivity
      have := Nat.ceil_lt_add_one hx
      have : (Vmax K P : ℝ) * Real.logb 2 3 ≤ (Vmax K P : ℝ) * 2 := mul_le_mul_of_nonneg_left hl3 hV0
      linarith
    have hc1' : (Nat.clog 2 (2 * K.D) : ℝ) ≤ A + lam N := by exact_mod_cast hD2.1
    have hc2' : (Nat.clog 2 (K.D + 1) : ℝ) ≤ A + lam N := by exact_mod_cast hD2.2
    have hAl : (A : ℝ) + lam N ≤ a * lam N := by nlinarith only [hlam, ha, hA0]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have t1 : ((mRet K P : ℝ) + K.r') * (Nat.clog 2 (2 * K.D) : ℝ) ≤
        ((2 ^ 18 + A) * N) * (a * lam N) := by
      apply mul_le_mul _ (hc1'.trans hAl) (by positivity) (by positivity)
      have : ((2 ^ 18 + A) * N : ℝ) = 2 ^ 18 * N + A * N := by ring
      linarith
    have t2 : 2 * (K.n : ℝ) * (Nat.clog 2 (K.D + 1) : ℝ) ≤ (6 * N) * (a * lam N) :=
      mul_le_mul (by linarith) (hc2'.trans hAl) (by positivity) (by positivity)
    have hNl : (1 : ℝ) ≤ N * lam N := by nlinarith only [hNR, hlam]
    have hNl0 : (0 : ℝ) ≤ N * lam N := by positivity
    have e1 : ((2 ^ 18 + A) * N) * (a * lam N) = ((2 ^ 18 + A) * a) * (N * lam N) := by ring
    have e2 : (6 * N) * (a * lam N) = (6 * a) * (N * lam N) := by ring
    rw [e1] at t1; rw [e2] at t2
    have t3 : 2 ^ 20 * (K.n : ℝ) * lam N ≤ (3 * 2 ^ 20) * (N * lam N) := by
      have := mul_le_mul_of_nonneg_right hn3 (by positivity : (0 : ℝ) ≤ lam N)
      nlinarith only [this]
    have t4 : 2 * (Vmax K P : ℝ) + 1 ≤ (2 ^ 21 * a + 1) * (N * lam N) := by
      have h1 : (Vmax K P : ℝ) ≤ (2 ^ 20 * a) * (N * lam N) := by
        refine hVmax.trans ?_
        have : (N : ℝ) ≤ N * lam N := by nlinarith only [hlam, hN0]
        exact mul_le_mul_of_nonneg_left this (by positivity)
      nlinarith only [h1, hNl]
    have tot := add_le_add (add_le_add (add_le_add (hE'.trans t3) t1) t2) (hV3.trans t4)
    have hfin := mul_le_mul_of_nonneg_right hcsum hNl0
    have e3 : c * (N * lam N) = c * N * lam N := by ring
    nlinarith only [tot, hfin, e3]

/-- The last conjunct of `LocalityM`. -/
theorem locality_numbers : ∀ cK : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ (K : KeyData) (N : ℕ), K.Good → 1 ≤ N →
    (K.n : ℝ) ≤ 2 * N + 1 → (K.r' : ℝ) ≤ cK * N → (K.D : ℝ) ≤ cK * ell N →
    let P := GParams.std (ell N) N
    (∀ i, (wcol P i : ℝ) ≤ c * 4 ^ i * lam N) ∧
    (mRet K P : ℝ) ≤ c * N ∧ (mHost K P : ℝ) ≤ c * N ∧ (Vmax K P : ℝ) ≤ c * N ∧
    (Mtr K P : ℝ) ≤ c * N ∧ (mTot K P : ℝ) ≤ c * N ∧
    (VpotMax K P : ℝ) ≤ N * 2 ^ (c * (lam N : ℝ) ^ 3) ∧ (wNu K P : ℝ) ≤ c * ell N ∧
    (∑ i ∈ range P.h, ((i + 1) ^ 2 * 4 ^ i * P.t i * K.n : ℕ) / (P.Pp i : ℝ)) ≤ c * K.n ∧
    ((∑ i ∈ range P.h, eRec P i * nP K P i : ℕ) : ℝ) ≤ c * K.n * lam N ∧
    (Hrec K P : ℝ) ≤ c * N * lam N := by
  intro cK
  obtain ⟨c, hc, h⟩ := numbers_core cK
  exact ⟨c, hc, fun K N _ => h K N⟩

end Enc8Numbers

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8Numbers.locality_numbers
