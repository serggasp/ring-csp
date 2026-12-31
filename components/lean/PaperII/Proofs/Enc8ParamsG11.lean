/-
Paper II, Appendix A, Part G, `enc:parameters`: the orders of the exponents of the count of outer
indices (natural numbers).
-/
import PaperII.Proofs.Enc8ParamsG10

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PayloadG

open Classical

noncomputable section

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

lemma lam_pos' (N : ℕ) : 1 ≤ lam N := by
  unfold lam
  exact Nat.clog_pos (by norm_num) (by have := Enc8Final.ell_pos' N; omega)

lemma lam_cube_all (N : ℕ) : lam N ^ 3 ≤ 16 * ell N := by
  by_cases hN : 1 ≤ N
  · exact Enc8Numbers.lam_cube_le hN
  · have hN0 : N = 0 := by omega
    rw [hN0, Enc8Final.lam0, Enc8Final.ell0]; norm_num

lemma KmaxG_lam : KmaxG x ≤ 2 * lam x.Ngen := by
  have hL : ell x.Ngen ≤ 2 ^ lam x.Ngen := by
    have : 2 * ell x.Ngen ≤ 2 ^ lam x.Ngen := Nat.le_pow_clog (by norm_num) _
    omega
  show Nat.log 2 (ell x.Ngen ^ 2) ≤ _
  calc Nat.log 2 (ell x.Ngen ^ 2) ≤ Nat.log 2 ((2 ^ lam x.Ngen) ^ 2) :=
        Nat.log_mono_right (Nat.pow_le_pow_left hL 2)
    _ = 2 * lam x.Ngen := by rw [← pow_mul, Nat.log_pow (by norm_num), mul_comm]

lemma tyB_lam : tyB x ≤ 12 * lam x.Ngen := by
  have h1 := Enc8Final.h_le' x
  have h2 := KmaxG_lam (x := x)
  have h3 := lam_pos' x.Ngen
  show 2 * ((params x).h + KmaxG x + 2) ≤ _
  omega

lemma EC_le (hx : x.Hyp B C) (hC : 1 ≤ C) {A : ℕ} (hA : wNu (keyData x C) (params x) ≤ A * ell x.Ngen) :
    EC x C ≤ (6 * A + 2 * C + 14) * ell x.Ngen := by
  have hD : DG x C ≤ (C + 2) * ell x.Ngen := by
    unfold DG; exact Batch7.Proofs.D_le x hC
  have hl := Enc8Final.ell_pos' x.Ngen
  unfold EC
  nlinarith

lemma ES_le {K0 A : ℕ} (hA : wNu (keyData x C) (params x) ≤ A * ell x.Ngen) :
    ES B C x K0 ≤ (K0 + A + 7 + 112 * KB B C) * ell x.Ngen := by
  have hl := Enc8Final.ell_pos' x.Ngen
  have hc := lam_cube_all x.Ngen
  unfold ES
  have : KB B C * lam x.Ngen ^ 3 ≤ KB B C * (16 * ell x.Ngen) := Nat.mul_le_mul_left _ hc
  nlinarith

/-- `m_tot = O(N + 1)`. -/
lemma mTot_lin (B C : ℕ) (hC : 1 ≤ C) : ∃ cM : ℕ, ∀ x : RedInput, x.Hyp B C →
    mTot (keyData x C) (params x) ≤ cM * (x.Ngen + 1) := by
  set β : ℕ := (max B 2) ^ 2
  have hβ : 4 ≤ β := Nat.pow_le_pow_left (le_max_right B 2) 2
  obtain ⟨c1, hc1, hnum⟩ := Enc8Numbers.numbers_core (3 * β + C + 2 : ℝ)
  refine ⟨⌈c1⌉₊ + (7 + 6 * β) * (2 ^ (KB B C + 1)) ^ 4, fun x hx => ?_⟩
  by_cases hN : 1 ≤ x.Ngen
  · set N := x.Ngen with hNdef
    have hn : (keyData x C).n = 2 * x.I0.n0 + 1 := rfl
    have hNn : x.I0.n0 ≤ N := by simp [N, RedInput.Ngen]
    have hr'N : (keyData x C).r' ≤ 3 * β * N := r'_le_N hx
    have hD : (keyData x C).D ≤ (C + 2) * ell N := Batch7.Proofs.D_le x hC
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hnR : ((keyData x C).n : ℝ) ≤ 2 * N + 1 := by
      rw [hn]; push_cast; have : (x.I0.n0 : ℝ) ≤ N := by exact_mod_cast hNn
      linarith
    have hr'R : ((keyData x C).r' : ℝ) ≤ (3 * β + C + 2 : ℝ) * N := by
      have : ((keyData x C).r' : ℝ) ≤ 3 * β * N := by exact_mod_cast hr'N
      have : (0 : ℝ) ≤ (C + 2) * N := by positivity
      nlinarith
    have hDR : ((keyData x C).D : ℝ) ≤ (3 * β + C + 2 : ℝ) * ell N := by
      have : ((keyData x C).D : ℝ) ≤ (C + 2) * ell N := by exact_mod_cast hD
      have : (0 : ℝ) ≤ 3 * β * ell N := by positivity
      nlinarith
    have hm : (mTot (keyData x C) (params x) : ℝ) ≤ c1 * N :=
      (hnum (keyData x C) N hN hnR hr'R hDR).2.2.2.2.2.1
    have hm' : (mTot (keyData x C) (params x) : ℝ) ≤ (⌈c1⌉₊ * N : ℕ) := by
      push_cast
      exact hm.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c1) hN0)
    have hm'' : mTot (keyData x C) (params x) ≤ ⌈c1⌉₊ * N := by exact_mod_cast hm'
    exact hm''.trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_succ N))
  · have hN0 : x.Ngen = 0 := by omega
    have hZ : Zs B C x 0 = 2 ^ (KB B C + 1) := by
      show (x.Ngen + 0 + 2) * 2 ^ (KB B C * (params x).lam ^ 3) = _
      rw [params_lam, hN0, Enc8Final.lam0, pow_succ]; ring
    have hn := n_le_Z (B := B) (C := C) (x := x) 0
    have hr := r'_le_Z hx 0
    have hm := mHost_le_Z (B := B) (C := C) (x := x) 0
    rw [hZ] at hn hr hm
    have h1 : 1 ≤ 2 ^ (KB B C + 1) := Nat.one_le_two_pow
    set z := 2 ^ (KB B C + 1)
    clear_value z
    have hz4 : z ≤ z ^ 4 := Nat.le_self_pow (by norm_num) z
    rw [hN0]
    unfold mTot
    have e1 : 2 * (keyData x C).r' ≤ 6 * β * z ^ 4 :=
      calc 2 * (keyData x C).r' ≤ 2 * (3 * β * z) := Nat.mul_le_mul_left 2 hr
        _ = 6 * β * z := by ring
        _ ≤ 6 * β * z ^ 4 := Nat.mul_le_mul_left _ hz4
    have e2 : (7 + 6 * β) * z ^ 4 = z ^ 4 + 6 * β * z ^ 4 + 6 * z ^ 4 := by ring
    calc _ ≤ (7 + 6 * β) * z ^ 4 := by omega
      _ ≤ (⌈c1⌉₊ + (7 + 6 * β) * z ^ 4) * (0 + 1) := by omega

end

end Enc8ParamsG

end G

end PaperII.Batch8
