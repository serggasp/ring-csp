/-
Paper II, Appendix A, Part G, `enc:payload`, part (c): the load bound `ldMax ≤ 2^{A λ³}`.
-/
import PaperII.Proofs.Enc8PayloadG16
import PaperII.Proofs.Enc8RecId

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

lemma ldMax_le_N0 (hb : b ∈ extBranches (keyData x C) (params x)) (hN : x.Ngen = 0) :
    ldMax (P := params x) b ≤ 2 * Q B C x := by
  have hM := Enc8Blocks.M0_le hb
  have hn := n_le_N (x := x) (C := C)
  have hl : 1 ≤ ell x.Ngen := ell_pos
  have hQ : 4 * ell x.Ngen ^ 3 ≤ Q B C x := four_cube_le_Q
  have hks : (params x).kstar = (x.Ngen + ell x.Ngen - 1) / ell x.Ngen := rfl
  have hΔ : (params x).Δs = ell x.Ngen ^ 2 := rfl
  generalize ell x.Ngen = l at hl hQ hks hΔ
  have hk0 : (params x).kstar = 0 := by
    rw [hks, hN, zero_add]; exact Nat.div_eq_of_lt (by omega)
  have h3 : l ^ 2 ≤ l ^ 3 := Nat.pow_le_pow_right hl (by norm_num)
  have hM' : M0 (params x) b ≤ l ^ 2 := by
    rw [hΔ] at hM; rw [hN] at hn
    exact hM.trans (by simpa using Nat.mul_le_mul_right (l ^ 2) hn)
  have hc : Nat.clog 2 (M0 (params x) b) ≤ M0 (params x) b := Enc8Blocks.clog_lt_self _
  have e : ldMax (P := params x) b = 2 + Nat.clog 2 (M0 (params x) b) +
      (3 * nrw (P := params x) b + (params x).kstar - 1) / (params x).kstar := rfl
  rw [e, hk0, Nat.div_zero]
  have := Q_ge B C x 2 (by norm_num)
  omega

theorem ldMax_bound (B C : ℕ) (hC : 1 ≤ C) : ∃ A : ℕ, ∀ x : RedInput, x.Hyp B C →
    ∀ b ∈ extBranches (keyData x C) (params x), ldMax (P := params x) b ≤ 2 ^ (A * (params x).lam ^ 3) := by
  set β : ℕ := (max B 2) ^ 2
  obtain ⟨c, hc, hrow⟩ := Enc8Rows.rows_orders (3 * β + C + 2 : ℝ)
  refine ⟨⌈c⌉₊ + 2 + KB B C, ?_⟩
  intro x hx b hb
  have hL1 : 1 ≤ (params x).lam := lam_pos
  have hcube : (params x).lam ≤ (params x).lam ^ 3 := lam_le_cube
  have h1c : 1 ≤ (params x).lam ^ 3 := one_le_cube
  rcases Nat.eq_zero_or_pos x.Ngen with hN | hN
  · refine (ldMax_le_N0 (B := B) hb hN).trans ?_
    show 2 * 2 ^ (KB B C * (params x).lam ^ 3) ≤ _
    generalize KB B C = K
    generalize (params x).lam ^ 3 = T at h1c ⊢
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  set N := x.Ngen with hNdef
  set ℓ := ell N
  set L := lam N
  have hn : (keyData x C).n = 2 * x.I0.n0 + 1 := rfl
  have hNn : x.I0.n0 ≤ N := by simp [N, RedInput.Ngen]
  have hnc : (NF.I1 x).further.length ≤ x.I0.r + 2 * x.I0.n0 := Batch7.Proofs.nc_le x
  have hk : x.U.card ≤ x.I0.n0 := Batch7.Proofs.k_le x
  have hNsum : N = x.I0.n0 + x.I0.r := rfl
  have hβ : 4 ≤ β := Nat.pow_le_pow_left (le_max_right B 2) 2
  have hr' : (keyData x C).r' ≤ ((NF.I1 x).further.length) * β + x.U.card := by
    have := Batch7.Proofs.r'_le x hx
    have e : (keyData x C).r' = Batch7.PF.r' x := List.length_map _
    rw [e]; exact this
  have hr'N : (keyData x C).r' ≤ 3 * β * N := by
    have h1 : (NF.I1 x).further.length * β ≤ 2 * N * β := Nat.mul_le_mul_right _ (by omega)
    have h2 : x.U.card ≤ N * β := (hk.trans hNn).trans (Nat.le_mul_of_pos_right _ (by omega))
    have e : 3 * β * N = 2 * N * β + N * β := by ring
    omega
  have hD : (keyData x C).D ≤ (C + 2) * ℓ := Batch7.Proofs.D_le x hC
  have hnR : ((keyData x C).n : ℝ) ≤ 2 * N + 1 := by
    rw [hn]; push_cast; have : (x.I0.n0 : ℝ) ≤ N := by exact_mod_cast hNn
    linarith
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hr'R : ((keyData x C).r' : ℝ) ≤ (3 * β + C + 2 : ℝ) * N := by
    have : ((keyData x C).r' : ℝ) ≤ 3 * β * N := by exact_mod_cast hr'N
    have : (0 : ℝ) ≤ (C + 2) * N := by positivity
    nlinarith
  have hDR : ((keyData x C).D : ℝ) ≤ (3 * β + C + 2 : ℝ) * ℓ := by
    have : ((keyData x C).D : ℝ) ≤ (C + 2) * ℓ := by exact_mod_cast hD
    have : (0 : ℝ) ≤ 3 * β * ℓ := by positivity
    nlinarith
  have hld := (hrow (keyData x C) N (Enc8RecId.keyData_good hx) hN hnR hr'R hDR b hb).1
  -- to naturals
  have hcc : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
  have hnat : ldMax (P := params x) b ≤ ⌈c⌉₊ * ℓ * L := by
    have : (ldMax (P := params x) b : ℝ) ≤ (⌈c⌉₊ : ℝ) * ℓ * L := by
      refine hld.trans ?_
      have : (0 : ℝ) ≤ ℓ * L := by positivity
      nlinarith
    exact_mod_cast this
  have hℓ : ℓ ≤ 2 ^ L := ell_le_pow
  have hLL : L ≤ 2 ^ L := lam_le_two_pow
  have hcp : ⌈c⌉₊ ≤ 2 ^ ⌈c⌉₊ := (Nat.lt_two_pow_self).le
  have hlam : (params x).lam = L := rfl
  calc ldMax (P := params x) b ≤ ⌈c⌉₊ * ℓ * L := hnat
    _ ≤ 2 ^ ⌈c⌉₊ * 2 ^ L * 2 ^ L := Nat.mul_le_mul (Nat.mul_le_mul hcp hℓ) hLL
    _ = 2 ^ (⌈c⌉₊ + 2 * L) := by rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ ((⌈c⌉₊ + 2 + KB B C) * (params x).lam ^ 3) := by
      rw [hlam] at hcube h1c ⊢
      generalize KB B C = K
      generalize ⌈c⌉₊ = A
      generalize L ^ 3 = T at hcube h1c ⊢
      exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end Enc8PayloadG

end G

end PaperII.Batch8
