/-
Paper II, Appendix A, Part G, `enc:parameters`: the totals per kind. With `G = N+1`,
`S = Gλ + μ' + 1` and `T = Gλ² + λμ' + 1`, the counts and lengths per kind of
`tab:enc-G-links` are `O(T)` in total.
-/
import PaperII.Proofs.Enc8ParamsG20

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.multiGoal false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PayloadG

noncomputable section

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

/-- `S = (N+1)λ + μ + 1`. -/
def Sb (x : RedInput) (μ : ℕ) : ℕ := (x.Ngen + 1) * lam x.Ngen + μ + 1

/-- `T = (N+1)λ² + λμ + 1`. -/
def Tb (x : RedInput) (μ : ℕ) : ℕ := (x.Ngen + 1) * lam x.Ngen * lam x.Ngen + lam x.Ngen * μ + 1

lemma base_rel (x : RedInput) (μ : ℕ) :
    x.Ngen + 1 ≤ Sb x μ ∧ (x.Ngen + 1) * lam x.Ngen ≤ Sb x μ ∧ μ ≤ Sb x μ ∧ 1 ≤ Sb x μ ∧
    lam x.Ngen ≤ Sb x μ ∧ Sb x μ ≤ Tb x μ ∧ lam x.Ngen * Sb x μ ≤ 2 * Tb x μ ∧
    (x.Ngen + 1) * lam x.Ngen * lam x.Ngen ≤ Tb x μ ∧ 1 ≤ Tb x μ := by
  have hL : 1 ≤ lam x.Ngen := Enc8Final.lam_pos x.Ngen
  unfold Sb Tb
  set L := lam x.Ngen
  set G := x.Ngen + 1
  have h1 : G ≤ G * L := Nat.le_mul_of_pos_right _ hL
  have h2 : G * L ≤ G * L * L := Nat.le_mul_of_pos_right _ hL
  have h3 : μ ≤ L * μ := Nat.le_mul_of_pos_left _ hL
  have h4 : L ≤ G * L := Nat.le_mul_of_pos_left _ (by omega)
  have e : L * ((G * L) + μ + 1) = G * L * L + L * μ + L := by ring
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, by omega, by omega⟩
  rw [e]; omega

lemma mulS {μ a c p q : ℕ} (ha : a ≤ p * Sb x μ) (hc : c ≤ q * lam x.Ngen) :
    a * c ≤ (2 * p * q) * Tb x μ := by
  have := (base_rel x μ).2.2.2.2.2.2.1
  calc a * c ≤ (p * Sb x μ) * (q * lam x.Ngen) := Nat.mul_le_mul ha hc
    _ = (p * q) * (lam x.Ngen * Sb x μ) := by ring
    _ ≤ (p * q) * (2 * Tb x μ) := Nat.mul_le_mul_left _ this
    _ = (2 * p * q) * Tb x μ := by ring

lemma mulG {μ a c p q : ℕ} (ha : a ≤ p * (x.Ngen + 1)) (hc : c ≤ q * lam x.Ngen) :
    a * c ≤ (p * q) * Sb x μ := by
  have := (base_rel x μ).2.1
  calc a * c ≤ (p * (x.Ngen + 1)) * (q * lam x.Ngen) := Nat.mul_le_mul ha hc
    _ = (p * q) * ((x.Ngen + 1) * lam x.Ngen) := by ring
    _ ≤ (p * q) * Sb x μ := Nat.mul_le_mul_left _ this

/-- `Σ_{i<h}(i+1)(t_i+2)⌊n/P_i⌋4^i ≤ 2^16 n` in `ℕ`. -/
lemma rec_nat : ∑ i ∈ range (params x).h,
    (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i * 4 ^ i ≤
      65536 * (keyData x C).n := by
  have := rec_sum_le (x := x) (C := C)
  norm_num at this
  exact_mod_cast this

lemma rec_nat0 : ∑ i ∈ range (params x).h,
    2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i ≤
      131072 * (keyData x C).n := by
  refine le_trans ?_ (show 2 * (65536 * (keyData x C).n) ≤ _ by omega)
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (rec_nat (x := x) (C := C)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
  calc 2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i
      = 2 * ((i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i) * 1 := by ring
    _ ≤ 2 * ((i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i) * 4 ^ i :=
        Nat.mul_le_mul_left _ this
    _ = _ := by ring

/-- **The orders of the numbers in `ℕ`**. -/
theorem ordNat (B C : ℕ) (hC : 1 ≤ C) : ∃ K : ℕ, ∀ x : RedInput, x.Hyp B C →
    ∀ b ∈ extBranches (keyData x C) (params x), ∀ μ : ℕ,
      (numsG x C b μ).qmax ≤ K * Sb x μ ∧ (numsG x C b μ).Rtr ≤ K * Sb x μ ∧
      (numsG x C b μ).EG ≤ K * Tb x μ ∧ (numsG x C b μ).KG ≤ K * Tb x μ ∧ ctrG x C ≤ K := by
  obtain ⟨c, hc, hO⟩ := orders_gen B C hC
  obtain ⟨c0, hc0⟩ := ctrG_le B C hC
  obtain ⟨A, hA1, hA⟩ := sizes B C hC
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = ⌈c⌉₊ * (c0 + 1) := ⟨_, rfl⟩
  refine ⟨K1 + 10 * A + 10 + c0, fun x hx b hb μ => ?_⟩
  obtain ⟨-, -, -, -, -, -, hM, -, -, -, -, hbr⟩ := hA x hx
  obtain ⟨hHb, -⟩ := hbr b hb
  have hct := (hc0 x hx).1
  obtain ⟨hE, hK, hq⟩ := hO x hx (ctrG x C) μ b hb
  have hcK : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
  have hL1 : 1 ≤ lam x.Ngen := Enc8Final.lam_pos x.Ngen
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := base_rel x μ
  have hN0 : (0 : ℝ) ≤ x.Ngen := Nat.cast_nonneg _
  have hT : ((x.Ngen : ℝ) * lam x.Ngen ^ 2 + lam x.Ngen * μ + 1) ≤ (Tb x μ : ℝ) := by
    have : (x.Ngen : ℝ) * lam x.Ngen ^ 2 ≤ ((x.Ngen + 1) * lam x.Ngen * lam x.Ngen : ℕ) := by
      push_cast; nlinarith [sq_nonneg (lam x.Ngen : ℝ)]
    unfold Tb; push_cast at this ⊢; linarith
  have hS : ((x.Ngen : ℝ) * lam x.Ngen + μ + 1) ≤ (Sb x μ : ℝ) := by
    have : (x.Ngen : ℝ) * lam x.Ngen ≤ ((x.Ngen + 1) * lam x.Ngen : ℕ) := by
      push_cast; nlinarith [(Nat.cast_nonneg (lam x.Ngen) : (0 : ℝ) ≤ lam x.Ngen)]
    unfold Sb; push_cast at this ⊢; linarith
  have hct1 : ((ctrG x C : ℝ) + 1) ≤ ((c0 + 1 : ℕ) : ℝ) := by push_cast; exact_mod_cast (by omega)
  have hTpos : (0 : ℝ) ≤ (x.Ngen : ℝ) * lam x.Ngen ^ 2 + lam x.Ngen * μ + 1 := by positivity
  have hcpos : (0 : ℝ) ≤ (⌈c⌉₊ : ℝ) := Nat.cast_nonneg _
  have qnat : (numsG x C b μ).qmax ≤ K1 * Sb x μ := by
    have : ((numsG x C b μ).qmax : ℝ) ≤ ((K1 * Sb x μ : ℕ) : ℝ) := by
      calc ((numsG x C b μ).qmax : ℝ) ≤ c * (x.Ngen * lam x.Ngen + μ + 1) := hq
        _ ≤ (⌈c⌉₊ : ℝ) * (Sb x μ : ℝ) := mul_le_mul hcK hS (by positivity) hcpos
        _ ≤ ((K1 * Sb x μ : ℕ) : ℝ) := by
          rw [hK1]; push_cast
          have : (⌈c⌉₊ : ℝ) ≤ (⌈c⌉₊ : ℝ) * ((c0 : ℝ) + 1) := by
            nlinarith [(Nat.cast_nonneg c0 : (0 : ℝ) ≤ c0)]
          nlinarith [(Nat.cast_nonneg (Sb x μ) : (0 : ℝ) ≤ Sb x μ)]
    exact_mod_cast this
  have bigT : ∀ v : ℕ, (v : ℝ) ≤ c * (ctrG x C + 1) *
      (x.Ngen * lam x.Ngen ^ 2 + lam x.Ngen * μ + 1) → v ≤ K1 * Tb x μ := by
    intro v hv
    have : (v : ℝ) ≤ ((K1 * Tb x μ : ℕ) : ℝ) := by
      calc (v : ℝ) ≤ c * (ctrG x C + 1) * (x.Ngen * lam x.Ngen ^ 2 + lam x.Ngen * μ + 1) := hv
        _ ≤ ((⌈c⌉₊ : ℝ) * ((c0 + 1 : ℕ) : ℝ)) * (Tb x μ : ℝ) := by
          apply mul_le_mul (mul_le_mul hcK hct1 (by positivity) hcpos) hT hTpos (by positivity)
        _ = ((K1 * Tb x μ : ℕ) : ℝ) := by rw [hK1]; push_cast; ring
    exact_mod_cast this
  have eR : (numsG x C b μ).Rtr = 2 * (Hb (P := params x) b + μ + 4 *
      Mtr (keyData x C) (params x) + 4) := rfl
  have hHbS : Hb (P := params x) b ≤ A * Sb x μ := hHb.trans (Nat.mul_le_mul_left _ b2)
  have hMS : Mtr (keyData x C) (params x) ≤ A * Sb x μ := hM.trans (Nat.mul_le_mul_left _ b1)
  refine ⟨qnat.trans (Nat.mul_le_mul_right _ (by omega)), ?_, (bigT _ hE).trans
    (Nat.mul_le_mul_right _ (by omega)), (bigT _ hK).trans (Nat.mul_le_mul_right _ (by omega)),
    by omega⟩
  rw [eR]
  have e : (K1 + 10 * A + 10 + c0) * Sb x μ = K1 * Sb x μ + 10 * (A * Sb x μ) + 8 * Sb x μ +
      c0 * Sb x μ + 2 * Sb x μ := by ring
  rw [e]
  omega

end

end Enc8ParamsG

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8ParamsG.ordNat
