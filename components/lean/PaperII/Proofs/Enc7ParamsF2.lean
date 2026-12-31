import PaperII.Proofs.Enc7Arith

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

lemma logb3_lt : Real.logb 2 3 < 2 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num

lemma ceil_nV_le (x : RedInput) : ⌈(nV x : ℝ) * Real.logb 2 3⌉₊ ≤ 2 * nV x := by
  apply Nat.ceil_le.2
  have : 0 ≤ (nV x : ℝ) := Nat.cast_nonneg _
  push_cast
  nlinarith [logb3_lt]

/-- The constant `K_0` of the parameter bounds. -/
abbrev K0 (B C : ℕ) : ℕ := (C + 3) * (4 * (max B 2) ^ 2 + 4) + 14 * (max B 2) ^ 2 * (c0 B + C + 1)
  + 14 * (max B 2) ^ 2 + 1

lemma basic_bounds {B C : ℕ} (hC : 1 ≤ C) (x : RedInput) (h : x.Hyp B C) :
    let Q := (x.Nfix + 1) * x.lamR
    Nat.clog 2 (Φ x C) ≤ K0 B C * Q ∧ nV x ≤ K0 B C * Q ∧ M1 x ≤ K0 B C * Q ∧
      M1 x * lν x ≤ K0 B C * Q ∧ 1 ≤ K0 B C * Q := by
  intro Q
  have hl := lam_pos x
  have hQ : x.Nfix + 1 ≤ Q := Nat.le_mul_of_pos_right _ hl
  have hnI := nI_le x h
  have hnV := nV_le x h
  have hM1 := M1_le x h
  have hn : n x ≤ 2 * (x.Nfix + 1) := by rw [n_eq]; unfold RedInput.Nfix; omega
  have hΦ := clogΦ_le x hC
  have hlν := lν_le x hC h
  have hlν' : lν x ≤ (c0 B + C + 1) * x.lamR := by nlinarith
  have hK1 : (C + 3) * (4 * (max B 2) ^ 2 + 4) ≤ K0 B C := by unfold K0; omega
  have hK2 : 14 * (max B 2) ^ 2 * (c0 B + C + 1) ≤ K0 B C := by unfold K0; omega
  have hK3 : 14 * (max B 2) ^ 2 ≤ K0 B C := by unfold K0; omega
  have hK4 : 1 ≤ K0 B C := by unfold K0; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc Nat.clog 2 (Φ x C) ≤ (C + 3) * x.lamR * (nI x + 2 * n x) := hΦ
      _ ≤ (C + 3) * x.lamR * ((4 * (max B 2) ^ 2 + 4) * (x.Nfix + 1)) := by
          apply Nat.mul_le_mul_left; nlinarith
      _ = (C + 3) * (4 * (max B 2) ^ 2 + 4) * Q := by ring
      _ ≤ K0 B C * Q := Nat.mul_le_mul_right _ hK1
  · calc nV x ≤ (max B 2) ^ 2 * (x.Nfix + 1) * 10 := hnV
      _ ≤ 14 * (max B 2) ^ 2 * Q := by nlinarith
      _ ≤ K0 B C * Q := Nat.mul_le_mul_right _ hK3
  · calc M1 x ≤ (max B 2) ^ 2 * (x.Nfix + 1) * 14 := hM1
      _ ≤ 14 * (max B 2) ^ 2 * Q := by nlinarith
      _ ≤ K0 B C * Q := Nat.mul_le_mul_right _ hK3
  · calc M1 x * lν x ≤ ((max B 2) ^ 2 * (x.Nfix + 1) * 14) * ((c0 B + C + 1) * x.lamR) :=
        Nat.mul_le_mul hM1 hlν'
      _ = 14 * (max B 2) ^ 2 * (c0 B + C + 1) * Q := by ring
      _ ≤ K0 B C * Q := Nat.mul_le_mul_right _ hK2
  · nlinarith

theorem encParamsF2M : PF.EncParamsF2M := by
  intro B C _ hC
  refine ⟨144 * K0 B C + 7, by positivity, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := basic_bounds hC x hx.1
  have hc := ceil_nV_le x
  have hNl := Nlam_le x
  set P := K0 B C * ((x.Nfix + 1) * x.lamR) with hP
  have hR1 : R1 x C ≤ 22 * P + 2 * x.μ' := by
    unfold R1 H' H0; omega
  have hE1 : E1 x C ≤ 23 * P + 2 * x.μ' := by unfold E1; omega
  have hKf : Kf x C ≤ 72 * P + 7 * x.μ' := by
    unfold Kf H' H0
    have : M1 x * (2 * lν x + 1) = 2 * (M1 x * lν x) + M1 x := by ring
    omega
  have hT : 2 * R1 x C + M1 x * (3 * lν x + 1) ≤ 72 * P + 7 * x.μ' := by
    have : M1 x * (3 * lν x + 1) = 3 * (M1 x * lν x) + M1 x := by ring
    omega
  have hPr : (P : ℝ) ≤ K0 B C * (2 * ((x.Nfix : ℝ) * x.lamR + 1)) := by
    rw [hP]; push_cast
    have : (((x.Nfix + 1) * x.lamR : ℕ) : ℝ) ≤ ((2 * (x.Nfix * x.lamR + 1) : ℕ) : ℝ) := by
      exact_mod_cast hNl
    push_cast at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hK : (1 : ℝ) ≤ K0 B C := by exact_mod_cast (show 1 ≤ K0 B C by unfold K0; omega)
  have hpos : (0 : ℝ) ≤ (x.Nfix : ℝ) * x.lamR := by positivity
  have hμ : (0 : ℝ) ≤ x.μ' := by positivity
  have fin : ∀ v : ℕ, v ≤ 72 * P + 7 * x.μ' →
      (v : ℝ) ≤ (144 * K0 B C + 7 : ℕ) * ((x.Nfix : ℝ) * x.lamR + x.μ' + 1) := by
    intro v hv
    have : (v : ℝ) ≤ 72 * P + 7 * x.μ' := by exact_mod_cast hv
    rw [Nat.cast_add, Nat.cast_mul]
    generalize (K0 B C : ℝ) = kk at *
    norm_num
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := fin _ (by omega : R1 x C ≤ _); push_cast at this ⊢; linarith
  · have := fin _ (by omega : E1 x C ≤ _); push_cast at this ⊢; linarith
  · have := fin _ hKf; push_cast at this ⊢; linarith
  · have := fin _ hT; push_cast at this ⊢; linarith

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.encParamsF2M
