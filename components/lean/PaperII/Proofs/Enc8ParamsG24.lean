/-
Paper II, Appendix A, Part G, `enc:parameters`: the bound on the message variables
(`NXBoundG`) for the main and the trial instances, and `G.EncParametersGM`.
-/
import PaperII.Proofs.Enc8ParamsG23

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.multiGoal false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PayloadG

open Classical

noncomputable section

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

/-- The closing arithmetic. -/
lemma close_real {nX nU a w l c Ty J K N L μ T : ℕ}
    (hX : (nX : ℝ) ≤ (nU : ℝ) + 2 * (a : ℝ) + (w : ℝ) + 3 * (l : ℝ) + 2 * (c : ℝ) +
      (Ty : ℝ) * ((J : ℝ) * ((J : ℝ) - 1)))
    (hnU : nU ≤ T) (ha : a ≤ K * T) (hw : w ≤ K * T) (hl : l ≤ K * T) (hc : c ≤ K * T)
    (hTy : Ty ≤ 192 * L) (hJ : (J : ℝ) * J ≤ 4 * ((N : ℝ) + 1) ^ ((3 : ℝ) / 4))
    (hLT : L * (N + 1) ≤ T) (hT : T ≤ 2 * (N * L * L + L * μ + 1)) :
    (nX : ℝ) ≤ (2 * (8 * (K : ℝ) + 769)) * ((N : ℝ) * (L : ℝ) ^ 2 + (L : ℝ) * μ + 1) := by
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hJJ : (J : ℝ) * ((J : ℝ) - 1) ≤ (J : ℝ) * J := by nlinarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith
  have hpow : ((N : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) + 1 := by
    have := Real.rpow_le_rpow_of_exponent_le hN1 (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hTy' : (Ty : ℝ) ≤ 192 * (L : ℝ) := by exact_mod_cast hTy
  have hTy0 : (0 : ℝ) ≤ Ty := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hLT' : (L : ℝ) * ((N : ℝ) + 1) ≤ T := by exact_mod_cast hLT
  have hJterm : (Ty : ℝ) * ((J : ℝ) * ((J : ℝ) - 1)) ≤ 768 * (T : ℝ) := by
    have hJJ0 : (0 : ℝ) ≤ (J : ℝ) * J := by positivity
    calc (Ty : ℝ) * ((J : ℝ) * ((J : ℝ) - 1)) ≤ (Ty : ℝ) * ((J : ℝ) * J) :=
          mul_le_mul_of_nonneg_left hJJ hTy0
      _ ≤ (192 * (L : ℝ)) * (4 * ((N : ℝ) + 1)) := by
          apply mul_le_mul hTy' (hJ.trans (by linarith)) hJJ0 (by positivity)
      _ = 768 * ((L : ℝ) * ((N : ℝ) + 1)) := by ring
      _ ≤ 768 * (T : ℝ) := by linarith
  have hsum : nU + 2 * a + w + 3 * l + 2 * c ≤ (8 * K + 1) * T := by
    have e : (8 * K + 1) * T = 8 * (K * T) + T := by ring
    omega
  have hsum' : ((nU : ℝ) + 2 * (a : ℝ) + (w : ℝ) + 3 * (l : ℝ) + 2 * (c : ℝ)) ≤
      ((8 * K + 1) * T : ℕ) := by exact_mod_cast hsum
  have hT' : (T : ℝ) ≤ 2 * ((N : ℝ) * (L : ℝ) ^ 2 + (L : ℝ) * μ + 1) := by
    have : (T : ℝ) ≤ ((2 * (N * L * L + L * μ + 1) : ℕ) : ℝ) := by exact_mod_cast hT
    push_cast at this; nlinarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  push_cast at hsum'
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  calc (nX : ℝ) ≤ (8 * (K : ℝ) + 1) * T + 768 * T := by linarith
    _ = (8 * (K : ℝ) + 769) * T := by ring
    _ ≤ (8 * (K : ℝ) + 769) * (2 * ((N : ℝ) * (L : ℝ) ^ 2 + (L : ℝ) * μ + 1)) :=
        mul_le_mul_of_nonneg_left hT' (by positivity)
    _ = _ := by ring

lemma T_le (x : RedInput) (μ : ℕ) :
    Tb x μ ≤ 2 * (x.Ngen * lam x.Ngen * lam x.Ngen + lam x.Ngen * μ + 1) := by
  unfold Tb
  rcases Nat.eq_zero_or_pos x.Ngen with h0 | h0
  · rw [h0, Enc8Final.lam0]; omega
  · have : (x.Ngen + 1) * lam x.Ngen * lam x.Ngen ≤ 2 * (x.Ngen * lam x.Ngen * lam x.Ngen) := by
      have e : (x.Ngen + 1) * lam x.Ngen * lam x.Ngen =
          x.Ngen * lam x.Ngen * lam x.Ngen + lam x.Ngen * lam x.Ngen := by ring
      have : lam x.Ngen * lam x.Ngen ≤ x.Ngen * lam x.Ngen * lam x.Ngen := by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ h0
      omega
    omega

lemma LT_le (x : RedInput) (μ : ℕ) : lam x.Ngen * (x.Ngen + 1) ≤ Tb x μ := by
  have := (base_rel x μ).2.1
  have h2 := (base_rel x μ).2.2.2.2.2.1
  have e : lam x.Ngen * (x.Ngen + 1) = (x.Ngen + 1) * lam x.Ngen := by ring
  omega

/-- **The bound on the message variables**. -/
theorem nXBoundG : NXBoundG := by
  intro B C hB hC
  obtain ⟨A, hA1, hA⟩ := sizes B C hC
  obtain ⟨Kt, hKt⟩ := totals B C hC
  obtain ⟨ca, hca⟩ := Enc8AsmPot.assemblyPotM B C hB hC
  set Kw := 16 * (2622976 * A + 72 * A + 44 * Kt) + 12 * ca * A
  set K := Kt + 1344 * A + Kw
  refine ⟨2 * (8 * (K : ℝ) + 769), by positivity, fun x hx hD b hb => ?_⟩
  obtain ⟨hn, hr, hmR, hmH, hmT, hV, hM, hdB, hdd, hr0, hlN, hbr⟩ := hA x hx
  obtain ⟨hHb, hnrw⟩ := hbr b hb
  have hasm := hca x hx hD b hb
  have hL1 : 1 ≤ lam x.Ngen := Enc8Final.lam_pos x.Ngen
  have hdd3 := ddG_le_lam (x := x)
  have htyB := tyB_lam (x := x)
  -- the bounds common to both instances, for `μ`
  have common : ∀ μ : ℕ, ∑ θ : TyG x, aG x C b θ ≤ K * Tb x μ ∧
      ∀ ca' aB : ℕ, ca' = ca → aB ≤ 4 * ddG x * mTot (keyData x C) (params x) →
        ∑ θ : TyG x, tcG x C (numsG x C b μ) θ * m1G x ca' θ + ca' * (params x).lam * aB ≤
          K * Tb x μ := by
    intro μ
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := base_rel x μ
    obtain ⟨hcT, hlT, hq⟩ := hKt x hx b hb μ
    set G := x.Ngen + 1
    set L := lam x.Ngen
    set T := Tb x μ
    have hnL : (keyData x C).n * L ≤ A * T := by
      calc (keyData x C).n * L ≤ (A * G) * L := Nat.mul_le_mul_right _ hn
        _ = A * (G * L) := by ring
        _ ≤ A * T := Nat.mul_le_mul_left _ (b2.trans b6)
    have hnLL : (keyData x C).n * (L * L) ≤ A * T := by
      calc (keyData x C).n * (L * L) ≤ (A * G) * (L * L) := Nat.mul_le_mul_right _ hn
        _ = A * (G * L * L) := by ring
        _ ≤ A * T := Nat.mul_le_mul_left _ b8
    refine ⟨?_, ?_⟩
    · refine aG_sum.trans ?_
      have h1 : 16 * tyB x ≤ 192 * L := by omega
      have h2 : 2 * (keyData x C).n + 4 * (keyData x C).r' + nrw (P := params x) b ≤
          6 * (A * G) + A * (G * L) := by omega
      calc 16 * tyB x * (2 * (keyData x C).n + 4 * (keyData x C).r' + nrw (P := params x) b)
          ≤ (192 * L) * (6 * (A * G) + A * (G * L)) := Nat.mul_le_mul h1 h2
        _ = 1152 * A * (G * L) + 192 * A * (G * L * L) := by ring
        _ ≤ 1152 * A * T + 192 * A * T :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (b2.trans b6)) (Nat.mul_le_mul_left _ b8)
        _ ≤ K * T := by
            have e : K * T = Kt * T + 1344 * A * T + Kw * T := by ring
            have e2 : 1152 * A * T + 192 * A * T = 1344 * A * T := by ring
            omega
    · intro ca' aB hca' haB
      subst hca'
      have hYq : (numsG x C b μ).Ymax ≤ (numsG x C b μ).qmax :=
        (nums_le (x := x) (C := C) (ctrG x C) μ b).2.2.2.2.1
      have h1 : ∑ θ : TyG x, tcG x C (numsG x C b μ) θ * m1G x ca' θ ≤
          16 * (2622976 * ((keyData x C).n * L) + 72 * ((keyData x C).n * (L * L)) +
            22 * (L * (numsG x C b μ).qmax)) := tcm_sum (x := x) (C := C) hYq ca'
      have hLq : L * (numsG x C b μ).qmax ≤ 2 * Kt * T := by
        have := mulS (μ := μ) (q := 1) hq (show L ≤ 1 * L by omega)
        rw [mul_comm]; simpa using this
      have hasmB : ca' * (params x).lam * aB ≤ 12 * ca' * A * T := by
        have hL' : (params x).lam = L := rfl
        rw [hL']
        calc ca' * L * aB ≤ ca' * L * (4 * (3 * L) * (A * G)) :=
              Nat.mul_le_mul_left _ (haB.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hdd3) hmT))
          _ = 12 * ca' * A * (G * L * L) := by ring
          _ ≤ 12 * ca' * A * T := Nat.mul_le_mul_left _ b8
      have e : K * T = Kt * T + 1344 * A * T + (16 * (2622976 * (A * T) + 72 * (A * T) +
          22 * (2 * Kt * T)) + 12 * ca' * A * T) := by ring
      have h1' : ∑ θ : TyG x, tcG x C (numsG x C b μ) θ * m1G x ca' θ ≤
          16 * (2622976 * (A * T) + 72 * (A * T) + 22 * (2 * Kt * T)) := by
        refine h1.trans (Nat.mul_le_mul_left _ ?_)
        omega
      omega
  have hJ := JG_sq_le (x := x)
  have hnU : x.U.card ≤ x.Ngen := (Batch7.Proofs.k_le (x := x)).trans (by unfold RedInput.Ngen; omega)
  refine ⟨?_, ?_⟩
  · -- the main instance
    intro o ho
    obtain ⟨X, o'⟩ := o
    have hadm := (mem_sigma.1 ho).2
    have hAdm := (mem_filter.1 hadm).2
    have hX := nX_le_admG hAdm (aG x C b) (mG x ca)
      (pot_main hb hasm (fun ς hς => (rowsOf_spec _ _ b ς hς).2) rowsOf_length_le X)
    have hw := admG_weighted hAdm (mG x ca) (m1G x ca) (ca * (params x).lam) (mG_split ca)
    obtain ⟨ha, hrest⟩ := common x.μ'
    have hw' := hrest ca _ rfl le_rfl
    obtain ⟨hcT, hlT, -⟩ := hKt x hx b hb x.μ'
    have hTy : Fintype.card (Lsys b (rowsOf (P := params x) b) X).Ty ≤ 192 * lam x.Ngen := by
      show Fintype.card (TyG x) ≤ _
      rw [card_TyG]; omega
    have hnUT : x.U.card ≤ Tb x x.μ' := by
      have := (base_rel x x.μ').1; have := (base_rel x x.μ').2.2.2.2.2.1
      omega
    have hc := close_real (T := Tb x x.μ') (K := K) (N := x.Ngen) (L := lam x.Ngen) (μ := x.μ')
      hX hnUT ha (hw.trans hw') (hlT.trans (Nat.mul_le_mul_right _ (by omega)))
      (hcT.trans (Nat.mul_le_mul_right _ (by omega))) hTy hJ (LT_le x x.μ') (T_le x x.μ')
    exact hc
  · -- the trial instances
    intro S hS o ho
    have hAdm := (mem_filter.1 ho).2
    have hX := nX_le_admG hAdm (aG x C b) (mG x ca)
      (pot_trial hb hasm (fun ς hς => (hS.2.1 ς hς).2) hS.1)
    have hw := admG_weighted hAdm (mG x ca) (m1G x ca) (ca * (params x).lam) (mG_split ca)
    obtain ⟨ha, hrest⟩ := common 0
    have hw' := hrest ca 0 rfl (Nat.zero_le _)
    obtain ⟨hcT, hlT, -⟩ := hKt x hx b hb 0
    have hcT' : ∑ κ, cTt x C (numsG x C b 0) κ ≤ K * Tb x 0 :=
      (sum_le_sum fun κ _ => cTt_le (x := x) (C := C) _ κ).trans
        (hcT.trans (Nat.mul_le_mul_right _ (by omega)))
    have hlT' : ∑ κ, lTt x C b (numsG x C b 0) κ ≤ K * Tb x 0 :=
      (sum_le_sum fun κ _ => lTt_le (x := x) (C := C) (b := b) _ κ).trans
        (hlT.trans (Nat.mul_le_mul_right _ (by omega)))
    have hTy : Fintype.card (Ltr b S).Ty ≤ 192 * lam x.Ngen := by
      show Fintype.card (TyG x) ≤ _
      rw [card_TyG]; omega
    have hc := close_real (T := Tb x 0) (K := K) (N := x.Ngen) (L := lam x.Ngen) (μ := 0)
      hX (Nat.zero_le _) ha (hw.trans hw') hlT' hcT' hTy hJ (LT_le x 0) (T_le x 0)
    simp only [Nat.cast_zero, mul_zero, add_zero] at hc
    exact hc

/-- **`enc:parameters`** (Part G). -/
theorem encParametersGM : EncParametersGM := encParametersGM_of_nX nXBoundG

end

end Enc8ParamsG

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8ParamsG.nXBoundG
#print axioms PaperII.Batch8.G.Enc8ParamsG.encParametersGM
