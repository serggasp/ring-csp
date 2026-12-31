/-
Paper II, Appendix A, Part G, `enc:parameters`: the count of outer indices and of trial outer data
(real numbers), `O(N/ℓ + N^{1/2} λ log₂(N + μ' + 2) + 1)` bits.
-/
import PaperII.Proofs.Enc8ParamsG11

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PayloadG

open Classical

noncomputable section

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

/-- `L = log₂(N + μ + 2)`. -/
abbrev LG (x : RedInput) (μ : ℕ) : ℝ := Real.logb 2 ((x.Ngen : ℝ) + μ + 2)

lemma LG_ge_one (μ : ℕ) : 1 ≤ LG x μ := by
  rw [LG, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  norm_num; positivity

lemma ell_le_LG (μ : ℕ) : (ell x.Ngen : ℝ) ≤ LG x μ + 1 := by
  have h := MessagesProof.clog_le (x.Ngen + 2) (by omega)
  have h2 : Real.logb 2 ((x.Ngen + 2 : ℕ) : ℝ) ≤ LG x μ := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    push_cast; have : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
    linarith
  unfold ell
  linarith

lemma lamR_eq : x.lamR = lam x.Ngen := rfl

lemma FG1 (μ : ℕ) : (ell x.Ngen : ℝ) ≤ Real.sqrt x.Ngen * (lam x.Ngen : ℝ) * LG x μ + 2 := by
  have hL := LG_ge_one (x := x) μ
  have hl : (1 : ℝ) ≤ lam x.Ngen := by exact_mod_cast lam_pos' x.Ngen
  rcases Nat.eq_zero_or_pos x.Ngen with h0 | h0
  · have e : ell x.Ngen = 1 := by rw [h0]; exact Enc8Final.ell0
    rw [e]; push_cast
    have : 0 ≤ Real.sqrt x.Ngen * (lam x.Ngen : ℝ) * LG x μ := by positivity
    linarith
  · have hs : (1 : ℝ) ≤ Real.sqrt x.Ngen := by
      rw [Real.one_le_sqrt]; exact_mod_cast h0
    have := ell_le_LG (x := x) μ
    have : LG x μ ≤ Real.sqrt x.Ngen * lam x.Ngen * LG x μ := by
      have : 1 ≤ Real.sqrt x.Ngen * lam x.Ngen := by nlinarith
      nlinarith
    linarith

lemma JG_two (hJ : JG x ≠ 1) :
    1 ≤ x.Ngen ∧ (JG x : ℝ) * JG x ≤ 4 * Real.sqrt x.Ngen ∧ (JG x : ℝ) ≤ 2 * Real.sqrt x.Ngen := by
  set t := (x.Ngen : ℝ) ^ ((1 : ℝ) / 4) with htd
  have ht : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hJ2 : 2 ≤ JG x := by have := JG_pos x; omega
  have hc : 2 ≤ ⌈t⌉₊ := by
    unfold JG at hJ2
    rcases le_total 1 ⌈t⌉₊ with h | h
    · rw [max_eq_right h] at hJ2; exact hJ2
    · rw [max_eq_left h] at hJ2; omega
  have ht1 : 1 < t := by
    by_contra h; push Not at h
    have : ⌈t⌉₊ ≤ 1 := Nat.ceil_le.2 (by exact_mod_cast h)
    omega
  have hN0 : (0 : ℝ) ≤ x.Ngen := Nat.cast_nonneg _
  have h4 : t ^ 4 = x.Ngen := by
    rw [htd, ← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  have h2 : t ^ 2 = Real.sqrt x.Ngen := by
    rw [htd, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  have hN : (1 : ℝ) < x.Ngen := by rw [← h4]; exact one_lt_pow₀ ht1 (by norm_num)
  have hN1 : 1 ≤ x.Ngen := by
    have : 0 < x.Ngen := by exact_mod_cast (show (0 : ℝ) < x.Ngen by linarith)
    omega
  have h1 := JG_le (x := x)
  rw [← htd] at h1
  have hJ0 : (0 : ℝ) ≤ JG x := Nat.cast_nonneg _
  have hJt : (JG x : ℝ) ≤ 2 * t := by linarith
  have htt : t ≤ t ^ 2 := by nlinarith
  refine ⟨hN1, ?_, ?_⟩
  · nlinarith
  · nlinarith

lemma FG2 (μ : ℕ) : (JG x : ℝ) * ell x.Ngen ≤ 4 * Real.sqrt x.Ngen * lam x.Ngen * LG x μ + 2 := by
  have hL := LG_ge_one (x := x) μ
  have hl : (1 : ℝ) ≤ lam x.Ngen := by exact_mod_cast lam_pos' x.Ngen
  by_cases hJ : JG x = 1
  · rw [hJ]; push_cast
    have := FG1 (x := x) μ
    have : 0 ≤ Real.sqrt x.Ngen * lam x.Ngen * LG x μ := by positivity
    linarith
  · obtain ⟨-, -, hJ2⟩ := JG_two hJ
    have h1 := ell_le_LG (x := x) μ
    have hs : 0 ≤ Real.sqrt x.Ngen := Real.sqrt_nonneg _
    have hll : (0 : ℝ) ≤ ell x.Ngen := Nat.cast_nonneg _
    calc (JG x : ℝ) * ell x.Ngen ≤ (2 * Real.sqrt x.Ngen) * (2 * LG x μ) :=
          mul_le_mul hJ2 (by linarith) hll (by positivity)
      _ = 4 * Real.sqrt x.Ngen * 1 * LG x μ := by ring
      _ ≤ 4 * Real.sqrt x.Ngen * lam x.Ngen * LG x μ := by gcongr
      _ ≤ _ := by linarith

lemma FG3 : (CHn x : ℝ) ≤ 768 * Real.sqrt x.Ngen * lam x.Ngen := by
  have hl : (1 : ℝ) ≤ lam x.Ngen := by exact_mod_cast lam_pos' x.Ngen
  unfold CHn
  split_ifs with hJ
  · push_cast; positivity
  · obtain ⟨-, hJJ, -⟩ := JG_two hJ
    have hT : (tyB x : ℝ) ≤ 12 * lam x.Ngen := by exact_mod_cast tyB_lam (x := x)
    push_cast
    have hs : 0 ≤ Real.sqrt x.Ngen := Real.sqrt_nonneg _
    calc (JG x : ℝ) * JG x * (16 * tyB x) ≤ (4 * Real.sqrt x.Ngen) * (16 * (12 * lam x.Ngen)) :=
          mul_le_mul hJJ (by linarith) (by positivity) (by positivity)
      _ = _ := by ring

/-- `Z = 2^{L + K_B λ³}`. -/
lemma Zs_real (μ : ℕ) : ((Zs B C x μ : ℕ) : ℝ) = (2 : ℝ) ^ (LG x μ + (KB B C * lam x.Ngen ^ 3 : ℕ)) := by
  have hpos : (0 : ℝ) < (x.Ngen : ℝ) + μ + 2 := by positivity
  rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast]
  show (((x.Ngen + μ + 2) * 2 ^ (KB B C * (params x).lam ^ 3) : ℕ) : ℝ) = _
  rw [params_lam]; push_cast; ring

lemma final_arith {T1 T2 T3 W P a1 a2 a3 a4 : ℝ} (hW : 0 ≤ W) (hP : 0 ≤ P) (h1a : 0 ≤ a1)
    (h2a : 0 ≤ a2) (h3a : 0 ≤ a3) (h4a : 0 ≤ a4)
    (h1 : T1 ≤ a1 * (W + 1) + a2 * (P + 2)) (h2 : T2 ≤ a3 * (4 * P + 2)) (h3 : T3 ≤ a4 * P) :
    T1 + T2 + T3 ≤ (a1 + 3 * a2 + 6 * a3 + a4 + 1) * (W + P + 1) := by
  have q1 : 0 ≤ a1 * P := mul_nonneg h1a hP
  have q2 : 0 ≤ a2 * W := mul_nonneg h2a hW
  have q3 : 0 ≤ a3 * W := mul_nonneg h3a hW
  have q4 : 0 ≤ a4 * W := mul_nonneg h4a hW
  have q5 : 0 ≤ a3 * P := mul_nonneg h3a hP
  have q6 : 0 ≤ a2 * P := mul_nonneg h2a hP
  nlinarith

/-- The exponent of term (b) and (c). -/
lemma term_bc {K0 A KT : ℕ} (hA : wNu (keyData x C) (params x) ≤ A * ell x.Ngen) (μ : ℕ) :
    ((ES B C x K0 * (JG x * 11) : ℕ) : ℝ) ≤ ((11 * (K0 + A + 7 + 112 * KB B C) : ℕ) : ℝ) *
        (4 * (Real.sqrt x.Ngen * lam x.Ngen * LG x μ) + 2) ∧
    (LG x μ + (KB B C * lam x.Ngen ^ 3 : ℕ)) * ((2 * (KT + 30) * CHn x : ℕ) : ℝ) ≤
      (1536 * (KT + 30) * (1 + 32 * KB B C) : ℕ) * (Real.sqrt x.Ngen * lam x.Ngen * LG x μ) := by
  have hL := LG_ge_one (x := x) μ
  have hs : 0 ≤ Real.sqrt x.Ngen := Real.sqrt_nonneg _
  have hl0 : (0 : ℝ) ≤ lam x.Ngen := Nat.cast_nonneg _
  constructor
  · have hE : (ES B C x K0 : ℝ) ≤ ((K0 + A + 7 + 112 * KB B C : ℕ) : ℝ) * ell x.Ngen := by
      exact_mod_cast ES_le hA
    have hF := FG2 (x := x) μ
    have hJ0 : (0 : ℝ) ≤ JG x := Nat.cast_nonneg _
    have hK : (0 : ℝ) ≤ ((K0 + A + 7 + 112 * KB B C : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast
    push_cast at hE hK
    calc (ES B C x K0 : ℝ) * (JG x * 11) ≤ ((K0 + A + 7 + 112 * KB B C) * ell x.Ngen) * (JG x * 11) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
      _ = 11 * (K0 + A + 7 + 112 * KB B C) * (JG x * ell x.Ngen) := by ring
      _ ≤ 11 * (K0 + A + 7 + 112 * KB B C) * (4 * Real.sqrt x.Ngen * lam x.Ngen * LG x μ + 2) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ = _ := by ring
  · have hc : ((KB B C * lam x.Ngen ^ 3 : ℕ) : ℝ) ≤ 32 * KB B C * LG x μ := by
      have h1 : KB B C * lam x.Ngen ^ 3 ≤ KB B C * (16 * ell x.Ngen) :=
        Nat.mul_le_mul_left _ (lam_cube_all x.Ngen)
      have h1' : ((KB B C * lam x.Ngen ^ 3 : ℕ) : ℝ) ≤ KB B C * (16 * (ell x.Ngen : ℝ)) := by
        exact_mod_cast h1
      have h2 := ell_le_LG (x := x) μ
      have hK : (0 : ℝ) ≤ KB B C := Nat.cast_nonneg _
      calc ((KB B C * lam x.Ngen ^ 3 : ℕ) : ℝ) ≤ KB B C * (16 * (ell x.Ngen : ℝ)) := h1'
        _ ≤ KB B C * (32 * LG x μ) := mul_le_mul_of_nonneg_left (by linarith) hK
        _ = 32 * KB B C * LG x μ := by ring
    have hCH := FG3 (x := x)
    have hKB : (0 : ℝ) ≤ KB B C := Nat.cast_nonneg _
    have hKT : (0 : ℝ) ≤ KT := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ ((KB B C * lam x.Ngen ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hCH0 : (0 : ℝ) ≤ CHn x := Nat.cast_nonneg _
    have hX : LG x μ + ((KB B C * lam x.Ngen ^ 3 : ℕ) : ℝ) ≤ (1 + 32 * KB B C) * LG x μ := by linarith
    calc (LG x μ + ((KB B C * lam x.Ngen ^ 3 : ℕ) : ℝ)) * ((2 * (KT + 30) * CHn x : ℕ) : ℝ)
        ≤ ((1 + 32 * KB B C) * LG x μ) * (2 * (KT + 30) * (768 * Real.sqrt x.Ngen * lam x.Ngen)) := by
          rw [show ((2 * (KT + 30) * CHn x : ℕ) : ℝ) = 2 * ((KT : ℝ) + 30) * (CHn x : ℝ) by
            push_cast; ring]
          exact mul_le_mul hX (by gcongr) (by positivity) (by positivity)
      _ = _ := by push_cast; ring

/-- **The count of outer indices and of trial outer data** (real numbers). -/
theorem outer_real (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) : ∃ c : ℝ, 0 < c ∧ ∀ x : RedInput, x.Hyp B C →
    ∀ b ∈ extBranches (keyData x C) (params x),
      ((outerSetG x C b).card : ℝ) ≤ (2 : ℝ) ^ (c * ((x.Ngen : ℝ) / ell x.Ngen +
        Real.sqrt x.Ngen * x.lamR * Real.logb 2 ((x.Ngen : ℝ) + x.μ' + 2) + 1)) ∧
      ∀ S : List (Row (keyData x C)), RowHyp (P := params x) b S →
        ((admSetT x C b S).card : ℝ) ≤ (2 : ℝ) ^ (c * ((x.Ngen : ℝ) / ell x.Ngen +
          Real.sqrt x.Ngen * x.lamR * Real.logb 2 ((x.Ngen : ℝ) + 2) + 1)) := by
  obtain ⟨K0, KT, hcnt⟩ := outer_card_nat B C hB hC
  obtain ⟨A, hA⟩ := Enc8Final.basic_A B C hC
  obtain ⟨cM, hM⟩ := mTot_lin B C hC
  set cE : ℕ := 6 * A + 2 * C + 14
  set a1 : ℝ := 64 * (cE : ℝ) * cM
  set a2 : ℝ := 8 * (cE : ℝ)
  set a3 : ℝ := ((11 * (K0 + A + 7 + 112 * KB B C) : ℕ) : ℝ)
  set a4 : ℝ := ((1536 * (KT + 30) * (1 + 32 * KB B C) : ℕ) : ℝ)
  have h1a : 0 ≤ a1 := by positivity
  have h2a : 0 ≤ a2 := by positivity
  have h3a : 0 ≤ a3 := Nat.cast_nonneg _
  have h4a : 0 ≤ a4 := Nat.cast_nonneg _
  refine ⟨a1 + 3 * a2 + 6 * a3 + a4 + 1, by positivity, fun x hx b hb => ?_⟩
  obtain ⟨hmain, htr⟩ := hcnt x hx b hb
  have hwA := (hA x hx).2.2
  have hl1 : (1 : ℝ) ≤ ell x.Ngen := by exact_mod_cast Enc8Final.ell_pos' x.Ngen
  have hW : (0 : ℝ) ≤ (x.Ngen : ℝ) / ell x.Ngen := by positivity
  have hlam : (x.lamR : ℝ) = lam x.Ngen := rfl
  -- cast of a count of the form `2^E₁ · Z^E₃`
  have cast2 : ∀ (μ : ℕ) (E1 E3 : ℕ),
      (((2 ^ E1 * Zs B C x μ ^ E3 : ℕ)) : ℝ) =
        (2 : ℝ) ^ ((E1 : ℝ) + (LG x μ + (KB B C * lam x.Ngen ^ 3 : ℕ)) * (E3 : ℝ)) := by
    intro μ E1 E3
    rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), ← Zs_real, Real.rpow_natCast,
      Real.rpow_natCast]
    push_cast; ring
  set P : ℕ → ℝ := fun μ => Real.sqrt x.Ngen * lam x.Ngen * LG x μ with hPdef
  have hP : ∀ μ, 0 ≤ P μ := fun μ => by
    have := LG_ge_one (x := x) μ
    simp only [hPdef]; positivity
  refine ⟨?_, fun S hS => ?_⟩
  · -- the main count
    have hc := term_bc (K0 := K0) (KT := KT) (C := C) (B := B) hwA x.μ'
    have hnat : ((outerSetG x C b).card : ℝ) ≤ (2 : ℝ) ^ (((8 * EC x C * h0G x C : ℕ) : ℝ) +
        (((ES B C x K0 * (JG x * 11) : ℕ) : ℝ) +
          (LG x x.μ' + (KB B C * lam x.Ngen ^ 3 : ℕ)) * ((2 * (KT + 30) * CHn x : ℕ) : ℝ))) := by
      have := (Nat.cast_le (α := ℝ)).2 hmain
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast, ← cast2]
      push_cast at this ⊢; exact this
    refine hnat.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    -- term (a)
    have hBe : ((params x).Be : ℝ) = (ell x.Ngen : ℝ) ^ 2 := by
      show ((ell x.Ngen ^ 2 : ℕ) : ℝ) = _; push_cast; ring
    have hh0 : (h0G x C : ℝ) ≤ 8 * (mTot (keyData x C) (params x) : ℝ) / (ell x.Ngen : ℝ) ^ 2 + 1 := by
      have := Nat.cast_div_le (α := ℝ) (m := 8 * mTot (keyData x C) (params x) + (params x).Be)
        (n := (params x).Be)
      unfold h0G
      refine this.trans (le_of_eq ?_)
      have hl0 : (0 : ℝ) < (ell x.Ngen : ℝ) ^ 2 := by positivity
      push_cast; rw [hBe]; field_simp
    have hm : (mTot (keyData x C) (params x) : ℝ) ≤ cM * ((x.Ngen : ℝ) + 1) := by
      exact_mod_cast hM x hx
    have hE : (EC x C : ℝ) ≤ (cE : ℝ) * ell x.Ngen := by exact_mod_cast EC_le hx hC hwA
    have hF1 := FG1 (x := x) x.μ'
    have ta : ((8 * EC x C * h0G x C : ℕ) : ℝ) ≤ a1 * ((x.Ngen : ℝ) / ell x.Ngen + 1) +
        a2 * (P x.μ' + 2) := by
      push_cast
      have hE0 : (0 : ℝ) ≤ EC x C := Nat.cast_nonneg _
      have hh00 : (0 : ℝ) ≤ h0G x C := Nat.cast_nonneg _
      have hh0' : (h0G x C : ℝ) ≤ 8 * (cM * ((x.Ngen : ℝ) + 1)) / (ell x.Ngen : ℝ) ^ 2 + 1 := by
        refine hh0.trans ?_
        gcongr
      have hcE : (0 : ℝ) ≤ cE := Nat.cast_nonneg _
      calc 8 * (EC x C : ℝ) * h0G x C ≤ 8 * ((cE : ℝ) * ell x.Ngen) *
            (8 * (cM * ((x.Ngen : ℝ) + 1)) / (ell x.Ngen : ℝ) ^ 2 + 1) := by gcongr
        _ = a1 * ((x.Ngen : ℝ) / ell x.Ngen + 1 / ell x.Ngen) + a2 * ell x.Ngen := by
            simp only [a1, a2]; field_simp; ring
        _ ≤ a1 * ((x.Ngen : ℝ) / ell x.Ngen + 1) + a2 * (P x.μ' + 2) := by
            have : 1 / (ell x.Ngen : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hl1
            have hF : (ell x.Ngen : ℝ) ≤ P x.μ' + 2 := hF1
            gcongr
    have := final_arith hW (hP x.μ') h1a h2a h3a h4a ta hc.1 hc.2
    rw [hlam]
    have e : Real.logb 2 ((x.Ngen : ℝ) + x.μ' + 2) = LG x x.μ' := rfl
    rw [e]
    simp only [hPdef] at this
    linarith
  · -- the trial count
    have hc := term_bc (K0 := K0) (KT := KT) (C := C) (B := B) hwA 0
    have hnat : ((admSetT x C b S).card : ℝ) ≤ (2 : ℝ) ^ (((ES B C x K0 * (JG x * 11) : ℕ) : ℝ) +
          (LG x 0 + (KB B C * lam x.Ngen ^ 3 : ℕ)) * ((2 * (KT + 30) * CHn x : ℕ) : ℝ)) := by
      rw [← cast2]; exact_mod_cast htr S hS
    refine hnat.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have ta : (0 : ℝ) ≤ a1 * ((x.Ngen : ℝ) / ell x.Ngen + 1) + a2 * (P 0 + 2) := by
      have := hP 0; positivity
    have := final_arith hW (hP 0) h1a h2a h3a h4a ta hc.1 hc.2
    rw [hlam]
    have e : Real.logb 2 ((x.Ngen : ℝ) + 2) = LG x 0 := by simp [LG]
    rw [e]
    simp only [hPdef] at this
    linarith

end

end Enc8ParamsG

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8ParamsG.outer_real
