/-
Paper II, Appendix A, Part G, `enc:parameters`: the number of constraints, and the reduction of
`G.EncParametersGM` to the bound on the number of message variables.
-/
import PaperII.Proofs.Enc8ParamsG12
import PaperII.Proofs.Enc7Arith

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PayloadG

open Classical

noncomputable section

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

lemma JG_le_N : JG x ≤ x.Ngen + 1 := by
  have h := JG_le (x := x)
  have hN0 : (0 : ℝ) ≤ x.Ngen := Nat.cast_nonneg _
  have h2 : (x.Ngen : ℝ) ^ ((1 : ℝ) / 4) ≤ x.Ngen := by
    rcases Nat.eq_zero_or_pos x.Ngen with h0 | h0
    · rw [h0]; norm_num
    · have h1 : (1 : ℝ) ≤ x.Ngen := by exact_mod_cast h0
      calc (x.Ngen : ℝ) ^ ((1 : ℝ) / 4) ≤ (x.Ngen : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = x.Ngen := Real.rpow_one _
  have : (JG x : ℝ) ≤ (x.Ngen : ℝ) + 1 := by linarith
  exact_mod_cast this

/-- The number of blocks: `J ≤ 9 (n₀ + μ + 1)^C`. -/
lemma JG_poly (hC : 1 ≤ C) (hx : x.Hyp B C) (μ : ℕ) :
    (JG x : ℝ) ≤ 9 * ((x.I0.n0 : ℝ) + μ + 1) ^ (C : ℝ) := by
  have hJ := JG_le_N (x := x)
  have hN : x.Ngen ≤ x.Nfix := by unfold RedInput.Ngen RedInput.Nfix; omega
  have hNf := Batch7.Proofs.Nfix_le x hx
  have h2 : x.I0.n0 ^ C ≤ (x.I0.n0 + μ + 1) ^ C := Nat.pow_le_pow_left (by omega) _
  have h3 : x.I0.n0 + 1 ≤ (x.I0.n0 + μ + 1) ^ C := by
    calc x.I0.n0 + 1 ≤ x.I0.n0 + μ + 1 := by omega
      _ = (x.I0.n0 + μ + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hC
  have h4 : JG x ≤ 9 * (x.I0.n0 + μ + 1) ^ C := by omega
  rw [Real.rpow_natCast]
  exact_mod_cast h4

lemma cons_len {nU : ℕ} (L : Loc.LocalSystem nU) (o : L.OuterData) : (L.inst o).cons.length = L.J := by
  unfold Loc.LocalSystem.inst; exact List.length_ofFn

lemma len_le {c : ℝ} (hC : 1 ≤ C) (hx : x.Hyp B C) (μ : ℕ) (h9 : 9 ≤ c) (hCc : (C : ℝ) ≤ c) :
    (JG x : ℝ) ≤ c * ((x.I0.n0 : ℝ) + μ + 1) ^ c := by
  have hJ := JG_poly hC hx μ
  have hb1 : (1 : ℝ) ≤ (x.I0.n0 : ℝ) + μ + 1 := by
    have : (0 : ℝ) ≤ (x.I0.n0 : ℝ) + μ := by positivity
    linarith
  have hp : ((x.I0.n0 : ℝ) + μ + 1) ^ (C : ℝ) ≤ ((x.I0.n0 : ℝ) + μ + 1) ^ c :=
    Real.rpow_le_rpow_of_exponent_le hb1 hCc
  have hp0 : (0 : ℝ) ≤ ((x.I0.n0 : ℝ) + μ + 1) ^ (C : ℝ) := by positivity
  have hq0 : (0 : ℝ) ≤ ((x.I0.n0 : ℝ) + μ + 1) ^ c := by positivity
  nlinarith

/-- **The bound on the message variables** of `enc:parameters` (main and trial instances), the
part of `G.EncParametersGM` not proved here. -/
def NXBoundG : Prop :=
  ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ x : RedInput, x.Hyp B C → NF.Defined x →
    ∀ b ∈ extBranches (keyData x C) (params x),
      (∀ o ∈ outerSetG x C b,
        ((Qo o).nX : ℝ) ≤ c * ((x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ' + 1)) ∧
      ∀ S : List (Row (keyData x C)), RowHyp (P := params x) b S → ∀ o ∈ admSetT x C b S,
        ((Qtr o).nX : ℝ) ≤ c * ((x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 + 1)

/-- **`enc:parameters` from the bound on the message variables.** -/
theorem encParametersGM_of_nX (hnX : NXBoundG) : EncParametersGM := by
  intro B C hB hC
  obtain ⟨c1, hc1, hX⟩ := hnX B C hB hC
  obtain ⟨c2, hc2, hS⟩ := scopes_G B C hB hC
  obtain ⟨c3, hc3, hO⟩ := outer_real B C hB hC
  set c : ℝ := max (max c1 c2) (max c3 (max 9 (C : ℝ))) with hc
  have e1 : c1 ≤ c := le_max_of_le_left (le_max_left _ _)
  have e2 : c2 ≤ c := le_max_of_le_left (le_max_right _ _)
  have e3 : c3 ≤ c := le_max_of_le_right (le_max_left _ _)
  have e4 : (9 : ℝ) ≤ c := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have e5 : (C : ℝ) ≤ c := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine ⟨c, by linarith, fun x hx hD => ?_⟩
  intro N lm scB b hb
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hlm0 : (0 : ℝ) ≤ lm := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ (ell x.Ngen : ℝ) := Nat.cast_nonneg _
  have hscB : c2 * (N + 1) ^ ((3 : ℝ) / 4) * (2 : ℝ) ^ (c2 * lm ^ 3) * ((ell x.Ngen : ℝ) + 1) ^ c2 ≤
      scB := scB_mono (by linarith) e2 hN0 hlm0 hl0
  obtain ⟨hXm, hXt⟩ := hX x hx hD b hb
  obtain ⟨hSm, hSt⟩ := hS x hx hD b hb
  obtain ⟨hOm, hOt⟩ := hO x hx b hb
  have hL1 : ∀ μ : ℕ, (0 : ℝ) ≤ Real.sqrt N * lm * Real.logb 2 (N + μ + 2) := fun μ => by
    have := LG_ge_one (x := x) μ
    simp only [LG] at this
    have : (0 : ℝ) ≤ Real.logb 2 (N + μ + 2) := by linarith
    positivity
  have hW : (0 : ℝ) ≤ N / ell x.Ngen := by positivity
  refine ⟨fun F σE o ho _ => ⟨rfl, ?_, ?_, ?_, ?_⟩, ?_, fun S hS' => ⟨fun σE o ho _ => ⟨rfl, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · exact (CountingProof.encCountingM _ (Lsys b (rowsOf (P := params x) b) o.1) o.2 (fun _ => 0)).2.2.1
  · have h := hXm o ho
    have hq : (0 : ℝ) ≤ N * lm ^ 2 + lm * x.μ' + 1 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right e1 hq)
  · intro cc hcc
    obtain ⟨g, rfl⟩ := List.mem_ofFn.1 hcc
    have hmem := Finset.mem_sigma.1 ho
    exact (hSm o.1 hmem.1 o.2 hmem.2 g).trans hscB
  · show (((Lsys b (rowsOf (P := params x) b) o.1).inst o.2).cons.length : ℝ) ≤ _
    rw [cons_len]
    exact len_le hC hx x.μ' e4 e5
  · refine hOm.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have := hL1 x.μ'
    exact mul_le_mul_of_nonneg_right e3 (by linarith)
  · exact (CountingProof.encCountingM _ (Ltr b S) o (fun _ => 0)).2.2.1
  · have h := hXt S hS' o ho
    have hq : (0 : ℝ) ≤ N * lm ^ 2 + 1 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right e1 hq)
  · intro cc hcc
    obtain ⟨g, rfl⟩ := List.mem_ofFn.1 hcc
    exact (hSt S hS' o ho g).trans hscB
  · show (((Ltr b S).inst o).cons.length : ℝ) ≤ _
    rw [cons_len]
    have := len_le hC hx 0 e4 e5
    have h' : (JG x : ℝ) ≤ c * ((x.I0.n0 : ℝ) + 1) ^ c := by simpa using this
    exact h'
  · refine (hOt S hS').trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have := hL1 0
    simp only [Nat.cast_zero, add_zero] at this
    exact mul_le_mul_of_nonneg_right e3 (by linarith)

end

end Enc8ParamsG

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8ParamsG.encParametersGM_of_nX
