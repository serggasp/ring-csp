/-
Paper II, Appendix A, Part G, `enc:parameters`: the constant `c_tr = ctrG` is bounded (by
`enc:transcript`), and the orders of the numbers of `tab:enc-numbers-G` for every `μ'` (used with
`μ'` of the input and with `μ' = 0` for the trial systems).
-/
import PaperII.Proofs.Enc8ParamsG3
import PaperII.Proofs.Enc8TranscriptM
import PaperII.Proofs.Enc8RecId

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

/-- **`c_tr` is a constant**: `ctrG` meets the transcript bound and is at most a constant. -/
theorem ctrG_le (B C : ℕ) (hC : 1 ≤ C) : ∃ c : ℕ, ∀ x : RedInput, x.Hyp B C →
    ctrG x C ≤ c ∧ TrBound (keyData x C) (params x) (ctrG x C) := by
  obtain ⟨ctr, hctr⟩ := transcriptM.2 ((C + 2 : ℕ) : ℝ)
  refine ⟨ctr, fun x hx => ?_⟩
  have hK := Enc8RecId.keyData_good hx
  have hℓ : 1 ≤ ell x.Ngen := Enc8Final.ell_pos' x.Ngen
  have hD : ((keyData x C).D : ℝ) ≤ ((C + 2 : ℕ) : ℝ) * ell x.Ngen := by
    exact_mod_cast Batch7.Proofs.D_le (x := x) hC
  have hT : TrBound (keyData x C) (params x) ctr := hctr (keyData x C) (ell x.Ngen) x.Ngen hK hℓ hD
  have hmem : ctr ∈ {c | TrBound (keyData x C) (params x) c} := hT
  exact ⟨Nat.sInf_le hmem, Nat.sInf_mem ⟨ctr, hmem⟩⟩

/-- **The orders of the numbers** for every `μ` (part (iv) of `FinalSumM`, with `μ` free). -/
theorem orders_gen (B C : ℕ) (hC : 1 ≤ C) : ∃ c : ℝ, 0 < c ∧ ∀ (x : RedInput), x.Hyp B C →
    ∀ ctr μ : ℕ, ∀ b ∈ extBranches (keyData x C) (params x),
      let nm := nums (P := params x) ctr b μ
      let N := x.Ngen
      (nm.EG : ℝ) ≤ c * (ctr + 1) * (N * lam N ^ 2 + lam N * μ + 1) ∧
      (nm.KG : ℝ) ≤ c * (ctr + 1) * (N * lam N ^ 2 + lam N * μ + 1) ∧
      (nm.qmax : ℝ) ≤ c * (N * lam N + μ + 1) := by
  obtain ⟨A, hA⟩ := Enc8Final.basic_A B C hC
  refine ⟨2 ^ 20 * ((A : ℝ) + 1) ^ 2, by positivity, ?_⟩
  intro x hx ctr μ b hb nm N
  obtain ⟨hH, hM, hW⟩ := hA x hx
  set L := lam x.Ngen
  set Mt := Mtr (keyData x C) (params x)
  set lN := lamNu (keyData x C) (params x)
  set lgt := ⌈(nm.Ymax : ℝ) * Real.logb 2 (Real.exp 1 * ((Lmax (P := params x) b : ℝ) + nm.Ymax) /
    nm.Ymax)⌉₊ with hlgt
  have hks := Enc8Final.kstar_mul_clog hb
  have hkN := Enc8Final.kstar_le x
  have hhL := Enc8Final.h_le' x
  have hLi := Enc8Final.lam_le' x.Ngen
  have hL1 := Enc8Final.lam_pos x.Ngen
  have hlg : lgt ≤ nm.Ymax * (3 * L + 6) := Enc8Final.lgt_le hb ctr μ
  have hlN := Enc8Final.lamNu_le hW
  have eH : nm.H' = Hb (P := params x) b + μ := rfl
  have eR : nm.Rtr = 2 * (nm.H' + 4 * Mt + 4) := rfl
  have eQ : nm.Q' = nm.Rtr + Mt * lN := rfl
  have eY : nm.Ymax = nm.H' + nrw (P := params x) b + nm.Q' := rfl
  have eq : nm.qmax = (params x).kstar - 1 + nm.Ymax := rfl
  have eP : nm.Hpf = nm.H' + 2 * nm.Rtr + Mt * (lN + 3) + 2 * nm.Ymax + lgt +
      nm.qmax * (ctr * L + 1) := rfl
  have eM : nm.Mpf = 2 * 10 * ((params x).h + 1) * nm.qmax := rfl
  have eRp : nm.Rpf = 2 * (nm.Hpf + 4 * nm.Mpf + 4) := rfl
  have eE : nm.EG = nm.Q' + nm.Rpf + nm.qmax * ctr * L := rfl
  have eK : nm.KG = nm.Hpf + 2 * nm.Rtr + Mt * (2 * lN + 1) + 3 * nm.Rpf + 2 * nm.qmax * ctr * L +
      nm.Mpf := rfl
  have hnrw : nrw (P := params x) b ≤ 3 * (Hb (P := params x) b + 2) := by
    unfold nrw; split_ifs <;> omega
  have hq : nm.qmax ≤ (params x).kstar + nm.Ymax := by omega
  have eHb : Hb (P := params x) b = Hrec (keyData x C) (params x) +
      (params x).kstar * Nat.clog 2 (M0 (params x) b + 1) := rfl
  have hHb : Hb (P := params x) b ≤ A * ((x.Ngen + 1) * L) + 16 * x.Ngen := by omega
  exact Enc8Final.orders_arith (x.Ngen : ℝ) (L : ℝ) (μ : ℝ) (ctr : ℝ) (A : ℝ)
    (Hb (P := params x) b : ℝ)
    (Mt : ℝ) (lN : ℝ) ((params x).h : ℝ) ((params x).kstar : ℝ) (nm.H' : ℝ) (nm.Rtr : ℝ) (nm.Q' : ℝ)
    (nrw (P := params x) b : ℝ) (nm.Ymax : ℝ) (nm.qmax : ℝ) (lgt : ℝ) (nm.Hpf : ℝ) (nm.Mpf : ℝ)
    (nm.Rpf : ℝ) (nm.EG : ℝ) (nm.KG : ℝ) (by positivity) (by exact_mod_cast hL1) (by positivity)
    (by positivity) (by positivity) (by exact_mod_cast hLi) (by exact_mod_cast hHb)
    (by exact_mod_cast hM) (by positivity) (by exact_mod_cast hlN) (by positivity)
    (by exact_mod_cast hhL) (by positivity) (by exact_mod_cast hkN)
    (by rw [eH]; push_cast; ring) (by rw [eR]; push_cast; ring) (by rw [eQ]; push_cast; ring)
    (by exact_mod_cast hnrw) (by rw [eY]; push_cast; ring) (by exact_mod_cast hq) (by positivity)
    (by exact_mod_cast hlg) (by rw [eP]; push_cast; ring) (by rw [eM]; push_cast; ring)
    (by rw [eRp]; push_cast; ring) (by rw [eE]; push_cast; ring) (by rw [eK]; push_cast; ring)

variable {x : RedInput} {C : ℕ}

/-- The numbers below `E_G`, `K_G`, `q_max`. -/
lemma nums_le (ctr μ : ℕ) (b : ExtBranch (keyData x C)) :
    let nm := nums (P := params x) ctr b μ
    nm.Rtr ≤ nm.EG ∧ nm.Rpf ≤ nm.EG ∧ nm.Hpf ≤ nm.KG ∧ nm.Mpf ≤ nm.KG ∧ nm.Ymax ≤ nm.qmax ∧
      nm.Rtr ≤ nm.KG := by
  intro nm
  have eQ : nm.Q' = nm.Rtr + Mtr (keyData x C) (params x) * lamNu (keyData x C) (params x) := rfl
  have eE : nm.EG = nm.Q' + nm.Rpf + nm.qmax * ctr * (params x).lam := rfl
  have eK : nm.KG = nm.Hpf + 2 * nm.Rtr + Mtr (keyData x C) (params x) *
      (2 * lamNu (keyData x C) (params x) + 1) + 3 * nm.Rpf + 2 * nm.qmax * ctr * (params x).lam +
      nm.Mpf := rfl
  have eq : nm.qmax = (params x).kstar - 1 + nm.Ymax := rfl
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end Enc8ParamsG

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8ParamsG.ctrG_le
#print axioms PaperII.Batch8.G.Enc8ParamsG.orders_gen
