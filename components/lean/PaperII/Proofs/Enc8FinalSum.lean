/-
Paper II, Appendix A, Part G: proof of `enc:final-sum` for every naming
(`PaperII.Batch8.G.FinalSumNuM`).
-/
import PaperII.Proofs.Enc8FinalSumCount
import PaperII.Proofs.Enc8Numbers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace PaperII.Batch8.G.Enc8Final

open PaperII.Batch8.G Finset PaperII.Batch6 PaperII.Batch1 Enc8Trial

open Classical

/-- With `N ≥ 1` the parameters are positive. -/
lemma params_pos {x : PaperII.Batch5.Enc.RedInput} (hN : 1 ≤ x.Ngen) : (params x).Pos := by
  have hℓ := Enc8Numbers.ell_ge hN
  refine ⟨?_, fun i => Enc8Retained.tStd_pos i, ?_, ?_⟩
  · show 1 ≤ ell x.Ngen ^ 2
    exact Nat.one_le_pow _ _ (by omega)
  · show 1 ≤ (x.Ngen + ell x.Ngen - 1) / ell x.Ngen
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  · show 1 ≤ ell x.Ngen ^ 2
    exact Nat.one_le_pow _ _ (by omega)

lemma round_eq_of_near8 {q : ℚ} {N : ℤ} (h : |q - N| ≤ 1 / 8) : round q = N := by
  rw [round_eq, Int.floor_eq_iff]
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- **The rounding identity for a naming** (core of `FinalSumNuM`). -/
theorem finalSum_core {x : PaperII.Batch5.Enc.RedInput} {B C : ℕ} (hH : x.Hyp B C)
    (hN : 1 ≤ x.Ngen) {ctr : ℕ} (hTr : TrBound (keyData x C) (params x) ctr)
    {b : ExtBranch (keyData x C)} (hb : b ∈ extBranches (keyData x C) (params x))
    (ν : NamingG x C b) (hν : ∀ r ∈ recs (P := params x) b, IsNamingG x C b r (ν r))
    (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ) (hA : ∀ φ, A φ < 2 ^ x.μ') :
    let nm := nums (P := params x) ctr b x.μ'
    let cases : Finset (ℤ × ℤ) := ({1, -1} : Finset ℤ) ×ˢ Icc (-(nm.Ymax : ℤ)) nm.EG
    let tot : ℚ := ∑ σE ∈ cases, (σE.1 : ℚ) * (2 : ℚ) ^ (-σE.2) * (NfinNu b ν nm F A σE : ℚ)
    ((∃ m : ℤ, |tot - (Ssum x C b F A + 2 ^ (nm.H' + 1) * m)| ≤ 1 / 8) ∧
      ((round tot % 2 ^ (nm.H' + 1) : ℤ) : ℚ) = Ssum x C b F A) ∧
    ∀ σE, NfinNu b ν nm F A σE < 2 ^ nm.KG := by
  intro nm cases tot
  have hP := params_pos hN
  refine ⟨?_, fun σE => NfinNu_lt hH hP hb hTr ν F hA σE⟩
  have hc : ∀ τ ∈ termsF b ctr nm F, τ.case ∈ cases := fun τ hτ => case_memF hTr F hτ
  have htot : tot = Truncation.trunc (E2 b ν F A ctr nm) nm.Rpf := by
    show ∑ σE ∈ cases, (σE.1 : ℚ) * (2 : ℚ) ^ (-σE.2) * (NfinNu b ν nm F A σE : ℚ) = _
    rw [tot_eqF ν hTr nm F A cases hc, trunc_E2_eq hH ν F A hTr nm]
  have h1 : |Truncation.value (E2 b ν F A ctr nm) - Truncation.trunc (E2 b ν F A ctr nm) nm.Rpf| ≤
      1 / 16 :=
    PaperII.Batch1.lemTruncation nm.Hpf nm.Mpf _ (norm1_E2 hH hP hb hA ν F hTr)
      (len_E2 hH hP hb A ν F hTr)
  have h2 : |Truncation.value (E1 b ν F A) - Truncation.trunc (E1 b ν F A) nm.Rtr| ≤ 1 / 16 :=
    PaperII.Batch1.lemTruncation nm.H' (Mtr (keyData x C) (params x)) _
      (norm1_E1 hH hb hA ν F) (len_E1 ν F A)
  obtain ⟨z, hz⟩ := trunc_E1_eq hH hP hb ν F A hTr x.μ'
  rw [value_E1_eq hH hP hb ν hν F A] at h2
  obtain ⟨n, hn, hnle⟩ := Ssum_range hH hb hA F
  have hnear : |tot - (Ssum x C b F A + 2 ^ (nm.H' + 1) * (-z : ℤ))| ≤ 1 / 8 := by
    rw [htot]
    have hz' : Truncation.trunc (E1 b ν F A) nm.Rtr =
        Truncation.value (E2 b ν F A ctr nm) + 2 ^ (nm.H' + 1) * z := hz
    rw [abs_le] at h1 h2 ⊢
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨⟨-z, hnear⟩, ?_⟩
  have hr : round tot = (n : ℤ) + 2 ^ (nm.H' + 1) * (-z) := by
    apply round_eq_of_near8
    rw [hn] at hnear
    push_cast at hnear ⊢
    exact hnear
  rw [hr, Int.add_mul_emod_self_left, hn]
  have hlt : n < 2 ^ (nm.H' + 1) :=
    hnle.trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
  push_cast; rfl

end PaperII.Batch8.G.Enc8Final

namespace PaperII.Batch8.G

/-- **enc:final-sum for every naming** (`FinalSumNuM`). -/
theorem finalSumNuM : FinalSumNuM := by
  intro x B C hH _ hN ctr hTr b hb ν hν F A hA
  exact Enc8Final.finalSum_core hH hN hTr hb ν hν F A hA

end PaperII.Batch8.G

#print axioms PaperII.Batch8.G.finalSumNuM
