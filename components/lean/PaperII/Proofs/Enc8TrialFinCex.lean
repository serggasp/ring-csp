/-
Paper II, Appendix A, Part G: a counterexample to `PaperII.Batch8.G.FinalSumM` as stated.

The input `x0` has no variables, no constraints, `U = ∅` and `μ' = 1`. Then `N = n0 + r = 0`,
`ℓ(0) = λ(0) = 1` and `k_* = ⌈N/ℓ⌉ = 0`, so no final term has `|𝓜| < k_*`: every `N_{σ,E}(A)` is
`0` and the rounding identity of `FinalSumM` (i) forces `S_{𝔟,F}(A) = 0` for every `𝔟` and `F`.
But `Z_A(𝓘_0) = 1` for `A ≡ 1`, and by `enc:record-identity` (`recordIdentityM`) `Z_A(𝓘_0)` is
the sum over `𝔟` of the summands of the `S_{𝔟,F}(A)` (weighted by `2^F`), which are nonnegative
(here `ϖ(𝔣) = 1`, as `𝓘_1` has no further constraints). The constant `c_tr` comes from
`enc:transcript` (`transcriptM`), so the hypothesis `TrBound` holds.
-/
import PaperII.Proofs.Enc8TrialSum
import PaperII.Proofs.Enc8RecIdMain
import PaperII.Proofs.Enc8Naming

namespace PaperII.Batch8.G.Enc8TrialCex

open PaperII.Batch8.G Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

/-- The empty input with `μ' = 1`. -/
def x0 : RedInput := ⟨⟨0, Fin.elim0, Fin.elim0, [], []⟩, ∅, 1⟩

lemma hyp0 : x0.Hyp 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun v => absurd v.2 (Nat.not_lt_zero _), fun c hc => ?_⟩
    cases hc
  · simp [x0, OrderInst.encLen, OrderInst.m0]
  · intro c hc; cases hc
  · intro u _; exact absurd u.2 (Nat.not_lt_zero _)

lemma def0 : NF.Defined x0 := by
  intro c hc
  cases hc

lemma ZA0 : x0.ZA (fun _ => 1) = 1 := by
  unfold RedInput.ZA
  let a0 : Fin x0.I0.n0 → ℤ := fun v => absurd v.2 (Nat.not_lt_zero _)
  have hmem : a0 ∈ x0.I0.assignments := by
    simp only [OrderInst.assignments, Fintype.mem_piFinset]
    intro v; exact absurd v.2 (Nat.not_lt_zero _)
  rw [Finset.sum_eq_single_of_mem a0 hmem (fun a _ ha => absurd (funext fun v =>
    absurd v.2 (Nat.not_lt_zero _)) ha)]
  simp [OrderInst.weight, x0]

lemma kstar0 : (params x0).kstar = 0 := by
  show (x0.Ngen + ell x0.Ngen - 1) / ell x0.Ngen = 0
  have h1 : x0.Ngen = 0 := rfl
  have h2 : ell 0 = 1 := by
    unfold ell; rw [Nat.clog_of_two_le (by norm_num) (by norm_num)]; simp
  rw [h1, h2]

lemma further0 : (NF.I1 x0).further.length = 0 := by
  simp [NF.I1, NF.eqList, NF.twinList, x0]

lemma varpi0 (b : ExtBranch (keyData x0 1)) (r : ORec (keyData x0 1) (params x0))
    (𝔣 : (copyData x0 1 b r).Fields) : varpiG x0 1 b r 𝔣 = 1 := by
  unfold varpiG
  exact Finset.prod_eq_one fun c _ => absurd (lt_of_lt_of_eq c.2 further0) (Nat.not_lt_zero _)

lemma Nfin0 (ctr : ℕ) (b : ExtBranch (keyData x0 1)) (F : ℕ) (A : (Fin x0.U.card → Bool) → ℕ)
    (σE : ℤ × ℤ) : Nfin b (nums (P := params x0) ctr b x0.μ') F A σE = 0 := by
  unfold Nfin
  have : {τ : FinalTerm x0 1 b | τ.Cond (nums (P := params x0) ctr b x0.μ') F ∧ τ.Valid ∧
      τ.case = σE} = ∅ := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have := h.1.2.2.2.2.2.2.1
    rw [kstar0] at this
    exact Nat.not_lt_zero _ this
  rw [this, finsum_mem_empty]

/-- The form of `FinalSumM` before 2026-12-30, without `1 ≤ N` (the paper assumes `k_* ≥ 1`). -/
def FinalSumMOld : Prop :=
  (∀ (x : RedInput) (B C : ℕ), x.Hyp B C → NF.Defined x → ∀ ctr : ℕ,
    TrBound (keyData x C) (params x) ctr →
    ∀ b ∈ extBranches (keyData x C) (params x), ∀ (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ),
      (∀ φ, A φ < 2 ^ x.μ') →
      let nm := nums (P := params x) ctr b x.μ'
      let cases : Finset (ℤ × ℤ) := ({1, -1} : Finset ℤ) ×ˢ Icc (-(nm.Ymax : ℤ)) nm.EG
      let tot : ℚ := ∑ σE ∈ cases, (σE.1 : ℚ) * (2 : ℚ) ^ (-σE.2) * (Nfin b nm F A σE : ℚ)
      let H := nm.H'
      ((∃ m : ℤ, |tot - (Ssum x C b F A + 2 ^ (H + 1) * m)| ≤ 1 / 8) ∧
        ((round tot % 2 ^ (H + 1) : ℤ) : ℚ) = Ssum x C b F A) ∧
      (∀ τ : FinalTerm x C b, τ.Cond nm F → τ.Valid →
        τ.case ∈ cases ∧ τ.Req.card ≤ nm.qmax ∧
        (∑ e ∈ (univ.filter fun e => e ∉ τ.T).attach,
          if h : e.1 ∉ τ.T then (τ.tc e.1 h).bits (wNu (keyData x C) (params x)) else 0) ≤
          2 * nm.Rtr + Mtr (keyData x C) (params x) * (3 * lamNu (keyData x C) (params x) + 1) ∧
        (∑ p ∈ τ.Req.attach, ((τ.tests p.1 p.2).map fun e => e.2.bits e.1.2.2).sum) ≤
          2 * nm.Rpf + 3 * nm.qmax * ctr * (params x).lam + nm.Mpf ∧
        (∀ e (h : e ∉ τ.T), (τ.tc e h).bits (wNu (keyData x C) (params x)) ≤
          6 * wNu (keyData x C) (params x)) ∧
        ∀ p h, ∀ e ∈ τ.tests p h, e.2.bits e.1.2.2 ≤ 6 * e.1.2.2) ∧
      ∀ σE, Nfin b nm F A σE < 2 ^ nm.KG) ∧
  ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ (x : RedInput), x.Hyp B C → NF.Defined x →
    ∀ ctr : ℕ, TrBound (keyData x C) (params x) ctr → ∀ b ∈ extBranches (keyData x C) (params x),
      let nm := nums (P := params x) ctr b x.μ'
      let N := x.Ngen
      (nm.EG : ℝ) ≤ c * (ctr + 1) * (N * lam N ^ 2 + lam N * x.μ' + 1) ∧
      (nm.KG : ℝ) ≤ c * (ctr + 1) * (N * lam N ^ 2 + lam N * x.μ' + 1) ∧
      (nm.qmax : ℝ) ≤ c * (N * lam N + x.μ' + 1) ∧
      (wNu (keyData x C) (params x) : ℝ) ≤ c * ell N

/-- The form of `FinalSumNuM` before 2026-12-30, without `1 ≤ N`. -/
def FinalSumNuMOld : Prop :=
  ∀ (x : RedInput) (B C : ℕ), x.Hyp B C → NF.Defined x → ∀ ctr : ℕ,
    TrBound (keyData x C) (params x) ctr →
    ∀ b ∈ extBranches (keyData x C) (params x), ∀ ν : NamingG x C b,
      (∀ r ∈ recs (P := params x) b, IsNamingG x C b r (ν r)) →
      ∀ (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ), (∀ φ, A φ < 2 ^ x.μ') →
        let nm := nums (P := params x) ctr b x.μ'
        let cases : Finset (ℤ × ℤ) := ({1, -1} : Finset ℤ) ×ˢ Icc (-(nm.Ymax : ℤ)) nm.EG
        let tot : ℚ := ∑ σE ∈ cases, (σE.1 : ℚ) * (2 : ℚ) ^ (-σE.2) * (NfinNu b ν nm F A σE : ℚ)
        ((∃ m : ℤ, |tot - (Ssum x C b F A + 2 ^ (nm.H' + 1) * m)| ≤ 1 / 8) ∧
          ((round tot % 2 ^ (nm.H' + 1) : ℤ) : ℚ) = Ssum x C b F A) ∧
        ∀ σE, NfinNu b ν nm F A σE < 2 ^ nm.KG

/-- **The old form of `FinalSumM` is false**: the counterexample `x0`. -/
theorem not_finalSumM : ¬ FinalSumMOld := by
  intro h
  obtain ⟨ctr, hctr⟩ := Enc8Transcript.transcriptM.2 ((keyData x0 1).D : ℝ)
  have hK := Enc8RecId.keyData_good (C := 1) hyp0
  have hTr : TrBound (keyData x0 1) (params x0) ctr := fun t obs bits hr =>
    hctr (keyData x0 1) (ell x0.Ngen) x0.Ngen hK (Enc8RecId.one_le_ell' _)
      (by have : (1 : ℝ) ≤ ell x0.Ngen := by exact_mod_cast Enc8RecId.one_le_ell' _
          nlinarith [(Nat.cast_nonneg (keyData x0 1).D : (0 : ℝ) ≤ _)]) t obs bits hr
  let A : (Fin x0.U.card → Bool) → ℕ := fun _ => 1
  have hA : ∀ φ, A φ < 2 ^ x0.μ' := fun _ => by show 1 < 2 ^ 1; norm_num
  -- every `S_{𝔟,F}(A)` vanishes
  have hS : ∀ b ∈ extBranches (keyData x0 1) (params x0), ∀ F, Ssum x0 1 b F A = 0 := by
    intro b hb F
    have h1 := h.1 x0 1 1 hyp0 def0 ctr hTr b hb F A hA
    dsimp only at h1
    replace h1 := h1.1.2
    simp only [Nfin0, Nat.cast_zero, mul_zero, sum_const_zero, round_zero, Int.zero_emod,
      Int.cast_zero] at h1
    exact h1.symm
  have hR := Enc8RecId.recordIdentityM x0 1 1 hyp0 def0 A
  rw [ZA0] at hR
  have h0 : ∀ b ∈ extBranches (keyData x0 1) (params x0),
      ∑ r ∈ (recs (P := params x0) b).filter (fun r => zcount b r = 0),
        ∑ 𝔣 ∈ (univ : Finset (copyData x0 1 b r).Fields).filter (fun 𝔣 => 𝔣.Allowed ∧ 𝔣.Dir),
          ∑ T ∈ CopyData.STC (copyData x0 1 b r),
            (if T = CopyData.Tstar 𝔣 then 1 else 0) * (if CopyData.PinCons 𝔣 T then 1 else 0) *
              (2 : ℚ) ^ CopyData.Fcount 𝔣 T * varpiG x0 1 b r 𝔣 * (A (aUG x0 1 b r 𝔣) : ℚ) = 0 := by
    intro b hb
    refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun 𝔣 h𝔣 =>
      Finset.sum_eq_zero fun T hT => ?_
    have hz := hS b hb (CopyData.Fcount 𝔣 T)
    unfold Ssum at hz
    have hnn : ∀ (F : ℕ) (r : ORec (keyData x0 1) (params x0)) (𝔣 : (copyData x0 1 b r).Fields) T,
        (0 : ℚ) ≤ (if T = CopyData.Tstar 𝔣 then 1 else 0) * (if CopyData.PinCons 𝔣 T then 1 else 0) *
          (if CopyData.Fcount 𝔣 T = F then 1 else 0) *
          varpiG x0 1 b r 𝔣 * (A (aUG x0 1 b r 𝔣) : ℚ) := by
      intro F r 𝔣 T
      rw [varpi0]
      positivity
    have e1 := (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ => sum_nonneg fun f' _ =>
      sum_nonneg fun T' _ => hnn _ r' f' T')).1 hz r hr
    have e2 := (Finset.sum_eq_zero_iff_of_nonneg (fun f' _ =>
      sum_nonneg fun T' _ => hnn _ r f' T')).1 e1 𝔣 h𝔣
    have e3 := (Finset.sum_eq_zero_iff_of_nonneg (fun T' _ => hnn _ r 𝔣 T')).1 e2 T hT
    rw [if_pos rfl] at e3
    calc _ = (2 : ℚ) ^ CopyData.Fcount 𝔣 T * ((if T = CopyData.Tstar 𝔣 then 1 else 0) *
          (if CopyData.PinCons 𝔣 T then 1 else 0) * 1 * varpiG x0 1 b r 𝔣 *
          (A (aUG x0 1 b r 𝔣) : ℚ)) := by ring
      _ = 0 := by rw [e3, mul_zero]
  rw [Finset.sum_eq_zero h0] at hR
  exact one_ne_zero hR

lemma NfinNu0 (ctr : ℕ) (b : ExtBranch (keyData x0 1)) (ν : NamingG x0 1 b) (F : ℕ)
    (A : (Fin x0.U.card → Bool) → ℕ) (σE : ℤ × ℤ) :
    NfinNu b ν (nums (P := params x0) ctr b x0.μ') F A σE = 0 := by
  unfold NfinNu
  have : {τ : FinalTerm x0 1 b | τ.Cond (nums (P := params x0) ctr b x0.μ') F ∧ τ.ValidNu ν ∧
      τ.case = σE} = ∅ := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have := h.1.2.2.2.2.2.2.1
    rw [kstar0] at this
    exact Nat.not_lt_zero _ this
  rw [this, finsum_mem_empty]

/-- **The old form of `FinalSumNuM` is false**: the same counterexample `x0`, with the naming `nuPot`. -/
theorem not_finalSumNuM : ¬ FinalSumNuMOld := by
  intro h
  obtain ⟨ctr, hctr⟩ := Enc8Transcript.transcriptM.2 ((keyData x0 1).D : ℝ)
  have hK := Enc8RecId.keyData_good (C := 1) hyp0
  have hTr : TrBound (keyData x0 1) (params x0) ctr := fun t obs bits hr =>
    hctr (keyData x0 1) (ell x0.Ngen) x0.Ngen hK (Enc8RecId.one_le_ell' _)
      (by have : (1 : ℝ) ≤ ell x0.Ngen := by exact_mod_cast Enc8RecId.one_le_ell' _
          nlinarith [(Nat.cast_nonneg (keyData x0 1).D : (0 : ℝ) ≤ _)]) t obs bits hr
  let A : (Fin x0.U.card → Bool) → ℕ := fun _ => 1
  have hA : ∀ φ, A φ < 2 ^ x0.μ' := fun _ => by show 1 < 2 ^ 1; norm_num
  have hS : ∀ b ∈ extBranches (keyData x0 1) (params x0), ∀ F, Ssum x0 1 b F A = 0 := by
    intro b hb F
    have h1 := h x0 1 1 hyp0 def0 ctr hTr b hb (nuPot x0 1 b)
      (fun r hr => Enc8Naming.namingPotM x0 1 1 hyp0 def0 b hb r hr) F A hA
    dsimp only at h1
    replace h1 := h1.1.2
    simp only [NfinNu0, Nat.cast_zero, mul_zero, sum_const_zero, round_zero, Int.zero_emod,
      Int.cast_zero] at h1
    exact h1.symm
  have hR := Enc8RecId.recordIdentityM x0 1 1 hyp0 def0 A
  rw [ZA0] at hR
  have h0 : ∀ b ∈ extBranches (keyData x0 1) (params x0),
      ∑ r ∈ (recs (P := params x0) b).filter (fun r => zcount b r = 0),
        ∑ 𝔣 ∈ (univ : Finset (copyData x0 1 b r).Fields).filter (fun 𝔣 => 𝔣.Allowed ∧ 𝔣.Dir),
          ∑ T ∈ CopyData.STC (copyData x0 1 b r),
            (if T = CopyData.Tstar 𝔣 then 1 else 0) * (if CopyData.PinCons 𝔣 T then 1 else 0) *
              (2 : ℚ) ^ CopyData.Fcount 𝔣 T * varpiG x0 1 b r 𝔣 * (A (aUG x0 1 b r 𝔣) : ℚ) = 0 := by
    intro b hb
    refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun 𝔣 h𝔣 =>
      Finset.sum_eq_zero fun T hT => ?_
    have hz := hS b hb (CopyData.Fcount 𝔣 T)
    unfold Ssum at hz
    have hnn : ∀ (F : ℕ) (r : ORec (keyData x0 1) (params x0)) (𝔣 : (copyData x0 1 b r).Fields) T,
        (0 : ℚ) ≤ (if T = CopyData.Tstar 𝔣 then 1 else 0) * (if CopyData.PinCons 𝔣 T then 1 else 0) *
          (if CopyData.Fcount 𝔣 T = F then 1 else 0) *
          varpiG x0 1 b r 𝔣 * (A (aUG x0 1 b r 𝔣) : ℚ) := by
      intro F r 𝔣 T
      rw [varpi0]
      positivity
    have e1 := (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ => sum_nonneg fun f' _ =>
      sum_nonneg fun T' _ => hnn _ r' f' T')).1 hz r hr
    have e2 := (Finset.sum_eq_zero_iff_of_nonneg (fun f' _ =>
      sum_nonneg fun T' _ => hnn _ r f' T')).1 e1 𝔣 h𝔣
    have e3 := (Finset.sum_eq_zero_iff_of_nonneg (fun T' _ => hnn _ r 𝔣 T')).1 e2 T hT
    rw [if_pos rfl] at e3
    calc _ = (2 : ℚ) ^ CopyData.Fcount 𝔣 T * ((if T = CopyData.Tstar 𝔣 then 1 else 0) *
          (if CopyData.PinCons 𝔣 T then 1 else 0) * 1 * varpiG x0 1 b r 𝔣 *
          (A (aUG x0 1 b r 𝔣) : ℚ)) := by ring
      _ = 0 := by rw [e3, mul_zero]
  rw [Finset.sum_eq_zero h0] at hR
  exact one_ne_zero hR


end PaperII.Batch8.G.Enc8TrialCex

#print axioms PaperII.Batch8.G.Enc8TrialCex.not_finalSumM
#print axioms PaperII.Batch8.G.Enc8TrialCex.not_finalSumNuM
