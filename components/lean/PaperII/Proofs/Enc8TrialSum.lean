/-
Paper II, Appendix A, Part G: proof of `enc:trial-sum` (`PaperII.Batch8.G.TrialSumM`).
-/
import PaperII.Proofs.Enc8TrialCount

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.Enc8Trial

open PaperII.Batch8.G Finset PaperII.Batch6 PaperII.Batch1

open Classical

variable {K : KeyData} {P : GParams} {ctr : ℕ} {b : ExtBranch K} {S : List (Row K)}

/-- The sum over the cases is the truncation of the sum of equality tests. -/
theorem tot_eq (hTr : TrBound K P ctr) (R : ℕ) (cases : Finset (ℤ × ℤ))
    (hc : ∀ τ ∈ terms (P := P) ctr b S R, τ.Valid b → τ.case ∈ cases) :
    ∑ σE ∈ cases, (σE.1 : ℚ) * (2 : ℚ) ^ (-σE.2) * (Ntr (P := P) b S R σE : ℚ) =
      Truncation.trunc (EqS P ctr b S) R := by
  have hN : ∀ σE, Ntr (P := P) b S R σE =
      (((terms (P := P) ctr b S R).filter fun τ : TrialTerm K P S => τ.Valid b).filter
        fun τ : TrialTerm K P S => τ.case = σE).card := by
    intro σE
    unfold Ntr
    rw [← Set.ncard_coe_finset]
    congr 1
    ext τ
    simp only [Set.mem_setOf_eq, coe_filter, cond_iff hTr, Finset.mem_filter]
    tauto
  simp_rw [hN]
  have h1 : ∀ σE ∈ cases, (σE.1 : ℚ) * (2 : ℚ) ^ (-σE.2) *
      ((((terms (P := P) ctr b S R).filter fun τ : TrialTerm K P S => τ.Valid b).filter
        fun τ : TrialTerm K P S => τ.case = σE).card : ℚ) =
      ∑ τ ∈ ((terms (P := P) ctr b S R).filter fun τ : TrialTerm K P S => τ.Valid b).filter
        (fun τ : TrialTerm K P S => τ.case = σE),
        (τ.case.1 : ℚ) * (2 : ℚ) ^ (-τ.case.2) := by
    intro σE _
    rw [Finset.sum_congr rfl fun τ hτ => by rw [(mem_filter.1 hτ).2], sum_const, nsmul_eq_mul,
      mul_comm]
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun τ => τ.case) (fun τ hτ =>
    hc τ (mem_filter.1 hτ).1 (mem_filter.1 hτ).2)]
  rw [Finset.sum_filter, terms, Finset.sum_biUnion (terms_disj ctr b S R hTr), trunc_EqS hTr R]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_image fun κ _ κ' _ h => mk_inj h]
  refine Finset.sum_congr rfl fun κ _ => ?_
  split_ifs
  · exact coef_case hTr hi κ
  · rfl

lemma prod_pm_one {ι : Type} (s : Finset ι) (f : ι → ℤ) (hf : ∀ x ∈ s, f x = 1 ∨ f x = -1) :
    ∏ x ∈ s, f x = 1 ∨ ∏ x ∈ s, f x = -1 := by
  refine Finset.prod_induction f (fun a => a = 1 ∨ a = -1) ?_ (Or.inl rfl) hf
  rintro a c (rfl | rfl) (rfl | rfl) <;> simp

lemma round_eq_of_near {x : ℚ} {N : ℤ} (h : |x - N| ≤ 1 / 16) : round x = N := by
  rw [round_eq, Int.floor_eq_iff]
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

lemma abs_cY {n : ℕ} (Y : Fin n → Finset (Ps K)) : |(cY Y : ℚ)| ≤ 2 ^ (∑ k, (Y k).card) := by
  unfold cY
  push_cast
  rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) (fun k _ => ?_)
  rw [parC_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_two]
  exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

lemma trialCount_le_nil : trialCount (P := P) b S ≤ trialCount (P := P) b [] := by
  unfold trialCount
  have e : (recs (P := P) b).filter (fun r => ∀ ς ∈ ([] : List (Row K)), Passes b r ς) =
      recs (P := P) b := by
    ext r; simp
  rw [e]
  exact Finset.sum_le_sum_of_subset (filter_subset _ _)

lemma norm1_EqS (hTr : TrBound K P ctr) :
    Truncation.norm1 (EqS P ctr b S) ≤ (idxs P ctr b S).card * 2 ^ (Hb (P := P) b + S.length) := by
  unfold Truncation.norm1 EqS
  rw [List.map_map, Finset.sum_map_toList]
  calc _ ≤ ∑ _i ∈ (idxs P ctr b S).filter (Real b), (2 : ℚ) ^ (Hb (P := P) b + S.length) := by
        refine Finset.sum_le_sum fun i hi => ?_
        show |(cY i.1.2.2 : ℚ)| ≤ _
        obtain ⟨-, -, -, -, hK2, -, -⟩ := (mem_idxs hTr).1 (mem_filter.1 hi).1
        exact (abs_cY _).trans (pow_le_pow_right₀ (by norm_num) hK2)
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact filter_subset _ _

lemma len_EqS (hK : K.Good) (hP : P.Pos) (hb : b ∈ extBranches K P) (hTr : TrBound K P ctr)
    (hS : RowHyp (P := P) b S) {q : ℕ} (hq : P.kstar + (Hb (P := P) b + S.length) ≤ q) :
    ∀ T ∈ EqS P ctr b S, T.tests.length ≤ 2 * 10 * (P.h + 1) * q := by
  intro T hT
  unfold EqS at hT
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hT
  rw [mem_toList, mem_filter] at hi
  show (tl b i).length ≤ _
  rw [len_tl, mul_comm _ q]
  exact (card_ι_le hK hP hb hTr hS hi.1).trans
    (Nat.mul_le_mul_right _ ((req_card_le hTr hi.1).trans hq))

end PaperII.Batch8.G.Enc8Trial

namespace PaperII.Batch8.G

open Finset Enc8Trial PaperII.Batch6 PaperII.Batch1

open Classical

/-- **enc:trial-sum** (`TrialSumM`). -/
theorem trialSumM : TrialSumM := by
  intro ctr K P hK hP hTr b hb S hS
  -- the numbers of `tab:enc-numbers-G` at `μ' = 0`
  set Hb0 := Hb (P := P) b with hHb0
  set Rtr := 2 * (Hb0 + 0 + 4 * Mtr K P + 4)
  set Q' := Rtr + Mtr K P * lamNu K P
  set Ym := Hb0 + 0 + nrw (P := P) b + Q'
  set qm := P.kstar - 1 + Ym
  set lgt := ⌈(Ym : ℝ) * Real.logb 2 (Real.exp 1 * ((Lmax (P := P) b : ℝ) + Ym) / Ym)⌉₊
  set Hpf := Hb0 + 0 + 2 * Rtr + Mtr K P * (lamNu K P + 3) + 2 * Ym + lgt + qm * (ctr * P.lam + 1)
  set Mpf := 2 * 10 * (P.h + 1) * qm
  set Rpf := 2 * (Hpf + 4 * Mpf + 4)
  have eY : (nums (P := P) ctr b 0).Ymax = Ym := rfl
  have eq' : (nums (P := P) ctr b 0).qmax = qm := rfl
  have eR : (nums (P := P) ctr b 0).Rpf = Rpf := rfl
  have eE : (nums (P := P) ctr b 0).EG = Q' + Rpf + qm * ctr * P.lam := rfl
  have eK : (nums (P := P) ctr b 0).KG = Hpf + 2 * Rtr + Mtr K P * (2 * lamNu K P + 1) + 3 * Rpf +
      2 * qm * ctr * P.lam + Mpf := rfl
  dsimp only
  rw [eY, eq', eR, eE, eK]
  have hSn : S.length ≤ nrw (P := P) b := hS.1
  have hk : 1 ≤ P.kstar := hP.2.2.1
  have hYt : Hb0 + S.length + 8 ≤ Ym := by omega
  have hq : P.kstar + (Hb0 + S.length) ≤ qm := by omega
  -- the cases of the valid trial terms
  have hcase : ∀ τ ∈ terms (P := P) ctr b S Rpf, τ.Valid b →
      τ.case ∈ ({1, -1} : Finset ℤ) ×ˢ Finset.Icc (-(Ym : ℤ)) (Q' + Rpf + qm * ctr * P.lam : ℕ) := by
    intro τ hτ _
    unfold terms at hτ
    obtain ⟨i, hi, hτ⟩ := mem_biUnion.1 hτ
    obtain ⟨κ, hκ, rfl⟩ := mem_image.1 hτ
    obtain ⟨-, -, -, -, hK2, -, -⟩ := (mem_idxs hTr).1 hi
    simp only [KS, mem_filter, Fintype.mem_piFinset] at hκ
    rw [case_mk hTr hi κ, mem_product, mem_Icc]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · have := prod_pm_one univ (fun k => (-1 : ℤ) ^ (i.1.2.2 k).card)
        (fun k _ => by rcases neg_one_pow_eq_or ℤ (i.1.2.2 k).card with h | h <;> simp [h])
      have h2 := prod_pm_one univ (fun y => sgnC (κ y)) (fun y _ => by unfold sgnC; split_ifs <;> simp)
      simp only [mem_insert, mem_singleton]
      rcases this with h | h <;> rcases h2 with h' | h' <;> rw [h, h'] <;> simp
    · have : ∑ k, (((i.1.2.2 k).card - 1 : ℕ) : ℤ) ≤ (Hb0 + S.length : ℕ) := by
        rw [← Nat.cast_sum]; exact_mod_cast le_trans (sum_le_sum fun k _ => Nat.sub_le _ _) hK2
      have h0 : (0 : ℤ) ≤ ((∑ y, PaperII.Batch7.PF.cexp (i.test y).2.2 (κ y) : ℕ) : ℤ) := by positivity
      have h9 : ((Hb0 + S.length : ℕ) : ℤ) ≤ (Ym : ℤ) := by exact_mod_cast (by omega : Hb0 + S.length ≤ Ym)
      linarith
    · have h1 : ∑ y, PaperII.Batch7.PF.cexp (i.test y).2.2 (κ y) ≤
          ∑ y, ((κ y).ρ + Codes.lamW (i.test y).2.2) :=
        sum_le_sum fun y _ => PaperII.Batch7.Proofs.cexp_le _ _
      rw [sum_add_distrib] at h1
      have h2 := sum_lam_le hTr hi
      have h3 := req_card_le hTr hi
      have h4 : i.req.card * (ctr * P.lam) ≤ qm * ctr * P.lam := by
        rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      have h5 : (0 : ℤ) ≤ ∑ k, (((i.1.2.2 k).card - 1 : ℕ) : ℤ) := by positivity
      have h6 : ∑ y, PaperII.Batch7.PF.cexp (i.test y).2.2 (κ y) ≤ Q' + Rpf + qm * ctr * P.lam :=
        calc _ ≤ _ := h1
          _ ≤ Rpf + qm * ctr * P.lam := add_le_add hκ.2 (h2.trans h4)
          _ ≤ _ := by rw [add_assoc]; exact Nat.le_add_left _ _
      have h7 : ((∑ y, PaperII.Batch7.PF.cexp (i.test y).2.2 (κ y) : ℕ) : ℤ) ≤
          ((Q' + Rpf + qm * ctr * P.lam : ℕ) : ℤ) := by exact_mod_cast h6
      linarith
  refine ⟨?_, ?_, ?_⟩
  · -- (i) the rounding identity
    have htot := tot_eq (P := P) (b := b) (S := S) hTr Rpf _ hcase
    rw [htot]
    obtain ⟨m, hm⟩ := trial_expand hK hP hTr hb hS
    have hv := value_EqS (S := S) hK hP hTr hb
    have hc := card_idxs_le hb hP hTr hS (Ym := Ym) (q := qm) (by omega) (by omega) hq
    have hc2 : (idxs P ctr b S).card ≤ 2 ^ (Hb0 + lgt + ctr * P.lam * qm) := by
      rw [pow_add, pow_add]; exact hc
    have hc' : ((idxs P ctr b S).card : ℚ) ≤ 2 ^ (Hb0 + lgt + ctr * P.lam * qm) := by
      exact_mod_cast hc2
    have hX : ctr * P.lam * qm ≤ qm * (ctr * P.lam + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hn : Truncation.norm1 (EqS P ctr b S) ≤ 2 ^ Hpf :=
      calc _ ≤ _ := norm1_EqS hTr
        _ ≤ (2 : ℚ) ^ (Hb0 + lgt + ctr * P.lam * qm) * 2 ^ (Hb0 + S.length) := by gcongr
        _ = 2 ^ (Hb0 + lgt + ctr * P.lam * qm + (Hb0 + S.length)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ Hpf := pow_le_pow_right₀ (by norm_num) (by omega)
    have hl : ∀ T ∈ EqS P ctr b S, T.tests.length ≤ Mpf := len_EqS hK hP hb hTr hS hq
    have hT : |Truncation.value (EqS P ctr b S) - Truncation.trunc (EqS P ctr b S) Rpf| ≤ 1 / 16 :=
      PaperII.Batch1.lemTruncation Hpf Mpf _ hn hl
    rw [← hv] at hT
    have hm' : (trialCount (P := P) b S : ℚ) = (T1 (P := P) ctr b S : ℚ) + 2 ^ (Hb0 + 1) * (m : ℚ) := by
      exact_mod_cast hm
    refine ⟨⟨-m, ?_⟩, ?_⟩
    · rw [hm', abs_sub_comm]
      convert hT using 2
      push_cast; ring
    · have hr : round (Truncation.trunc (EqS P ctr b S) Rpf) = T1 (P := P) ctr b S :=
        round_eq_of_near (by rw [abs_sub_comm]; exact hT)
      rw [hr]
      have e : T1 (P := P) ctr b S = (trialCount (P := P) b S : ℤ) + 2 ^ (Hb0 + 1) * (-m) := by
        rw [hm]; ring
      rw [e, Int.add_mul_emod_self_left]
      have hlt : trialCount (P := P) b S < 2 ^ (Hb0 + 1) :=
        (trialCount_le_nil.trans (Enc8Rows.trial_nil_le hb hP.2.1)).trans_lt
          (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)
  · intro τ hc hv
    have hτ := (cond_iff hTr τ).1 hc
    refine ⟨hcase τ hτ hv, ?_, ?_⟩
    · unfold terms at hτ
      obtain ⟨i, hi, hτ⟩ := mem_biUnion.1 hτ
      obtain ⟨κ, -, rfl⟩ := mem_image.1 hτ
      exact (req_card_le hTr hi).trans (by omega)
    · intro p h e he
      unfold terms at hτ
      obtain ⟨i, hi, hτ⟩ := mem_biUnion.1 hτ
      obtain ⟨κ, hκ, rfl⟩ := mem_image.1 hτ
      simp only [KS, mem_filter, Fintype.mem_piFinset] at hκ
      rw [tests_mk hTr hi κ h, List.mem_iff_getElem] at he
      obtain ⟨n, hn, rfl⟩ := he
      simp only [List.length_zip, List.length_ofFn, lt_min_iff] at hn
      simp only [List.getElem_zip, List.getElem_ofFn]
      have hm := hκ.1 ⟨⟨p, h⟩, ⟨n, hn.2⟩⟩
      have hw := (PaperII.Batch7.Proofs.mem_codeSet hm)
      exact (PaperII.Batch7.Proofs.bits_le _ (by omega) _ hm).2
  · -- (iii) the counts
    intro σE
    have h1 : Ntr (P := P) b S Rpf σE ≤ (terms (P := P) ctr b S Rpf).card := by
      unfold Ntr
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun τ hτ => (cond_iff hTr τ).1 hτ.1) (Finset.finite_toSet _)
    have h2 : (terms (P := P) ctr b S Rpf).card ≤ ∑ i ∈ idxs P ctr b S, (KS Rpf i).card :=
      card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le)
    have h3 : ∀ i ∈ idxs P ctr b S,
        (KS Rpf i).card ≤ 2 ^ (3 * Rpf + (2 * (qm * ctr * P.lam) + Mpf)) := by
      intro i hi
      refine (card_KS_le hK hP hb hTr Rpf hi).trans (Nat.pow_le_pow_right (by norm_num) ?_)
      have e : ∑ y : i.ι, (2 * Codes.lamW (i.test y).2.2 + 1) =
          2 * ∑ y : i.ι, Codes.lamW (i.test y).2.2 + Fintype.card i.ι := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, mul_one]
      have h4 := sum_lam_le hTr hi
      have h5 := card_ι_le hK hP hb hTr hS hi
      have h7 : i.req.card ≤ qm := (req_card_le hTr hi).trans hq
      have h8 : i.req.card * (ctr * P.lam) ≤ qm * ctr * P.lam := by
        rw [mul_assoc]; exact Nat.mul_le_mul_right _ h7
      have h9 : i.req.card * (2 * 10 * (P.h + 1)) ≤ Mpf := by
        show _ ≤ 2 * 10 * (P.h + 1) * qm
        rw [mul_comm (2 * 10 * (P.h + 1))]; exact Nat.mul_le_mul_right _ h7
      rw [e]; omega
    have hc := card_idxs_le hb hP hTr hS (Ym := Ym) (q := qm) (by omega) (by omega) hq
    have h10 : Ntr (P := P) b S Rpf σE ≤ 2 ^ (Hb0 + lgt + ctr * P.lam * qm) *
        2 ^ (3 * Rpf + (2 * (qm * ctr * P.lam) + Mpf)) := by
      refine h1.trans (h2.trans ((sum_le_sum h3).trans ?_))
      rw [sum_const, smul_eq_mul]
      refine Nat.mul_le_mul_right _ ?_
      rw [pow_add, pow_add]; exact hc
    refine h10.trans_lt ?_
    rw [← pow_add]
    have hX : ctr * P.lam * qm ≤ qm * (ctr * P.lam + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hE : 2 * qm * ctr * P.lam = 2 * (qm * ctr * P.lam) := by ring
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)

end PaperII.Batch8.G

#print axioms PaperII.Batch8.G.trialSumM
