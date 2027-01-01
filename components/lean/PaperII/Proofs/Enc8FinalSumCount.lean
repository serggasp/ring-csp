/-
Paper II, Appendix A, Part G, `enc:final-sum` (support): the counts. The norms of the sums `E1`
and `E2` and the numbers of their tests (the hypotheses of the two truncations), the range of
`S_{𝔟,F}(A)`, and the number of final terms.
-/
import PaperII.Proofs.Enc8FinalSumMatch

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace PaperII.Batch8.G.Enc8Final

open PaperII.Batch8.G Finset PaperII.Batch6 PaperII.Batch1 Enc8Trial

open Classical

/-! ### Generic counts -/

/-- The number of tuples of tree codes with a cap. -/
lemma card_KTG {G : CopyData} (w : ℕ) (hw : 1 ≤ w) (T : Finset (Fin G.M1)) (R : ℕ) :
    (KTG w T R).card ≤ 2 ^ (3 * R + Fintype.card {e // e ∉ T} * (2 * Codes.lamW w + 1)) := by
  set N := Fintype.card {e // e ∉ T}
  let E : Fin N → Truncation.EqTest := fun _ => ⟨w, hw, fun _ => false, fun _ => false⟩
  have h := (PaperII.Batch6.TruncCodesProof.encTruncCodesM.2 N E R).2.1
  have hcs := code_sum_gen (M := ℕ) (gTG T) (fun _ => w) R (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hcs
  have hKT : (KTG w T R).card = ((Fintype.piFinset fun _ : {e // e ∉ T} => codesAll w).filter
      (fun κ' => ∑ y, (κ' y).ρ ≤ R)).card := rfl
  rw [hKT, ← hcs]
  refine h.trans (le_of_eq ?_)
  simp [E, N]

lemma card_fieldsG (G : CopyData) :
    Fintype.card G.Fields = (2 * G.D) ^ G.nI * (G.D + 1) ^ (2 * G.n) := by
  rw [Fintype.ofEquiv_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_option]
  ring

lemma card_STC_le (G : CopyData) : (CopyData.STC G).card ≤ 3 ^ G.nV := by
  refine (card_le_univ _).trans ?_
  rw [Fintype.card_finset, Fintype.card_fin, CopyData.M1_eq, CopyData.nV_eq]
  have h1 : 2 ^ (3 * G.nI) ≤ 3 ^ (2 * G.nI) := by
    rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have h2 : 2 ^ (G.n - 1) ≤ 3 ^ G.n :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)).trans (Nat.pow_le_pow_left (by norm_num) _)
  calc 2 ^ (3 * G.nI + (G.n - 1)) = 2 ^ (3 * G.nI) * 2 ^ (G.n - 1) := pow_add _ _ _
    _ ≤ 3 ^ (2 * G.nI) * 3 ^ G.n := Nat.mul_le_mul h1 h2
    _ = 3 ^ (G.n + 2 * G.nI) := by rw [← pow_add]; ring_nf


/-! ### The outer data -/

section Outer

variable {x : PaperII.Batch5.Enc.RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

lemma nI_le {r : ORec (keyData x C) (params x)} (hr : r ∈ recs (P := params x) b) :
    (copyData x C b r).nI ≤ mRet (keyData x C) (params x) + (keyData x C).r' := by
  have h := Enc8LocalityParts.nV_le x C hr
  rw [CopyData.nV_eq] at h
  unfold Vmax at h
  have : (copyData x C b r).n = (keyData x C).n := rfl
  omega

lemma card_FS_le {r : ORec (keyData x C) (params x)} (hr : r ∈ recs (P := params x) b) :
    (FS (b := b) r).card ≤ (2 * (keyData x C).D) ^ (mRet (keyData x C) (params x) + (keyData x C).r') *
      ((keyData x C).D + 1) ^ (2 * (keyData x C).n) := by
  refine (card_le_univ _).trans ?_
  rw [card_fieldsG]
  have hD := D_posG x C
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by show 1 ≤ 2 * (keyData x C).D; omega)
    (nI_le hr))

lemma card_STC_le' {r : ORec (keyData x C) (params x)} (hr : r ∈ recs (P := params x) b) :
    (CopyData.STC (copyData x C b r)).card ≤ 3 ^ Vmax (keyData x C) (params x) :=
  (card_STC_le _).trans (Nat.pow_le_pow_right (by norm_num) (Enc8LocalityParts.nV_le x C hr))

variable (b) in
lemma card_Mk_le : (Mk b).card ≤ 2 ^ ((params x).kstar * Nat.clog 2 (M0 (params x) b + 1)) := by
  have hsub : Mk b ⊆ (G0 (params x) b).powerset.filter fun L => L.card ≤ (params x).kstar := by
    intro M hM
    simp only [Mk, mem_filter] at hM ⊢
    exact ⟨hM.1, hM.2.le⟩
  exact ((card_le_card hsub).trans (Enc8RecCount.card_small_subsets _ _)).trans
    (Enc8RecCount.pow_le_two_pow_clog _ _)

lemma recs_fields_le (hb : b ∈ extBranches (keyData x C) (params x)) :
    ∑ r ∈ recs (P := params x) b, (FS (b := b) r).card ≤ 2 ^ Hrec (keyData x C) (params x) := by
  have h := Enc8RecCount.recs_bound hb (fun i => Enc8Retained.tStd_pos i)
  have h3 : 1 ≤ 3 ^ Vmax (keyData x C) (params x) := Nat.one_le_pow _ _ (by norm_num)
  refine le_trans ?_ (le_trans (Nat.le_mul_of_pos_right _ h3) h)
  refine (sum_le_sum fun r hr => card_FS_le hr).trans (le_of_eq ?_)
  rw [sum_const, smul_eq_mul]; ring

lemma outer_le (hb : b ∈ extBranches (keyData x C) (params x)) :
    ∑ r ∈ recs (P := params x) b,
      (FS (b := b) r).card * (CopyData.STC (copyData x C b r)).card * (Mk b).card ≤
      2 ^ Hb (P := params x) b := by
  have h := Enc8RecCount.recs_bound hb (fun i => Enc8Retained.tStd_pos i)
  calc _ ≤ ∑ _r ∈ recs (P := params x) b,
        (2 * (keyData x C).D) ^ (mRet (keyData x C) (params x) + (keyData x C).r') *
          ((keyData x C).D + 1) ^ (2 * (keyData x C).n) * 3 ^ Vmax (keyData x C) (params x) *
          2 ^ ((params x).kstar * Nat.clog 2 (M0 (params x) b + 1)) :=
        sum_le_sum fun r hr => Nat.mul_le_mul (Nat.mul_le_mul (card_FS_le hr) (card_STC_le' hr))
          (card_Mk_le b)
    _ = (recs (P := params x) b).card *
          (2 * (keyData x C).D) ^ (mRet (keyData x C) (params x) + (keyData x C).r') *
          ((keyData x C).D + 1) ^ (2 * (keyData x C).n) * 3 ^ Vmax (keyData x C) (params x) *
          2 ^ ((params x).kstar * Nat.clog 2 (M0 (params x) b + 1)) := by
        rw [sum_const, smul_eq_mul]; ring
    _ ≤ 2 ^ Hrec (keyData x C) (params x) *
          2 ^ ((params x).kstar * Nat.clog 2 (M0 (params x) b + 1)) := Nat.mul_le_mul_right _ h
    _ = _ := by rw [Hb, pow_add]

end Outer

/-! ### Absolute values of coefficients -/

section Abs

variable {x : PaperII.Batch5.Enc.RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

lemma abs_ite01 (p : Prop) [Decidable p] : |(if p then (1 : ℚ) else 0)| ≤ 1 := by
  split_ifs <;> simp

lemma abs_ttF {B : ℕ} (hH : x.Hyp B C) {μ' : ℕ} {A : (Fin x.U.card → Bool) → ℕ}
    (hA : ∀ φ, A φ < 2 ^ μ') (F : ℕ) (r : ORec (keyData x C) (params x))
    (f : (copyData x C b r).Fields) (T : Finset (Fin (copyData x C b r).M1)) :
    |ttF F A r f T| ≤ 2 ^ μ' := by
  unfold ttF
  have hA' : ((A (aUG x C b r f) : ℕ) : ℚ) ≤ 2 ^ μ' := by exact_mod_cast (hA _).le
  have h0 : (0 : ℚ) ≤ (A (aUG x C b r f) : ℚ) := Nat.cast_nonneg _
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h0]
  have hv : |varpiG x C b r f| ≤ 1 := by
    rcases varpiG01 hH b r f with h | h <;> rw [h] <;> simp
  have e1 := abs_ite01 (CopyData.PinCons f T)
  have e2 := abs_ite01 (CopyData.Fcount f T = F)
  calc _ ≤ 1 * 1 * 1 * (2 : ℚ) ^ μ' := by gcongr
    _ = _ := by ring

lemma abs_rowInd (r : ORec (keyData x C) (params x)) : |rowInd b r| ≤ 1 := by
  unfold rowInd; split_ifs <;> simp

lemma abs_zM (r : ORec (keyData x C) (params x)) (M : Finset (Ps (keyData x C))) :
    |zM b r M| ≤ 1 := by
  rw [zM_eq]; split_ifs <;> simp

lemma abs_c1 {B : ℕ} (hH : x.Hyp B C) {μ' : ℕ} {A : (Fin x.U.card → Bool) → ℕ}
    (hA : ∀ φ, A φ < 2 ^ μ') (F : ℕ) (r : ORec (keyData x C) (params x))
    (f : (copyData x C b r).Fields) (T : Finset (Fin (copyData x C b r).M1))
    (M : Finset (Ps (keyData x C))) : |c1 F A r f T M| ≤ 2 ^ μ' := by
  unfold c1
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have := abs_rowInd (b := b) r
  have := abs_zM (b := b) r M
  calc _ ≤ 1 * 1 * (2 : ℚ) ^ μ' := by gcongr; exact abs_ttF hH hA F r f T
    _ = _ := by ring

lemma abs_coef_le (w : ℕ) (κ : Codes.Code) : |κ.coef w| ≤ 1 := by
  rw [PaperII.Batch7.Proofs.coef_eq, abs_mul, abs_pow]
  have : |(if κ.plus then (1 : ℚ) else -1)| = 1 := by split_ifs <;> simp
  rw [this, one_mul, abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2)]
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma abs_ctcG {G : CopyData} {w : ℕ}
    (ν : G.Fields → Finset (Fin G.M1) → Fin G.M1 → Fin G.nV → Fin w → Bool)
    (f : G.Fields) (T : Finset (Fin G.M1)) (tc : {e // e ∉ T} → Codes.Code) :
    |ctcG ν f T tc| ≤ 1 := by
  unfold ctcG
  rw [abs_mul, Finset.abs_prod]
  have h1 : ∏ e, |(tc e).coef w| ≤ 1 :=
    Finset.prod_le_one₀ (fun e _ => abs_nonneg _) (fun e _ => abs_coef_le w (tc e))
  have h2 := abs_ite01 (TreeOKG ν f T tc)
  calc _ ≤ (1 : ℚ) * 1 := by gcongr
    _ = 1 := one_mul 1

end Abs

/-! ### The sum `E1` -/

section E1

variable {x : PaperII.Batch5.Enc.RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

theorem norm1_E1 {B : ℕ} (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    {μ' : ℕ} {A : (Fin x.U.card → Bool) → ℕ} (hA : ∀ φ, A φ < 2 ^ μ') (ν : NamingG x C b)
    (F : ℕ) : Truncation.norm1 (E1 b ν F A) ≤ 2 ^ (Hb (P := params x) b + μ') := by
  unfold E1
  simp only [norm1_fs, norm1_single]
  have hO : ((∑ r ∈ recs (P := params x) b,
      (FS (b := b) r).card * (CopyData.STC (copyData x C b r)).card * (Mk b).card : ℕ) : ℚ) ≤
      2 ^ Hb (P := params x) b := by exact_mod_cast outer_le hb
  calc _ ≤ ∑ r ∈ recs (P := params x) b, ∑ f ∈ FS (b := b) r,
        ∑ T ∈ CopyData.STC (copyData x C b r), ∑ M ∈ Mk b, (2 : ℚ) ^ μ' :=
        sum_le_sum fun r _ => sum_le_sum fun f _ => sum_le_sum fun T _ => sum_le_sum fun M _ =>
          abs_c1 hH hA F r f T M
    _ = ((∑ r ∈ recs (P := params x) b,
          (FS (b := b) r).card * (CopyData.STC (copyData x C b r)).card * (Mk b).card : ℕ) : ℚ) *
          2 ^ μ' := by
        simp only [sum_const, nsmul_eq_mul]; push_cast; rw [sum_mul]
        refine sum_congr rfl fun r _ => ?_; ring
    _ ≤ 2 ^ Hb (P := params x) b * 2 ^ μ' := by gcongr
    _ = _ := (pow_add _ _ _).symm

theorem len_E1 (ν : NamingG x C b) (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ) :
    ∀ T ∈ E1 b ν F A, T.tests.length ≤ Mtr (keyData x C) (params x) := by
  intro t ht
  unfold E1 at ht
  obtain ⟨r, hr, ht⟩ := mem_fs ht
  obtain ⟨f, -, ht⟩ := mem_fs ht
  obtain ⟨T, -, ht⟩ := mem_fs ht
  obtain ⟨M, -, ht⟩ := mem_fs ht
  rw [List.mem_singleton] at ht
  subst ht
  show (ttl ν r f T).length ≤ _
  rw [ttl, len_ttlG]
  exact (Fintype.card_subtype_le _).trans ((by simp : Fintype.card (Fin _) = _).le.trans
    (Enc8LocalityParts.M1_le x C hr))

end E1

/-! ### The range of `S_{𝔟,F}(A)` -/

section SsumRange

variable {x : PaperII.Batch5.Enc.RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

theorem Ssum_range {B : ℕ} (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    {μ' : ℕ} {A : (Fin x.U.card → Bool) → ℕ} (hA : ∀ φ, A φ < 2 ^ μ') (F : ℕ) :
    ∃ n : ℕ, Ssum x C b F A = n ∧ n ≤ 2 ^ (Hb (P := params x) b + μ') := by
  classical
  let g : (r : ORec (keyData x C) (params x)) → (copyData x C b r).Fields →
      Finset (Fin (copyData x C b r).M1) → ℕ := fun r f T =>
    if T = CopyData.Tstar f ∧ CopyData.PinCons f T ∧ CopyData.Fcount f T = F ∧
      varpiG x C b r f = 1 then A (aUG x C b r f) else 0
  refine ⟨∑ r ∈ (recs (P := params x) b).filter (fun r => zcount b r = 0),
    ∑ f ∈ FS (b := b) r, ∑ T ∈ CopyData.STC (copyData x C b r), g r f T, ?_, ?_⟩
  · unfold Ssum
    push_cast
    refine sum_congr rfl fun r _ => sum_congr rfl fun f _ => sum_congr rfl fun T _ => ?_
    simp only [g]
    by_cases h1 : T = CopyData.Tstar f
    · subst h1
      rcases varpiG01 hH b r f with h | h <;> rw [h] <;>
        by_cases h2 : CopyData.PinCons f (CopyData.Tstar f) <;>
        by_cases h3 : CopyData.Fcount f (CopyData.Tstar f) = F <;> simp [h2, h3]
    · simp [h1]
  · have hT : ∀ r (f : (copyData x C b r).Fields),
        ∑ T ∈ CopyData.STC (copyData x C b r), g r f T ≤ 2 ^ μ' := by
      intro r f
      calc _ ≤ ∑ T ∈ CopyData.STC (copyData x C b r),
            (if T = CopyData.Tstar f then 2 ^ μ' else 0) := by
            refine sum_le_sum fun T _ => ?_
            simp only [g]
            split_ifs with h1 h2
            · exact (hA _).le
            · exact absurd h1.1 h2
            · exact Nat.zero_le _
            · exact le_rfl
        _ ≤ 2 ^ μ' := by rw [sum_ite_eq']; split_ifs <;> simp
    calc _ ≤ ∑ r ∈ (recs (P := params x) b).filter (fun r => zcount b r = 0),
          ∑ f ∈ FS (b := b) r, 2 ^ μ' := sum_le_sum fun r _ => sum_le_sum fun f _ => hT r f
      _ ≤ ∑ r ∈ recs (P := params x) b, ∑ f ∈ FS (b := b) r, 2 ^ μ' :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = (∑ r ∈ recs (P := params x) b, (FS (b := b) r).card) * 2 ^ μ' := by
          simp only [sum_const, smul_eq_mul]; rw [sum_mul]
      _ ≤ 2 ^ Hrec (keyData x C) (params x) * 2 ^ μ' := Nat.mul_le_mul_right _ (recs_fields_le hb)
      _ ≤ 2 ^ Hb (P := params x) b * 2 ^ μ' :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by unfold Hb; omega))
      _ = _ := (pow_add _ _ _).symm

end SsumRange

/-! ### Generic counts of inner indices -/

section Inner

variable {K : KeyData} {P : GParams} {ctr : ℕ} {b : ExtBranch K} {S : List (Row K)}

lemma req_card_leF {n Ym : ℕ} {i : Idx K P n} (hM : i.1.2.1.card < P.kstar)
    (hY : ∑ k, (i.1.2.2 k).card ≤ Ym) : i.req.card ≤ P.kstar - 1 + Ym := by
  unfold Idx.req reqOf
  calc (i.1.2.1 ∪ univ.biUnion i.1.2.2).card ≤ i.1.2.1.card + (univ.biUnion i.1.2.2).card :=
        card_union_le _ _
    _ ≤ i.1.2.1.card + ∑ k, (i.1.2.2 k).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ _ := by omega

lemma card_idxsF_le {Ym : ℕ} (r : ORec K P) {M : Finset (Ps K)} (hM : M.card < P.kstar) :
    (idxsF P ctr b S Ym r M).card ≤ (YselF S Ym).card * 2 ^ (ctr * P.lam * (P.kstar - 1 + Ym)) := by
  unfold idxsF
  rw [card_sigma]
  have h1 : ∀ y ∈ ({r} ×ˢ {M} ×ˢ YselF S Ym : Finset (ORec K P × Finset (Ps K) ×
      (Fin S.length → Finset (Ps K)))),
      (TR ctr b S y.1 y.2.1 y.2.2).card ≤ 2 ^ (ctr * P.lam * (P.kstar - 1 + Ym)) := by
    intro y hy
    simp only [mem_product, mem_singleton, YselF, mem_filter] at hy
    refine (card_TR_le _ _ _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ ?_))
    obtain ⟨-, h2, -, h3⟩ := hy
    unfold reqOf
    calc (y.2.1 ∪ univ.biUnion y.2.2).card ≤ y.2.1.card + (univ.biUnion y.2.2).card :=
          card_union_le _ _
      _ ≤ y.2.1.card + ∑ k, (y.2.2 k).card := Nat.add_le_add_left card_biUnion_le _
      _ ≤ _ := by rw [h2]; omega
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [sum_const, smul_eq_mul, card_product, card_product, card_singleton, card_singleton,
    one_mul, one_mul]

lemma card_YselF_le {Lm Ym : ℕ} (hL : ∑ k, (S.get k).card ≤ Lm) (hYm : 1 ≤ Ym) :
    (YselF S Ym).card ≤
      2 ^ ⌈(Ym : ℝ) * Real.logb 2 (Real.exp 1 * ((Lm : ℝ) + Ym) / Ym)⌉₊ :=
  (card_sel_le _ _).trans (choose_le_logterm hL le_rfl hYm)

lemma sum_rows_leF (hK : K.Good) (hP : P.Pos) (hb : b ∈ extBranches K P) :
    ∑ k, ((rowsOf (P := P) b).get k).card ≤ Lmax (P := P) b := by
  obtain ⟨hlen, -, -, hdc, -⟩ := Enc8Rows.rows_exact K P hK hP b hb
  calc ∑ k, ((rowsOf (P := P) b).get k).card ≤ ∑ _k : Fin (rowsOf (P := P) b).length, dc (P := P) b :=
        sum_le_sum fun k _ => hdc _ (List.get_mem _ k)
    _ = (rowsOf (P := P) b).length * dc (P := P) b := by simp
    _ = Lmax (P := P) b := by rw [hlen]; rfl

lemma card_KS_leF (hK : K.Good) (hP : P.Pos) (hb : b ∈ extBranches K P) (hD : 1 ≤ K.D)
    (hTr : TrBound K P ctr) (R : ℕ) {n q : ℕ} {i : Idx K P n} (hi : Gd b i)
    (hr : i.1.1 ∈ recs (P := P) b) (hsub : i.req ⊆ G0 P b) (hq : i.req.card ≤ q) :
    (KS R i).card ≤ 2 ^ (3 * R + 2 * q * ctr * P.lam + 2 * 10 * (P.h + 1) * q) := by
  refine (card_KS_leG hD R hi).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have e : ∑ y : i.ι, (2 * Codes.lamW (i.test y).2.2 + 1) =
      2 * ∑ y : i.ι, Codes.lamW (i.test y).2.2 + Fintype.card i.ι := by
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, mul_one]
  have h4 := sum_lam_leG hTr hi
  have h5 := card_ι_leG hK hP hb hi hr hsub
  have h8 : i.req.card * (ctr * P.lam) ≤ q * ctr * P.lam := by
    rw [mul_assoc]; exact Nat.mul_le_mul_right _ hq
  have h9 : i.req.card * (2 * 10 * (P.h + 1)) ≤ 2 * 10 * (P.h + 1) * q := by
    rw [mul_comm (2 * 10 * (P.h + 1))]; exact Nat.mul_le_mul_right _ hq
  have hE : 2 * q * ctr * P.lam = 2 * (q * ctr * P.lam) := by ring
  rw [e, hE]; omega

end Inner

/-! ### The sum `E2` -/

section E2

variable {x : PaperII.Batch5.Enc.RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

lemma card_KT_le {r : ORec (keyData x C) (params x)} (hr : r ∈ recs (P := params x) b)
    (T : Finset (Fin (copyData x C b r).M1)) (R : ℕ) :
    (KT r T R).card ≤ 2 ^ (3 * R + Mtr (keyData x C) (params x) *
      (2 * lamNu (keyData x C) (params x) + 1)) := by
  refine (card_KTG _ (wNu_pos x C) T R).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have h : Fintype.card {e // e ∉ T} ≤ Mtr (keyData x C) (params x) :=
    (Fintype.card_subtype_le _).trans ((by simp : Fintype.card (Fin _) = _).le.trans
      (Enc8LocalityParts.M1_le x C hr))
  have := Nat.mul_le_mul_right (2 * lamNu (keyData x C) (params x) + 1) h
  show _ + _ * (2 * Codes.lamW (wNu (keyData x C) (params x)) + 1) ≤ _
  exact Nat.add_le_add_left this _

lemma abs_c2 {B : ℕ} (hH : x.Hyp B C) {μ' Ym : ℕ} {A : (Fin x.U.card → Bool) → ℕ}
    (hA : ∀ φ, A φ < 2 ^ μ') (ν : NamingG x C b) (F : ℕ) (r : ORec (keyData x C) (params x))
    (f : (copyData x C b r).Fields) (T : Finset (Fin (copyData x C b r).M1))
    (M : Finset (Ps (keyData x C))) (tc : {e // e ∉ T} → Codes.Code)
    (i : Idx (keyData x C) (params x) (rowsOf (P := params x) b).length)
    (hY : ∑ k, (i.1.2.2 k).card ≤ Ym) :
    |c2 ν F A r f T M tc i| ≤ 2 ^ μ' * 2 ^ Ym := by
  unfold c2
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have h1 := abs_ttF hH hA F r f T
  have h2 : |ctc ν r f T tc| ≤ 1 := abs_ctcG _ _ _ _
  have h3 : |(cY i.1.2.2 : ℚ)| ≤ 2 ^ Ym :=
    (abs_cY _).trans (pow_le_pow_right₀ (by norm_num) hY)
  calc _ ≤ (2 : ℚ) ^ μ' * 1 * 2 ^ Ym := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem norm1_E2 {B : ℕ} (hH : x.Hyp B C) (hP : (params x).Pos)
    (hb : b ∈ extBranches (keyData x C) (params x)) {ctr μ' : ℕ}
    {A : (Fin x.U.card → Bool) → ℕ} (hA : ∀ φ, A φ < 2 ^ μ') (ν : NamingG x C b) (F : ℕ)
    (hTr : TrBound (keyData x C) (params x) ctr) :
    let nm := nums (P := params x) ctr b μ'
    Truncation.norm1 (E2 b ν F A ctr nm) ≤ 2 ^ nm.Hpf := by
  intro nm
  have hK := Enc8RecId.keyData_good hH
  set lgt := ⌈(nm.Ymax : ℝ) * Real.logb 2 (Real.exp 1 * ((Lmax (P := params x) b : ℝ) + nm.Ymax) /
    nm.Ymax)⌉₊ with hlgt
  set Mt := Mtr (keyData x C) (params x)
  set lN := lamNu (keyData x C) (params x)
  set lm := (params x).lam
  have eH : nm.H' = Hb (P := params x) b + μ' := rfl
  have eR : nm.Rtr = 2 * (nm.H' + 4 * Mt + 4) := rfl
  have eY : nm.Ymax = nm.H' + nrw (P := params x) b + (nm.Rtr + Mt * lN) := rfl
  have eq : nm.qmax = (params x).kstar - 1 + nm.Ymax := rfl
  have eP : nm.Hpf = nm.H' + 2 * nm.Rtr + Mt * (lN + 3) + 2 * nm.Ymax + lgt +
      nm.qmax * (ctr * lm + 1) := rfl
  have hY1 : 1 ≤ nm.Ymax := by omega
  set Bq : ℕ := 2 ^ (3 * nm.Rtr + Mt * (2 * lN + 1)) * (2 ^ lgt * 2 ^ (ctr * lm * nm.qmax))
  have hin : ∀ r ∈ recs (P := params x) b, ∀ f ∈ FS (b := b) r, ∀ T ∈ CopyData.STC (copyData x C b r),
      ∀ M ∈ Mk b, (∑ tc ∈ KT r T nm.Rtr, ∑ i ∈ (idxsF (params x) ctr b (rowsOf (P := params x) b)
        nm.Ymax r M).filter (Real b), |c2 ν F A r f T M tc i|) ≤ (Bq : ℚ) * (2 ^ μ' * 2 ^ nm.Ymax) := by
    intro r hr f _ T _ M hM
    simp only [Mk, mem_filter] at hM
    have hc : ((KT r T nm.Rtr).card * (idxsF (params x) ctr b (rowsOf (P := params x) b)
        nm.Ymax r M).card : ℕ) ≤ Bq := by
      refine Nat.mul_le_mul (card_KT_le hr T _) ?_
      refine (card_idxsF_le r hM.2).trans (Nat.mul_le_mul ?_ le_rfl)
      exact card_YselF_le (sum_rows_leF hK hP hb) hY1
    have hc' : (((KT r T nm.Rtr).card * (idxsF (params x) ctr b (rowsOf (P := params x) b)
        nm.Ymax r M).card : ℕ) : ℚ) ≤ Bq := by exact_mod_cast hc
    calc _ ≤ ∑ tc ∈ KT r T nm.Rtr, ∑ i ∈ (idxsF (params x) ctr b (rowsOf (P := params x) b)
          nm.Ymax r M), (2 : ℚ) ^ μ' * 2 ^ nm.Ymax := by
          refine sum_le_sum fun tc _ => ?_
          refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => abs_nonneg _)).trans (sum_le_sum fun i hi => ?_)
          obtain ⟨-, -, -, hY, -⟩ := (mem_idxsF hTr).1 hi
          exact abs_c2 hH hA ν F r f T M tc i hY
      _ = (((KT r T nm.Rtr).card * (idxsF (params x) ctr b (rowsOf (P := params x) b)
          nm.Ymax r M).card : ℕ) : ℚ) * (2 ^ μ' * 2 ^ nm.Ymax) := by
          simp only [sum_const, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := by gcongr
  unfold E2
  simp only [norm1_fs, norm1_single]
  have hO : ((∑ r ∈ recs (P := params x) b,
      (FS (b := b) r).card * (CopyData.STC (copyData x C b r)).card * (Mk b).card : ℕ) : ℚ) ≤
      2 ^ Hb (P := params x) b := by exact_mod_cast outer_le hb
  calc _ ≤ ∑ r ∈ recs (P := params x) b, ∑ f ∈ FS (b := b) r,
        ∑ T ∈ CopyData.STC (copyData x C b r), ∑ M ∈ Mk b, (Bq : ℚ) * (2 ^ μ' * 2 ^ nm.Ymax) :=
        sum_le_sum fun r hr => sum_le_sum fun f hf => sum_le_sum fun T hT => sum_le_sum fun M hM =>
          hin r hr f hf T hT M hM
    _ = ((∑ r ∈ recs (P := params x) b,
          (FS (b := b) r).card * (CopyData.STC (copyData x C b r)).card * (Mk b).card : ℕ) : ℚ) *
          ((Bq : ℚ) * (2 ^ μ' * 2 ^ nm.Ymax)) := by
        simp only [sum_const, nsmul_eq_mul]; push_cast; rw [sum_mul]
        refine sum_congr rfl fun r _ => ?_; ring
    _ ≤ 2 ^ Hb (P := params x) b * ((Bq : ℚ) * (2 ^ μ' * 2 ^ nm.Ymax)) := by gcongr
    _ = 2 ^ (Hb (P := params x) b + (3 * nm.Rtr + Mt * (2 * lN + 1)) + (lgt + ctr * lm * nm.qmax) +
          μ' + nm.Ymax) := by
        simp only [Bq]; push_cast; simp only [pow_add]; ring
    _ ≤ 2 ^ nm.Hpf := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        have a1 : Mt * (2 * lN + 1) = 2 * (Mt * lN) + Mt := by ring
        have a2 : Mt * (lN + 3) = Mt * lN + 3 * Mt := by ring
        have a3 : nm.qmax * (ctr * lm + 1) = ctr * lm * nm.qmax + nm.qmax := by ring
        rw [eP, a1, a2, a3]
        omega

theorem len_E2 {B : ℕ} (hH : x.Hyp B C) (hP : (params x).Pos)
    (hb : b ∈ extBranches (keyData x C) (params x)) {ctr μ' : ℕ}
    (A : (Fin x.U.card → Bool) → ℕ) (ν : NamingG x C b) (F : ℕ)
    (hTr : TrBound (keyData x C) (params x) ctr) :
    let nm := nums (P := params x) ctr b μ'
    ∀ T ∈ E2 b ν F A ctr nm, T.tests.length ≤ nm.Mpf := by
  intro nm t ht
  have hK := Enc8RecId.keyData_good hH
  unfold E2 at ht
  obtain ⟨r, hr, ht⟩ := mem_fs ht
  obtain ⟨f, -, ht⟩ := mem_fs ht
  obtain ⟨T, -, ht⟩ := mem_fs ht
  obtain ⟨M, hM, ht⟩ := mem_fs ht
  obtain ⟨tc, -, ht⟩ := mem_fs ht
  obtain ⟨i, hi, ht⟩ := mem_fs ht
  rw [List.mem_singleton] at ht
  subst ht
  show (Enc8Trial.tl b i).length ≤ _
  rw [len_tl]
  simp only [Mk, mem_filter, mem_powerset] at hM
  obtain ⟨hir, hiM, hYs, hY, hG, -⟩ := (mem_idxsF hTr).1 (mem_filter.1 hi).1
  have hq : i.req.card ≤ nm.qmax := req_card_leF (by rw [hiM]; exact hM.2) hY
  have hsub : i.req ⊆ G0 (params x) b := by
    intro p hp
    unfold Idx.req reqOf at hp
    rcases mem_union.1 hp with hp | hp
    · rw [hiM] at hp; exact hM.1 hp
    · obtain ⟨k, -, hk⟩ := mem_biUnion.1 hp
      exact rows_sub hP.2.2.1 b _ (List.get_mem _ k) (hYs k hk)
  refine (card_ι_leG hK hP hb hG (hir ▸ hr) hsub).trans ?_
  show _ ≤ 2 * 10 * ((params x).h + 1) * nm.qmax
  rw [mul_comm (2 * 10 * ((params x).h + 1))]
  exact Nat.mul_le_mul_right _ hq

end E2

/-! ### The final terms -/

section Terms

variable {x : PaperII.Batch5.Enc.RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

lemma mem_termsF {ctr : ℕ} {nm : Nums} {F : ℕ} {τ : FinalTerm x C b}
    (h : τ ∈ termsF b ctr nm F) :
    ∃ r ∈ recs (P := params x) b, ∃ f ∈ FS (b := b) r, ∃ T : Finset (Fin (copyData x C b r).M1),
      (T ∈ CopyData.STC (copyData x C b r) ∧ CopyData.PinCons f T ∧ CopyData.Fcount f T = F) ∧
      ∃ M ∈ Mk b, ∃ tc ∈ KT r T nm.Rtr,
        ∃ i ∈ idxsF (params x) ctr b (rowsOf (P := params x) b) nm.Ymax r M,
          ∃ κ ∈ KS nm.Rpf i, mkF r f T tc i κ = τ := by
  unfold termsF at h
  simp only [mem_biUnion, mem_image, mem_filter] at h
  exact h

lemma prod_pm_oneF {ι : Type} (s : Finset ι) (f : ι → ℤ) (hf : ∀ x ∈ s, f x = 1 ∨ f x = -1) :
    ∏ x ∈ s, f x = 1 ∨ ∏ x ∈ s, f x = -1 := by
  refine Finset.prod_induction f (fun a => a = 1 ∨ a = -1) ?_ (Or.inl rfl) hf
  rintro a c (rfl | rfl) (rfl | rfl) <;> simp

set_option maxHeartbeats 1000000 in
theorem case_memF {ctr μ' : ℕ} (hTr : TrBound (keyData x C) (params x) ctr) (F : ℕ)
    {τ : FinalTerm x C b} :
    let nm := nums (P := params x) ctr b μ'
    τ ∈ termsF b ctr nm F →
    τ.case ∈ ({1, -1} : Finset ℤ) ×ˢ Icc (-(nm.Ymax : ℤ)) nm.EG := by
  intro nm h
  obtain ⟨r, hr, f, -, T, -, M, hM, tc, htc, i, hi, κ, hκ, rfl⟩ := mem_termsF h
  obtain ⟨hir, hiM, -, hY, hG, -⟩ := (mem_idxsF hTr).1 hi
  simp only [Mk, mem_filter, mem_powerset] at hM
  have hq : i.req.card ≤ nm.qmax := req_card_leF (by rw [hiM]; exact hM.2) hY
  simp only [KT, mem_filter, Fintype.mem_piFinset] at htc
  simp only [KS, mem_filter, Fintype.mem_piFinset] at hκ
  set Mt := Mtr (keyData x C) (params x)
  set lN := lamNu (keyData x C) (params x)
  set lm := (params x).lam
  have eE : nm.EG = nm.Rtr + Mt * lN + nm.Rpf + nm.qmax * ctr * lm := rfl
  rw [case_mkF hG κ, mem_product, mem_Icc]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h1 := prod_pm_oneF univ (fun k => (-1 : ℤ) ^ (i.1.2.2 k).card)
      (fun k _ => by rcases neg_one_pow_eq_or ℤ (i.1.2.2 k).card with h | h <;> simp [h])
    have h2 := prod_pm_oneF univ (fun y => sgnC (κ y))
      (fun y _ => by unfold sgnC; split_ifs <;> simp)
    have h3 := prod_pm_oneF univ (fun e => sgnC (tc e))
      (fun e _ => by unfold sgnC; split_ifs <;> simp)
    have h4 : (-1 : ℤ) ^ i.1.2.1.card = 1 ∨ (-1 : ℤ) ^ i.1.2.1.card = -1 := neg_one_pow_eq_or ℤ _
    simp only [mem_insert, mem_singleton]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      rcases h4 with h4 | h4 <;> rw [h1, h2, h3, h4] <;> simp
  · have : ∑ k, (((i.1.2.2 k).card - 1 : ℕ) : ℤ) ≤ (nm.Ymax : ℤ) := by
      rw [← Nat.cast_sum]; exact_mod_cast le_trans (sum_le_sum fun k _ => Nat.sub_le _ _) hY
    have h0 : (0 : ℤ) ≤ ((∑ y, PaperII.Batch7.PF.cexp (i.test y).2.2 (κ y) : ℕ) : ℤ) := by positivity
    have h0' : (0 : ℤ) ≤ ((∑ e, PaperII.Batch7.PF.cexp (wNu (keyData x C) (params x)) (tc e) : ℕ) : ℤ) := by
      positivity
    linarith
  · have h1 : ∑ y, PaperII.Batch7.PF.cexp (i.test y).2.2 (κ y) ≤
        ∑ y, ((κ y).ρ + Codes.lamW (i.test y).2.2) :=
      sum_le_sum fun y _ => PaperII.Batch7.Proofs.cexp_le _ _
    rw [sum_add_distrib] at h1
    have h2 := sum_lam_leG hTr hG
    have h4 : i.req.card * (ctr * lm) ≤ nm.qmax * ctr * lm := by
      rw [mul_assoc]; exact Nat.mul_le_mul_right _ hq
    have t1 : ∑ e, PaperII.Batch7.PF.cexp (wNu (keyData x C) (params x)) (tc e) ≤
        ∑ e, ((tc e).ρ + Codes.lamW (wNu (keyData x C) (params x))) :=
      sum_le_sum fun e _ => PaperII.Batch7.Proofs.cexp_le _ _
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at t1
    have t2 : Fintype.card {e // e ∉ T} ≤ Mt :=
      (Fintype.card_subtype_le _).trans ((by simp : Fintype.card (Fin _) = _).le.trans
        (Enc8LocalityParts.M1_le x C hr))
    have t3 : Fintype.card {e // e ∉ T} * Codes.lamW (wNu (keyData x C) (params x)) ≤ Mt * lN :=
      Nat.mul_le_mul_right _ t2
    have h5 : (0 : ℤ) ≤ ∑ k, (((i.1.2.2 k).card - 1 : ℕ) : ℤ) := by positivity
    have h6 : ∑ e, PaperII.Batch7.PF.cexp (wNu (keyData x C) (params x)) (tc e) +
        ∑ y, PaperII.Batch7.PF.cexp (i.test y).2.2 (κ y) ≤ nm.EG := by
      have h24 := h2.trans h4
      have hk2 := hκ.2
      have ht2 := htc.2
      rw [eE]; omega
    have h7 : (((∑ e, PaperII.Batch7.PF.cexp (wNu (keyData x C) (params x)) (tc e) +
        ∑ y, PaperII.Batch7.PF.cexp (i.test y).2.2 (κ y) : ℕ)) : ℤ) ≤ ((nm.EG : ℕ) : ℤ) := by
      exact_mod_cast h6
    rw [Nat.cast_add] at h7
    linarith

lemma req_propsF {ctr Ym : ℕ} (hP : (params x).Pos) (hTr : TrBound (keyData x C) (params x) ctr)
    {r : ORec (keyData x C) (params x)} {M : Finset (Ps (keyData x C))} (hM : M ∈ Mk b)
    {i : Idx (keyData x C) (params x) (rowsOf (P := params x) b).length}
    (hi : i ∈ idxsF (params x) ctr b (rowsOf (P := params x) b) Ym r M) :
    i.req ⊆ G0 (params x) b ∧ i.req.card ≤ (params x).kstar - 1 + Ym := by
  simp only [Mk, mem_filter, mem_powerset] at hM
  obtain ⟨hir, hiM, hYs, hY, hG, -⟩ := (mem_idxsF hTr).1 hi
  refine ⟨?_, req_card_leF (by rw [hiM]; exact hM.2) hY⟩
  intro p hp
  unfold Idx.req reqOf at hp
  rcases mem_union.1 hp with hp | hp
  · rw [hiM] at hp; exact hM.1 hp
  · obtain ⟨k, -, hk⟩ := mem_biUnion.1 hp
    exact rows_sub hP.2.2.1 b _ (List.get_mem _ k) (hYs k hk)

lemma card_biUnion_le_mul {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β} {B : ℕ}
    (h : ∀ a ∈ s, (t a).card ≤ B) : (s.biUnion t).card ≤ s.card * B :=
  card_biUnion_le.trans ((sum_le_sum h).trans (by rw [sum_const, smul_eq_mul]))

set_option maxHeartbeats 2000000 in
theorem card_termsF {B : ℕ} (hH : x.Hyp B C) (hP : (params x).Pos)
    (hb : b ∈ extBranches (keyData x C) (params x)) {ctr μ' : ℕ}
    (hTr : TrBound (keyData x C) (params x) ctr) (F : ℕ) :
    let nm := nums (P := params x) ctr b μ'
    (termsF b ctr nm F).card * 2 ^ μ' < 2 ^ nm.KG := by
  intro nm
  have hK := Enc8RecId.keyData_good hH
  have hD := D_posG x C
  set lgt := ⌈(nm.Ymax : ℝ) * Real.logb 2 (Real.exp 1 * ((Lmax (P := params x) b : ℝ) + nm.Ymax) /
    nm.Ymax)⌉₊ with hlgt
  set Mt := Mtr (keyData x C) (params x)
  set lN := lamNu (keyData x C) (params x)
  set lm := (params x).lam
  have eH : nm.H' = Hb (P := params x) b + μ' := rfl
  have eR : nm.Rtr = 2 * (nm.H' + 4 * Mt + 4) := rfl
  have eY : nm.Ymax = nm.H' + nrw (P := params x) b + (nm.Rtr + Mt * lN) := rfl
  have eq : nm.qmax = (params x).kstar - 1 + nm.Ymax := rfl
  have eP : nm.Hpf = nm.H' + 2 * nm.Rtr + Mt * (lN + 3) + 2 * nm.Ymax + lgt +
      nm.qmax * (ctr * lm + 1) := rfl
  have eK : nm.KG = nm.Hpf + 2 * nm.Rtr + Mt * (2 * lN + 1) + 3 * nm.Rpf + 2 * nm.qmax * ctr * lm +
      nm.Mpf := rfl
  have hY1 : 1 ≤ nm.Ymax := by omega
  set BKS := 2 ^ (3 * nm.Rpf + 2 * nm.qmax * ctr * lm + 2 * 10 * ((params x).h + 1) * nm.qmax)
  set BI := 2 ^ lgt * 2 ^ (ctr * lm * nm.qmax)
  set BT := 2 ^ (3 * nm.Rtr + Mt * (2 * lN + 1))
  have hX : ∀ r ∈ recs (P := params x) b, ∀ f ∈ FS (b := b) r,
      (((CopyData.STC (copyData x C b r)).filter fun T =>
          CopyData.PinCons f T ∧ CopyData.Fcount f T = F).biUnion fun T =>
        (Mk b).biUnion fun M =>
          (KT r T nm.Rtr).biUnion fun tc =>
            (idxsF (params x) ctr b (rowsOf (P := params x) b) nm.Ymax r M).biUnion fun i =>
              (KS nm.Rpf i).image (mkF r f T tc i)).card ≤
        (CopyData.STC (copyData x C b r)).card * ((Mk b).card * (BT * (BI * BKS))) := by
    intro r hr f _
    refine (card_biUnion_le_mul fun T _ => ?_).trans
      (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _)))
    refine card_biUnion_le_mul fun M hM => ?_
    refine (card_biUnion_le_mul fun tc _ => ?_).trans (Nat.mul_le_mul_right _ (card_KT_le hr T _))
    have hMk := hM
    simp only [Mk, mem_filter] at hMk
    refine (card_biUnion_le_mul fun i hi => ?_).trans (Nat.mul_le_mul_right _
      ((card_idxsF_le r hMk.2).trans (Nat.mul_le_mul_right _
        (card_YselF_le (sum_rows_leF hK hP hb) hY1))))
    obtain ⟨hir, -, -, -, hG, -⟩ := (mem_idxsF hTr).1 hi
    obtain ⟨hsub, hq⟩ := req_propsF hP hTr hM hi
    exact card_image_le.trans (card_KS_leF hK hP hb hD hTr _ hG (hir ▸ hr) hsub hq)
  have hc : (termsF b ctr nm F).card ≤ 2 ^ Hb (P := params x) b * (BT * (BI * BKS)) := by
    unfold termsF
    refine card_biUnion_le.trans ?_
    calc _ ≤ ∑ r ∈ recs (P := params x) b, ∑ f ∈ FS (b := b) r,
          (CopyData.STC (copyData x C b r)).card * ((Mk b).card * (BT * (BI * BKS))) :=
          sum_le_sum fun r hr => card_biUnion_le.trans (sum_le_sum fun f hf => hX r hr f hf)
      _ = (∑ r ∈ recs (P := params x) b,
          (FS (b := b) r).card * (CopyData.STC (copyData x C b r)).card * (Mk b).card) *
            (BT * (BI * BKS)) := by
          simp only [sum_const, smul_eq_mul]; rw [sum_mul]
          refine sum_congr rfl fun r _ => ?_; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (outer_le hb)
  calc _ ≤ 2 ^ Hb (P := params x) b * (BT * (BI * BKS)) * 2 ^ μ' := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (Hb (P := params x) b + μ' + (3 * nm.Rtr + Mt * (2 * lN + 1)) +
          (lgt + ctr * lm * nm.qmax) +
          (3 * nm.Rpf + 2 * nm.qmax * ctr * lm + 2 * 10 * ((params x).h + 1) * nm.qmax)) := by
        simp only [BT, BI, BKS, pow_add]; ring
    _ < 2 ^ nm.KG := by
        refine Nat.pow_lt_pow_right (by norm_num) ?_
        have a1 : Mt * (lN + 3) = Mt * lN + 3 * Mt := by ring
        have a3 : nm.qmax * (ctr * lm + 1) = ctr * lm * nm.qmax + nm.qmax := by ring
        have eM : nm.Mpf = 2 * 10 * ((params x).h + 1) * nm.qmax := rfl
        rw [eK, eP, a1, a3, eM]
        omega

theorem NfinNu_lt {B : ℕ} (hH : x.Hyp B C) (hP : (params x).Pos)
    (hb : b ∈ extBranches (keyData x C) (params x)) {ctr μ' : ℕ}
    (hTr : TrBound (keyData x C) (params x) ctr) (ν : NamingG x C b) (F : ℕ)
    {A : (Fin x.U.card → Bool) → ℕ} (hA : ∀ φ, A φ < 2 ^ μ') (σE : ℤ × ℤ) :
    let nm := nums (P := params x) ctr b μ'
    NfinNu b ν nm F A σE < 2 ^ nm.KG := by
  intro nm
  rw [NfinNu_eq ν hTr nm F A σE]
  refine lt_of_le_of_lt ?_ (card_termsF hH hP hb hTr F)
  calc _ ≤ ∑ τ ∈ termsF b ctr nm F, A (aUG x C b τ.r τ.f) :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ ∑ _τ ∈ termsF b ctr nm F, 2 ^ μ' := sum_le_sum fun τ _ => (hA _).le
    _ = _ := by rw [sum_const, smul_eq_mul]

end Terms

end PaperII.Batch8.G.Enc8Final
