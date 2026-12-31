/-
Paper II, Appendix A, Part G, `enc:final-sum` (support): steps (3)-(6) of the proof. The parity
expansion of the rows with the cap (K2), whose discarded part is a multiple of `2^{H'_𝔟+1}`; the
transcripts; the sum `E2` of prefix tests and its truncation expanded into prefix codes.
-/
import PaperII.Proofs.Enc8FinalSumAlg

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace PaperII.Batch8.G.Enc8Final

open PaperII.Batch8.G Finset PaperII.Batch6 PaperII.Batch1 Enc8Trial

open Classical

/-! ### The parity expansion with a cap (general key data) -/

section Parity

variable {K : KeyData} {P : GParams} {ctr : ℕ} {b : ExtBranch K} {S : List (Row K)}

/-- The discarded choices `(Y_k)` (`Σ|Y_k| > Ym`). -/
noncomputable def Wdisc (b : ExtBranch K) (S : List (Row K)) (Ym : ℕ) (r : ORec K P)
    (M : Finset (Ps K)) : ℤ :=
  ∑ Y ∈ (Fintype.piFinset (fun k : Fin S.length => (S.get k).powerset)).filter
    (fun Y => ¬ ∑ k, (Y k).card ≤ Ym), cY Y * ∏ p ∈ reqOf M Y, zz b r p

lemma Wdisc_dvd (Ym : ℕ) (hS : S.length ≤ Ym + 1) (r : ORec K P) (M : Finset (Ps K)) :
    (2 : ℤ) ^ (Ym + 1 - S.length) ∣ Wdisc b S Ym r M := by
  refine dvd_sum fun Y hY => ?_
  rw [mem_filter] at hY
  have h1 := ((PaperII.Batch8.G.parityM (Ps K) (fun _ => false)).2 S).2 Y
  have hle : S.length ≤ ∑ k, (Y k).card := by omega
  exact dvd_mul_of_dvd_left ((pow_dvd_pow 2 (by omega)).trans (h1.2 hle)) _

/-- **Steps (3), (4)**: the rows indicator times the marks, expanded; the kept part is the sum over
the inner indices of the parity coefficient times the prefix indicators. -/
theorem rows_marks_split (hK : K.Good) (hP : P.Pos) (hTr : TrBound K P ctr)
    (hb : b ∈ extBranches K P) (hS : ∀ ς ∈ S, ς ⊆ G0 P b) (Ym : ℕ) {r : ORec K P}
    (hr : r ∈ recs (P := P) b) {M : Finset (Ps K)} (hM : M ⊆ G0 P b) :
    (if ∀ ς ∈ S, Passes b r ς then (1 : ℤ) else 0) * ∏ p ∈ M, zz b r p =
      (∑ i ∈ idxsF P ctr b S Ym r M, cY i.1.2.2 *
        ∏ p ∈ i.req, (if PrefixOK b i.1.1 p (obsOf P K (i.2 p)) then (1 : ℤ) else 0)) +
      Wdisc b S Ym r M := by
  rw [rows_expand (S := S) (b := b) r, Finset.sum_mul]
  have e0 : ∀ Y ∈ Fintype.piFinset (fun k : Fin S.length => (S.get k).powerset),
      cY Y * (∏ k, ∏ p ∈ Y k, zz b r p) * ∏ p ∈ M, zz b r p = cY Y * ∏ p ∈ reqOf M Y, zz b r p := by
    intro Y _
    rw [mul_assoc, prod_zz_union]
  rw [Finset.sum_congr rfl e0]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun Y => ∑ k, (Y k).card ≤ Ym)]
  congr 1
  unfold idxsF
  rw [Finset.sum_sigma, Finset.sum_product, Finset.sum_singleton, Finset.sum_product,
    Finset.sum_singleton]
  refine Finset.sum_congr rfl fun Y hY => ?_
  dsimp only [Idx.req]
  rw [← Finset.mul_sum]
  congr 1
  have hsub : reqOf M Y ⊆ G0 P b := by
    intro p hp
    rcases mem_union.1 hp with hp | hp
    · exact hM hp
    · obtain ⟨k, -, hk⟩ := mem_biUnion.1 hp
      simp only [YselF, mem_filter, Fintype.mem_piFinset, mem_powerset] at hY
      exact hS _ (List.get_mem S k) (hY.1 k hk)
  rw [Finset.prod_congr rfl fun p hp => zz_eq hK hP hTr hb hr (hsub hp), prod_sum_tuples]
  rfl

end Parity

/-! ### Steps (3)-(6) for the final sum -/

section Main

variable {x : PaperII.Batch5.Enc.RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The coefficient of a term of step (5). -/
noncomputable def c2 (ν : NamingG x C b) (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ)
    (r : ORec (keyData x C) (params x)) (f : (copyData x C b r).Fields)
    (T : Finset (Fin (copyData x C b r).M1)) (M : Finset (Ps (keyData x C)))
    (tc : {e // e ∉ T} → Codes.Code)
    (i : Idx (keyData x C) (params x) (rowsOf (P := params x) b).length) : ℚ :=
  (-1) ^ M.card * ttF F A r f T * ctc ν r f T tc * (cY i.1.2.2 : ℚ)

variable (b) in
/-- **The sum of step (5)**, with the prefix tests as its tests. -/
noncomputable def E2 (ν : NamingG x C b) (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ) (ctr : ℕ)
    (nm : Nums) : Truncation.EqSum :=
  (recs (P := params x) b).toList.flatMap fun r =>
    (FS (b := b) r).toList.flatMap fun f =>
      (CopyData.STC (copyData x C b r)).toList.flatMap fun T =>
        (Mk b).toList.flatMap fun M =>
          (KT r T nm.Rtr).toList.flatMap fun tc =>
            ((idxsF (params x) ctr b (rowsOf (P := params x) b) nm.Ymax r M).filter
              (Real b)).toList.flatMap fun i => [⟨c2 ν F A r f T M tc i, Enc8Trial.tl b i⟩]

/-- `2^m` divides a rational: it is `2^m` times an integer. -/
def Dv (m : ℕ) (q : ℚ) : Prop := ∃ z : ℤ, q = 2 ^ m * z

lemma Dv_add {m : ℕ} {q q' : ℚ} (h : Dv m q) (h' : Dv m q') : Dv m (q + q') := by
  obtain ⟨z, rfl⟩ := h; obtain ⟨z', rfl⟩ := h'
  exact ⟨z + z', by push_cast; ring⟩

lemma Dv_sum {α : Type*} {m : ℕ} (s : Finset α) (g : α → ℚ) (h : ∀ a ∈ s, Dv m (g a)) :
    Dv m (∑ a ∈ s, g a) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Dv_add (h a (mem_insert_self _ _)) (ih fun a' ha' => h a' (mem_insert_of_mem ha'))

lemma ttF_int {B : ℕ} (hH : x.Hyp B C) (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ)
    (r : ORec (keyData x C) (params x)) (f : (copyData x C b r).Fields)
    (T : Finset (Fin (copyData x C b r).M1)) : ∃ z : ℤ, ttF F A r f T = z := by
  unfold ttF
  rcases varpiG01 hH b r f with h | h <;> rw [h]
  · exact ⟨0, by simp⟩
  · refine ⟨(if CopyData.PinCons f T then 1 else 0) * (if CopyData.Fcount f T = F then 1 else 0) *
      (A (aUG x C b r f) : ℤ), ?_⟩
    push_cast
    split_ifs <;> simp

/-- The tree code coefficients have denominators dividing `2^{Q'}`. -/
lemma ctc_int (ν : NamingG x C b) {r : ORec (keyData x C) (params x)}
    (hr : r ∈ recs (P := params x) b) (f : (copyData x C b r).Fields)
    (T : Finset (Fin (copyData x C b r).M1)) {R : ℕ} {tc : {e // e ∉ T} → Codes.Code}
    (htc : tc ∈ KT r T R) :
    ∃ z : ℤ, (2 : ℚ) ^ (R + Mtr (keyData x C) (params x) * lamNu (keyData x C) (params x)) *
      ctc ν r f T tc = z := by
  simp only [KT, mem_filter, Fintype.mem_piFinset] at htc
  have hcard : Fintype.card {e // e ∉ T} ≤ Mtr (keyData x C) (params x) :=
    (Fintype.card_subtype_le _).trans (by
      simpa using Enc8LocalityParts.M1_le x C hr)
  set s := ∑ e, PaperII.Batch7.PF.cexp (wNu (keyData x C) (params x)) (tc e)
  have hs : s ≤ R + Mtr (keyData x C) (params x) * lamNu (keyData x C) (params x) := by
    have h1 : s ≤ ∑ e, ((tc e).ρ + Codes.lamW (wNu (keyData x C) (params x))) :=
      sum_le_sum fun e _ => PaperII.Batch7.Proofs.cexp_le _ _
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at h1
    have h2 : Fintype.card {e // e ∉ T} * Codes.lamW (wNu (keyData x C) (params x)) ≤
        Mtr (keyData x C) (params x) * lamNu (keyData x C) (params x) :=
      Nat.mul_le_mul_right _ hcard
    omega
  have hprod : ∏ e, (tc e).coef (wNu (keyData x C) (params x)) =
      (∏ e, (if (tc e).plus then (1 : ℚ) else -1)) * (1 / 2) ^ s := by
    simp only [PaperII.Batch7.Proofs.coef_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  have hsg : ∃ z : ℤ, (∏ e, (if (tc e).plus then (1 : ℚ) else -1)) = z :=
    ⟨∏ e, (if (tc e).plus then (1 : ℤ) else -1), by push_cast; rfl⟩
  obtain ⟨z0, hz0⟩ := hsg
  refine ⟨z0 * 2 ^ (R + Mtr (keyData x C) (params x) * lamNu (keyData x C) (params x) - s) *
    (if TreeOK ν r f T tc then 1 else 0), ?_⟩
  unfold ctc ctcG
  rw [hprod, hz0]
  push_cast
  have e2 : (2 : ℚ) ^ (R + Mtr (keyData x C) (params x) * lamNu (keyData x C) (params x)) =
      2 ^ (R + Mtr (keyData x C) (params x) * lamNu (keyData x C) (params x) - s) * 2 ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  rw [e2]
  have : (2 : ℚ) ^ s * (1 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
  have hOK : (if TreeOKG (ν r) f T tc then (1 : ℚ) else 0) = if TreeOK ν r f T tc then 1 else 0 := rfl
  rw [hOK]
  calc (2 : ℚ) ^ (R + Mtr (keyData x C) (params x) * lamNu (keyData x C) (params x) - s) * 2 ^ s *
        ((z0 : ℚ) * (1 / 2) ^ s * (if TreeOK ν r f T tc then 1 else 0))
      = (2 : ℚ) ^ (R + Mtr (keyData x C) (params x) * lamNu (keyData x C) (params x) - s) *
        (2 ^ s * (1 / 2) ^ s) * (z0 * (if TreeOK ν r f T tc then 1 else 0)) := by ring
    _ = _ := by rw [this]; ring

/-- **Steps (3)-(5)**: the truncation of `E1` at `R_tr` is the value of `E2` plus a multiple of
`2^{H'_𝔟+1}`. -/
theorem trunc_E1_eq {B : ℕ} (hH : x.Hyp B C) (hP : (params x).Pos)
    (hb : b ∈ extBranches (keyData x C) (params x)) (ν : NamingG x C b) (F : ℕ)
    (A : (Fin x.U.card → Bool) → ℕ) {ctr : ℕ} (hTr : TrBound (keyData x C) (params x) ctr)
    (μ' : ℕ) :
    let nm := nums (P := params x) ctr b μ'
    ∃ z : ℤ, Truncation.trunc (E1 b ν F A) nm.Rtr =
      Truncation.value (E2 b ν F A ctr nm) + 2 ^ (nm.H' + 1) * z := by
  intro nm
  have hK := Enc8RecId.keyData_good hH
  obtain ⟨hlen, -⟩ := Enc8Rows.rows_exact (keyData x C) (params x) hK hP b hb
  have hS := rows_sub hP.2.2.1 b
  set S := rowsOf (P := params x) b
  have hD := D_posG x C
  -- the value of `E2`
  have hv2 : Truncation.value (E2 b ν F A ctr nm) = ∑ r ∈ recs (P := params x) b,
      ∑ f ∈ FS (b := b) r, ∑ T ∈ CopyData.STC (copyData x C b r), ∑ M ∈ Mk b,
        (-1) ^ M.card * ttF F A r f T * (∑ tc ∈ KT r T nm.Rtr, ctc ν r f T tc) *
          ((∑ i ∈ idxsF (params x) ctr b S nm.Ymax r M, cY i.1.2.2 *
            ∏ p ∈ i.req, (if PrefixOK b i.1.1 p (obsOf (params x) (keyData x C) (i.2 p))
              then (1 : ℤ) else 0) : ℤ) : ℚ) := by
    unfold E2
    simp only [value_fs, value_single]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun M _ => ?_
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tc _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hG := ((mem_idxsF hTr).1 hi).2.2.2.2.1
    have := value_term hD (c2 ν F A r f T M tc i) hG
    have e : (if Real b i then c2 ν F A r f T M tc i *
        ((Enc8Trial.tl b i).map Truncation.EqTest.ind).prod else 0) =
        c2 ν F A r f T M tc i * ((Enc8Trial.tl b i).map Truncation.EqTest.ind).prod *
          (if Real b i then 1 else 0) := by
      split_ifs <;> ring
    rw [e, this]
    unfold c2
    ring
  -- the truncation of `E1`
  rw [trunc_E1]
  -- the discarded part
  set Dq : ℚ := ∑ r ∈ recs (P := params x) b, ∑ f ∈ FS (b := b) r,
      ∑ T ∈ CopyData.STC (copyData x C b r), ∑ M ∈ Mk b,
        (-1) ^ M.card * ttF F A r f T * (∑ tc ∈ KT r T nm.Rtr, ctc ν r f T tc) *
          (Wdisc b S nm.Ymax r M : ℚ) with hDq
  have hDv : Dv (nm.H' + 1) Dq := by
    refine Dv_sum _ _ fun r hr => Dv_sum _ _ fun f _ => Dv_sum _ _ fun T _ => Dv_sum _ _ fun M _ => ?_
    obtain ⟨zt, hzt⟩ := ttF_int hH F A r f T
    have hct : ∃ z : ℤ, (2 : ℚ) ^ nm.Q' * (∑ tc ∈ KT r T nm.Rtr, ctc ν r f T tc) = z := by
      have : ∀ tc ∈ KT r T nm.Rtr, ∃ z : ℤ, (2 : ℚ) ^ nm.Q' * ctc ν r f T tc = z :=
        fun tc htc => ctc_int ν hr f T htc
      choose g hg using this
      refine ⟨∑ tc ∈ (KT r T nm.Rtr).attach, g tc.1 tc.2, ?_⟩
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_attach]
      exact Finset.sum_congr rfl fun tc _ => hg tc.1 tc.2
    obtain ⟨zc, hzc⟩ := hct
    have hW := Wdisc_dvd (b := b) (S := S) nm.Ymax (by
      have : S.length = nrw (P := params x) b := hlen
      show S.length ≤ nm.H' + nrw (P := params x) b + nm.Q' + 1
      omega) r M
    obtain ⟨zw, hzw⟩ := hW
    have e3 : nm.Ymax + 1 - S.length = nm.H' + 1 + nm.Q' := by
      have : S.length = nrw (P := params x) b := hlen
      show nm.H' + nrw (P := params x) b + nm.Q' + 1 - S.length = nm.H' + 1 + nm.Q'
      omega
    rw [e3] at hzw
    refine ⟨(-1) ^ M.card * zt * zc * zw, ?_⟩
    have hc : (∑ tc ∈ KT r T nm.Rtr, ctc ν r f T tc) = zc / 2 ^ nm.Q' := by
      rw [← hzc]; field_simp
    rw [hc, hzt, hzw]
    push_cast
    rw [pow_add (2 : ℚ) (nm.H' + 1) nm.Q']
    field_simp
  obtain ⟨z, hz⟩ := hDv
  refine ⟨z, ?_⟩
  rw [hv2, ← hz, hDq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hMG : M ⊆ G0 (params x) b := by simp only [Mk, mem_filter, mem_powerset] at hM; exact hM.1
  have hsplit := rows_marks_split hK hP hTr hb hS nm.Ymax hr hMG
  have hcast : rowInd b r * zM b r M =
      (((if ∀ ς ∈ S, Passes b r ς then (1 : ℤ) else 0) * ∏ p ∈ M, zz b r p : ℤ) : ℚ) := by
    unfold rowInd zM
    push_cast
    split_ifs <;> simp
  unfold c1
  rw [hsplit] at hcast
  have : (-1) ^ M.card * rowInd b r * zM b r M * ttF F A r f T =
      (-1) ^ M.card * ttF F A r f T * (rowInd b r * zM b r M) := by ring
  rw [this, hcast]
  push_cast
  ring

/-! ### Step (6): the truncation of `E2`, expanded into prefix codes -/

/-- **Step (6)**: the truncation of `E2` is the sum, over the data of the final terms, of the
coefficient of those whose prefix checks hold. -/
theorem trunc_E2 (ν : NamingG x C b) (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ) (ctr : ℕ)
    (nm : Nums) (R : ℕ) :
    Truncation.trunc (E2 b ν F A ctr nm) R = ∑ r ∈ recs (P := params x) b,
      ∑ f ∈ FS (b := b) r, ∑ T ∈ CopyData.STC (copyData x C b r), ∑ M ∈ Mk b,
        ∑ tc ∈ KT r T nm.Rtr,
          ∑ i ∈ idxsF (params x) ctr b (rowsOf (P := params x) b) nm.Ymax r M, ∑ κ ∈ KS R i,
            c2 ν F A r f T M tc i * ((∏ y, (κ y).coef (i.test y).2.2) *
              (if ∀ y, codeChecks b i.1.1 y.1.1 (i.test y) (κ y) then 1 else 0)) := by
  unfold E2
  simp only [trunc_fs, trunc_single]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun f _ =>
    Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun M _ =>
      Finset.sum_congr rfl fun tc _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hR
  · rw [trunc_term R _ hR, Finset.mul_sum]
  · symm
    refine Finset.sum_eq_zero fun κ hκ => ?_
    rw [if_neg (fun hv => hR (checks_real hκ hv))]
    ring

end Main

end PaperII.Batch8.G.Enc8Final
