/-
Paper II, Appendix A, Part G, `enc:final-sum` (support): the naming `ν_{T,e}` of width `w_ν^G` of
the copy graph is a naming, and the bounds of part (ii) (requested positions, code lengths).
-/
import PaperII.Proofs.Enc8FinalSum

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace PaperII.Batch8.G.Enc8Final

open PaperII.Batch8.G Finset PaperII.Batch6 PaperII.Batch1 Enc8Trial

open Classical

variable {x : PaperII.Batch5.Enc.RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The vertices of `Γ(𝔟,𝔯)` have names of width `w_ν^G`. -/
lemma nV_le_pow (hb : b ∈ extBranches (keyData x C) (params x)) {r : ORec (keyData x C) (params x)}
    (hr : r ∈ recs (P := params x) b) :
    ∀ y : Fin (copyData x C b r).nV, (y : ℕ) < 2 ^ wNu (keyData x C) (params x) := by
  have hlt : ∀ v : Fin (copyData x C b r).nV,
      pnum b (potKeyOf b r v) < 2 ^ wNu (keyData x C) (params x) := by
    intro v
    obtain ⟨z, hz, -⟩ := Enc8PotEmbed.vertex_part hb hr v
    unfold pidx at hz
    split_ifs at hz with h
    refine lt_of_lt_of_le (h.trans_le (Enc8Naming.nPV_le hb)) ?_
    unfold wNu
    exact (Nat.lt_succ_self _).le.trans (Nat.le_pow_clog (by norm_num) _)
  have hge : ∀ k (hk : k < (copyData x C b r).nV), k ≤ pnum b (potKeyOf b r ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := Enc8PotEmbed.mono_part hb hr (Enc8PotEmbed.retSorted x C b r)
        ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp [Fin.lt_def])
      omega
  intro y
  exact lt_of_le_of_lt (hge y.1 y.2) (hlt y)

lemma gcomp_eq {n : ℕ} (G : SimpleGraph (Fin n)) {y y' : Fin n} (h : G.Reachable y y') :
    Expo.gcomp G y = Expo.gcomp G y' := by
  ext z
  simp only [Expo.gcomp, mem_filter, mem_univ, true_and]
  exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩

lemma nu_generic {n w : ℕ} (G' : SimpleGraph (Fin n)) (hlt : ∀ z : Fin n, (z : ℕ) < 2 ^ w)
    (y y' : Fin n) :
    ((fun j : Fin w => (natBits w (if h : (Expo.gcomp G' y).Nonempty then
        ((Expo.gcomp G' y).min' h : ℕ) else 0)).getD j false) =
      fun j : Fin w => (natBits w (if h : (Expo.gcomp G' y').Nonempty then
        ((Expo.gcomp G' y').min' h : ℕ) else 0)).getD j false) ↔ G'.Reachable y y' := by
  have hne : ∀ z, (Expo.gcomp G' z).Nonempty := fun z => ⟨z, by simp [Expo.gcomp]⟩
  rw [dif_pos (hne y), dif_pos (hne y')]
  constructor
  · intro h
    have h' := Enc8Naming.bits_fun_inj (hlt _) (hlt _) h
    have h1 := min'_mem _ (hne y)
    have h2 := min'_mem _ (hne y')
    rw [Fin.ext h'] at h1
    simp only [Expo.gcomp, mem_filter, mem_univ, true_and] at h1 h2
    exact h1.trans h2.symm
  · intro h
    have hA := gcomp_eq G' h
    have key : ∀ {A B : Finset (Fin n)} (hA : A.Nonempty) (hB : B.Nonempty),
        A = B → A.min' hA = B.min' hB := by
      intro A B _ _ h; subst h; rfl
    rw [key (hne y) (hne y') hA]

/-- **The naming of width `w_ν^G` is a naming.** -/
theorem nuFam_naming (hb : b ∈ extBranches (keyData x C) (params x))
    {r : ORec (keyData x C) (params x)} (hr : r ∈ recs (P := params x) b) :
    IsNamingG x C b r (nuFam x C b r) := by
  intro f T _ e y y'
  exact nu_generic (w := wNu (keyData x C) (params x))
    ((copyData x C b r).gr (CopyData.above f T e)) (nV_le_pow hb hr) y y'

set_option maxHeartbeats 2000000 in
/-- **Part (ii)** for a final term of `termsF`. -/
theorem part_ii {B : ℕ} (hH : x.Hyp B C) (hP : (params x).Pos)
    (hb : b ∈ extBranches (keyData x C) (params x)) {ctr μ' : ℕ}
    (hTr : TrBound (keyData x C) (params x) ctr) (F : ℕ) {τ : FinalTerm x C b} :
    let nm := nums (P := params x) ctr b μ'
    τ ∈ termsF b ctr nm F →
    τ.Req.card ≤ nm.qmax ∧
      (∑ e ∈ (univ.filter fun e => e ∉ τ.T).attach,
        if h : e.1 ∉ τ.T then (τ.tc e.1 h).bits (wNu (keyData x C) (params x)) else 0) ≤
        2 * nm.Rtr + Mtr (keyData x C) (params x) * (3 * lamNu (keyData x C) (params x) + 1) ∧
      (∑ p ∈ τ.Req.attach, ((τ.tests p.1 p.2).map fun e => e.2.bits e.1.2.2).sum) ≤
        2 * nm.Rpf + 3 * nm.qmax * ctr * (params x).lam + nm.Mpf ∧
      (∀ e (h : e ∉ τ.T), (τ.tc e h).bits (wNu (keyData x C) (params x)) ≤
        6 * wNu (keyData x C) (params x)) ∧
      ∀ p h, ∀ e ∈ τ.tests p h, e.2.bits e.1.2.2 ≤ 6 * e.1.2.2 := by
  intro nm hτ
  have hK := Enc8RecId.keyData_good hH
  have hD := D_posG x C
  have hw := wNu_pos x C
  obtain ⟨r, hr, f, -, T, -, M, hM, tc, htc, i, hi, κ, hκ, rfl⟩ := mem_termsF hτ
  obtain ⟨hir, hiM, -, hY, hG, -⟩ := (mem_idxsF hTr).1 hi
  obtain ⟨hsub, hq⟩ := req_propsF hP hTr hM hi
  simp only [KT, mem_filter, Fintype.mem_piFinset] at htc
  simp only [KS, mem_filter, Fintype.mem_piFinset] at hκ
  set Mt := Mtr (keyData x C) (params x)
  set lN := lamNu (keyData x C) (params x)
  set lm := (params x).lam
  refine ⟨hq, ?_, ?_, fun e h => (PaperII.Batch7.Proofs.bits_le _ hw _ (htc.1 ⟨e, h⟩)).2, ?_⟩
  · refine le_of_eq_of_le (sum_attach_filter (fun e => e ∉ T)
      (fun e => (tc e).bits (wNu (keyData x C) (params x)))) ?_
    have h1 : ∑ e, (tc e).bits (wNu (keyData x C) (params x)) ≤
        ∑ e, (2 * (tc e).ρ + 3 * Codes.lamW (wNu (keyData x C) (params x)) + 1) :=
      sum_le_sum fun e _ => (PaperII.Batch7.Proofs.bits_le _ hw _ (htc.1 e)).1
    have e1 : ∑ e : {e // e ∉ T}, (2 * (tc e).ρ + 3 * Codes.lamW (wNu (keyData x C) (params x)) + 1) =
        2 * ∑ e, (tc e).ρ + Fintype.card {e // e ∉ T} * (3 * lN + 1) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, sum_const, card_univ,
        smul_eq_mul, smul_eq_mul]
      show _ = _ + _ * (3 * Codes.lamW (wNu (keyData x C) (params x)) + 1)
      ring
    have t2 : Fintype.card {e // e ∉ T} ≤ Mt :=
      (Fintype.card_subtype_le _).trans ((by simp : Fintype.card (Fin _) = _).le.trans
        (Enc8LocalityParts.M1_le x C hr))
    have t3 := Nat.mul_le_mul_right (3 * lN + 1) t2
    have ht2 := htc.2
    rw [e1] at h1
    omega
  · have hsum : (∑ p ∈ (mkF r f T tc i κ).Req.attach,
        (((mkF r f T tc i κ).tests p.1 p.2).map fun e => e.2.bits e.1.2.2).sum) =
        ∑ y : i.ι, (κ y).bits (i.test y).2.2 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [tests_mkF hG κ p.2]
      exact (list_sum_ofFn_zip' _ rfl _ _).trans rfl
    rw [hsum]
    have h1 : ∑ y : i.ι, (κ y).bits (i.test y).2.2 ≤
        ∑ y : i.ι, (2 * (κ y).ρ + 3 * Codes.lamW (i.test y).2.2 + 1) :=
      sum_le_sum fun y _ => (PaperII.Batch7.Proofs.bits_le _ (test_posG hD hG y) _ (hκ.1 y)).1
    have e1 : ∑ y : i.ι, (2 * (κ y).ρ + 3 * Codes.lamW (i.test y).2.2 + 1) =
        2 * ∑ y, (κ y).ρ + 3 * ∑ y : i.ι, Codes.lamW (i.test y).2.2 + Fintype.card i.ι := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ,
        smul_eq_mul, mul_one]
    have h2 := sum_lam_leG hTr hG
    have h5 := card_ι_leG hK hP hb hG (hir ▸ hr) hsub
    have h4 : i.req.card * (ctr * lm) ≤ nm.qmax * ctr * lm := by
      rw [mul_assoc]; exact Nat.mul_le_mul_right _ hq
    have h9 : i.req.card * (2 * 10 * ((params x).h + 1)) ≤ nm.Mpf := by
      show _ ≤ 2 * 10 * ((params x).h + 1) * nm.qmax
      rw [mul_comm (2 * 10 * ((params x).h + 1))]; exact Nat.mul_le_mul_right _ hq
    have h24 := h2.trans h4
    have hk2 := hκ.2
    have e3 : 3 * nm.qmax * ctr * lm = 3 * (nm.qmax * ctr * lm) := by ring
    rw [e1] at h1
    rw [e3]
    omega
  · intro p h e he
    rw [tests_mkF hG κ h, List.mem_iff_getElem] at he
    obtain ⟨n, hn, rfl⟩ := he
    simp only [List.length_zip, List.length_ofFn, lt_min_iff] at hn
    simp only [List.getElem_zip, List.getElem_ofFn]
    have hm := hκ.1 ⟨⟨p, h⟩, ⟨n, hn.2⟩⟩
    have hw' := PaperII.Batch7.Proofs.mem_codeSet hm
    exact (PaperII.Batch7.Proofs.bits_le _ (by omega) _ hm).2

end PaperII.Batch8.G.Enc8Final
