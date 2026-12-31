/-
Paper II, Appendix A, Part G, `enc:final-sum` (support): the inner indices of the expanded final
sum. For a record `𝔯` and a mark set `𝓜`, the choices `(Y_k)` with the cap (K2) at a given value
and one locally consistent transcript per requested position; the prefix tests of such an index,
their equality tests and codes, as for the trial sum (`Enc8Trial*`), with the hypotheses read off
the index itself instead of the trial index set.
-/
import PaperII.Proofs.Enc8TrialSum

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace PaperII.Batch8.G.Enc8Final

open PaperII.Batch8.G Finset PaperII.Batch6 PaperII.Batch1 Enc8Trial

open Classical

variable {K : KeyData} {P : GParams} {ctr : ℕ} {b : ExtBranch K} {S : List (Row K)}

/-- The choices `Y_k ⊆ ς_k` with `Σ|Y_k| ≤ Ym`. -/
noncomputable def YselF (S : List (Row K)) (Ym : ℕ) : Finset (Fin S.length → Finset (Ps K)) :=
  (Fintype.piFinset fun k => (S.get k).powerset).filter fun Y => ∑ k, (Y k).card ≤ Ym

variable (P) in
/-- The inner indices for `(𝔯, 𝓜)`: a choice `(Y_k)` with the cap `Ym` and a tuple of locally
consistent transcripts at the requested positions. -/
noncomputable def idxsF (ctr : ℕ) (b : ExtBranch K) (S : List (Row K)) (Ym : ℕ) (r : ORec K P)
    (M : Finset (Ps K)) : Finset (Idx K P S.length) :=
  ({r} ×ˢ {M} ×ˢ YselF S Ym).sigma fun x => TR ctr b S x.1 x.2.1 x.2.2

/-- The transcripts of an index are defined and locally consistent at the requested positions. -/
def Gd (b : ExtBranch K) {n : ℕ} (i : Idx K P n) : Prop :=
  ∀ p ∈ i.req, ∃ obs bits, replay P K (checkProg P) (i.2 p) = some (obs, bits) ∧
    LocCons b i.1.1 p obs

lemma mem_idxsF {Ym : ℕ} {r : ORec K P} {M : Finset (Ps K)} {i : Idx K P S.length}
    (hTr : TrBound K P ctr) :
    i ∈ idxsF P ctr b S Ym r M ↔ i.1.1 = r ∧ i.1.2.1 = M ∧ (∀ k, i.1.2.2 k ⊆ S.get k) ∧
      ∑ k, (i.1.2.2 k).card ≤ Ym ∧ Gd b i ∧ ∀ p ∉ i.req, i.2 p = [] := by
  obtain ⟨⟨r', M', Y⟩, T⟩ := i
  simp only [idxsF, mem_sigma, mem_product, mem_singleton, YselF, mem_filter,
    Fintype.mem_piFinset, mem_powerset, TR, Idx.req, Gd]
  constructor
  · rintro ⟨⟨rfl, rfl, hY1, hY2⟩, hT⟩
    refine ⟨rfl, rfl, hY1, hY2, fun p hp => ?_, fun p hp => ?_⟩
    · have := hT p; rw [if_pos hp] at this; exact (mem_Vr hTr).1 this
    · have := hT p; rw [if_neg hp] at this; exact mem_singleton.1 this
  · rintro ⟨rfl, rfl, hY1, hY2, hT1, hT2⟩
    refine ⟨⟨rfl, rfl, hY1, hY2⟩, fun p => ?_⟩
    split_ifs with hp
    · exact (mem_Vr hTr).2 (hT1 p hp)
    · exact mem_singleton.2 (hT2 p hp)

/-! ### Facts about an index with defined transcripts -/

variable {n : ℕ}

lemma test_posG (hD : 1 ≤ K.D) {i : Idx K P n} (hi : Gd b i) (y : i.ι) : 1 ≤ (i.test y).2.2 := by
  obtain ⟨obs, bits, hrep, -⟩ := hi y.1.1 y.1.2
  have hO : obsOf P K (i.2 y.1.1) = obs := obsOf_eq hrep
  refine prefTests_pos (fun o => width_pos hD o) _ _ _ _ hrep _ ?_
  have : i.test y ∈ prefTests (obsOf P K (i.2 y.1.1)) := List.get_mem _ _
  rwa [hO] at this

lemma sum_lam_leG (hTr : TrBound K P ctr) {i : Idx K P n} (hi : Gd b i) :
    ∑ y : i.ι, Codes.lamW (i.test y).2.2 ≤ i.req.card * (ctr * P.lam) := by
  rw [Fintype.sum_sigma]
  have : ∀ p : {p // p ∈ i.req}, ∑ j : Fin (i.ell p.1), Codes.lamW (i.test ⟨p, j⟩).2.2 ≤
      ctr * P.lam := by
    intro p
    obtain ⟨obs, bits, hrep, -⟩ := hi p.1 p.2
    have h := (hTr _ obs bits hrep).2
    rw [← obsOf_eq hrep] at h
    refine le_trans (le_of_eq ?_) h
    exact sum_get_cast (prefTests (obsOf P K (i.2 p.1))) rfl (fun e => Nat.clog 2 (2 * e.2.2))
  refine (sum_le_sum fun p _ => this p).trans (le_of_eq ?_)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_coe]

lemma card_ι_leG (hK : K.Good) (hP : P.Pos) (hb : b ∈ extBranches K P) {i : Idx K P n}
    (hi : Gd b i) (hr : i.1.1 ∈ recs (P := P) b) (hsub : i.req ⊆ G0 P b) :
    Fintype.card i.ι ≤ i.req.card * (2 * 10 * (P.h + 1)) := by
  rw [Fintype.card_sigma]
  have : ∀ p : {p // p ∈ i.req}, Fintype.card (Fin (i.ell p.1)) ≤ 2 * 10 * (P.h + 1) := by
    intro p
    obtain ⟨obs, bits, hrep, -⟩ := hi p.1 p.2
    have h := (Enc8Transcript.transcriptM.1 K P hK hP b hb p.1 (hsub p.2) i.1.1 hr).2
      _ obs bits hrep
    rw [Fintype.card_fin]
    simp only [Idx.ell, obsOf_eq hrep]; exact h
  refine (sum_le_sum fun p _ => this p).trans (le_of_eq ?_)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_coe]

/-- The number of code tuples of an index. -/
lemma card_KS_leG (hD : 1 ≤ K.D) (R : ℕ) {i : Idx K P n} (hi : Gd b i) :
    (KS R i).card ≤ 2 ^ (3 * R + ∑ y : i.ι, (2 * Codes.lamW (i.test y).2.2 + 1)) := by
  set N := Fintype.card i.ι
  let L : i.ι → ℕ := fun y => (i.test y).2.2
  let E : Fin N → Truncation.EqTest := fun x =>
    ⟨L (gφ i x), test_posG hD hi (gφ i x), fun _ => false, fun _ => false⟩
  have h := (PaperII.Batch6.TruncCodesProof.encTruncCodesM.2 N E R).2.1
  have hcs := code_sum_gen (M := ℕ) (gφ i) L R (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hcs
  have hKS : (KS R i).card = ((Fintype.piFinset fun y => codesAll (L y)).filter
      (fun κ' => ∑ y, (κ' y).ρ ≤ R)).card := rfl
  rw [hKS, ← hcs]
  refine h.trans (le_of_eq ?_)
  congr 2
  exact Equiv.sum_comp (gφ i) (fun y => 2 * Codes.lamW (L y) + 1)

/-- The value of a term with the tests of an index and any coefficient. -/
lemma value_term (hD : 1 ≤ K.D) (c : ℚ) {i : Idx K P n} (hi : Gd b i) :
    c * ((Enc8Trial.tl b i).map Truncation.EqTest.ind).prod * (if Real b i then 1 else 0) =
      c * ∏ p ∈ i.req, (if PrefixOK b i.1.1 p (obsOf P K (i.2 p)) then (1 : ℚ) else 0) := by
  have h1 : (∏ p ∈ i.req, (if PrefixOK b i.1.1 p (obsOf P K (i.2 p)) then (1 : ℚ) else 0)) =
      if ∀ y : i.ι, PT b i.1.1 y.1.1 (i.test y) then 1 else 0 := by
    have h1 : ∀ p ∈ i.req, PrefixOK b i.1.1 p (obsOf P K (i.2 p)) ↔
        ∀ j : Fin (i.ell p), PT b i.1.1 p ((prefTests (obsOf P K (i.2 p))).get j) := by
      intro p _
      rw [prefixOK_iff]
      constructor
      · intro h j; exact h _ (List.get_mem _ _)
      · intro h e he
        obtain ⟨j, rfl⟩ := List.get_of_mem he
        exact h j
    by_cases h : ∀ y : i.ι, PT b i.1.1 y.1.1 (i.test y)
    · rw [if_pos h]
      exact prod_eq_one fun p hp => if_pos ((h1 p hp).2 fun j => h ⟨⟨p, hp⟩, j⟩)
    · rw [if_neg h]; push Not at h
      obtain ⟨⟨⟨p, hp⟩, j⟩, hn⟩ := h
      exact prod_eq_zero hp (if_neg fun h' => hn ((h1 p hp).1 h' j))
  rw [h1]
  by_cases hr : Real b i
  · rw [if_pos hr, mul_one]
    congr 1
    simp only [Enc8Trial.tl, List.map_ofFn, List.prod_ofFn, Function.comp]
    rw [Equiv.prod_comp (gφ i) (fun y => Truncation.EqTest.ind (mkTest b i.1.1 y.1.1 (i.test y)))]
    rw [Finset.prod_congr rfl fun y _ => ind_mkTest (hr y), prod_boole']
  · rw [if_neg hr, mul_zero, if_neg, mul_zero]
    intro h
    exact hr fun y => realT_of_PT (h y) (test_posG hD hi y)

lemma cY_ne_zero (Y : Fin n → Finset (Ps K)) : (cY Y : ℚ) ≠ 0 := by
  unfold cY
  push_cast
  refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
  rw [parC_eq]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))

/-- The truncation of a term with the tests of a realizable index and any coefficient, expanded
into codes. -/
theorem trunc_term (R : ℕ) (c : ℚ) {i : Idx K P n} (hr : Real b i) :
    (⟨c, Enc8Trial.tl b i⟩ : Truncation.EqTerm).trunc R = c * ∑ κ ∈ KS R i,
      (∏ y, (κ y).coef (i.test y).2.2) *
        (if ∀ y, codeChecks b i.1.1 y.1.1 (i.test y) (κ y) then 1 else 0) := by
  have h := trunc_trm (b := b) R hr
  unfold Truncation.EqTerm.trunc trm at h
  unfold Truncation.EqTerm.trunc
  dsimp only at h ⊢
  congr 1
  exact mul_left_cancel₀ (cY_ne_zero i.1.2.2) h

/-- The truncation of a term with the tests of a non-realizable index is `0` on the code tuples
whose checks hold: every code tuple with all checks of a non-realizable index fails. -/
lemma checks_real {R : ℕ} {i : Idx K P n} {κ : i.ι → Codes.Code} (hκ : κ ∈ KS R i)
    (hv : ∀ y, codeChecks b i.1.1 y.1.1 (i.test y) (κ y)) : Real b i := by
  simp only [KS, mem_filter, Fintype.mem_piFinset] at hκ
  exact fun y => realT_of_checks (hv y) (hκ.1 y)

end PaperII.Batch8.G.Enc8Final
