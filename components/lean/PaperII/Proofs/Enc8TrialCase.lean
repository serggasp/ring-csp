/-
Paper II, Appendix A, Part G, `enc:trial-sum` (support): validity, case and coefficient of the
trial term of an index and a code tuple.
-/
import PaperII.Proofs.Enc8TrialTerms

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.Enc8Trial

open PaperII.Batch8.G Finset PaperII.Batch6

open Classical

variable {K : KeyData} {P : GParams} {ctr : ℕ} {b : ExtBranch K} {S : List (Row K)}

lemma list_sum_ofFn_zip' {α β : Type} {M : Type} [AddCommMonoid M] (l : List α) {n : ℕ}
    (hn : l.length = n) (g : Fin n → β) (F : α × β → M) :
    ((l.zip (List.ofFn g)).map F).sum = ∑ j : Fin n, F (l.get ⟨j, by omega⟩, g j) := by
  subst hn; exact list_sum_ofFn_zip l g F

lemma list_prod_ofFn_zip' {α β : Type} {M : Type} [CommMonoid M] (l : List α) {n : ℕ}
    (hn : l.length = n) (g : Fin n → β) (F : α × β → M) :
    ((l.zip (List.ofFn g)).map F).prod = ∏ j : Fin n, F (l.get ⟨j, by omega⟩, g j) := by
  subst hn; exact list_prod_ofFn_zip l g F

/-- The sign of a code. -/
def sgnC (κ : Codes.Code) : ℤ := if κ.plus then 1 else -1

/-- The parity coefficient of a choice `(Y_k)`. -/
def cY {n : ℕ} (Y : Fin n → Finset (Ps K)) : ℤ := ∏ k, parC (Y k).card

lemma replay_of_idx (hTr : TrBound K P ctr) {i : Idx K P S.length} (hi : i ∈ idxs P ctr b S)
    {p : Ps K} (hp : p ∈ i.req) :
    ∃ obs bits, replay P K (checkProg P) (i.2 p) = some (obs, bits) ∧ LocCons b i.1.1 p obs :=
  ((mem_idxs hTr).1 hi).2.2.2.2.2.1 p hp

lemma tests_mk (hTr : TrBound K P ctr) {i : Idx K P S.length} (hi : i ∈ idxs P ctr b S)
    (κ : i.ι → Codes.Code) {p : Ps K} (h : p ∈ (mk i κ).Req) :
    (mk i κ).tests p h = (prefTests (obsOf P K (i.2 p))).zip (List.ofFn fun j => κ ⟨⟨p, h⟩, j⟩) := by
  obtain ⟨obs, bits, hrep, -⟩ := replay_of_idx hTr hi h
  unfold TrialTerm.tests
  simp only [mk]
  rw [hrep]
  dsimp only
  rw [obsOf_eq hrep]

lemma valid_mk (hTr : TrBound K P ctr) {i : Idx K P S.length} (hi : i ∈ idxs P ctr b S)
    (κ : i.ι → Codes.Code) :
    (mk i κ).Valid b ↔ ∀ y : i.ι, codeChecks b i.1.1 y.1.1 (i.test y) (κ y) := by
  constructor
  · intro hv y
    obtain ⟨⟨p, h⟩, j⟩ := y
    obtain ⟨obs, bits, hrep, -⟩ := replay_of_idx hTr hi h
    have hO : obsOf P K (i.2 p) = obs := obsOf_eq hrep
    have hj : (j : ℕ) < (prefTests obs).length := by
      have := j.2; simp only [Idx.ell, hO] at this; exact this
    have := hv p h obs bits hrep ⟨j, hj⟩ (κ ⟨⟨p, h⟩, j⟩) (by
      simp only [mk, List.getElem?_ofFn]; rw [dif_pos j.2])
    have e : i.test ⟨⟨p, h⟩, j⟩ = (prefTests obs).get ⟨j, hj⟩ :=
      get_eq_of_eq (congrArg prefTests hO) rfl
    rw [e]; exact this
  · intro hv p h obs bits hrep j κ' hj
    have hO : obsOf P K (i.2 p) = obs := obsOf_eq hrep
    have hj' : (j : ℕ) < i.ell p := by simp only [Idx.ell, hO]; exact j.2
    simp only [mk, List.getElem?_ofFn] at hj
    rw [dif_pos hj'] at hj
    cases hj
    have := hv ⟨⟨p, h⟩, ⟨j, hj'⟩⟩
    have e : i.test ⟨⟨p, h⟩, ⟨j, hj'⟩⟩ = (prefTests obs).get j :=
      get_eq_of_eq (congrArg prefTests hO) rfl
    rw [e] at this; exact this

lemma case_mk (hTr : TrBound K P ctr) {i : Idx K P S.length} (hi : i ∈ idxs P ctr b S)
    (κ : i.ι → Codes.Code) :
    (mk i κ).case = ((∏ k, (-1 : ℤ) ^ (i.1.2.2 k).card) * ∏ y, sgnC (κ y),
      ((∑ y, PaperII.Batch7.PF.cexp (i.test y).2.2 (κ y) : ℕ) : ℤ) -
        ∑ k, (((i.1.2.2 k).card - 1 : ℕ) : ℤ)) := by
  unfold TrialTerm.case
  simp only [Prod.mk.injEq]
  constructor
  · congr 1
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [tests_mk hTr hi κ p.2]
    exact (list_prod_ofFn_zip' _ rfl _ _).trans rfl
  · congr 1
    rw [Nat.cast_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [tests_mk hTr hi κ p.2]
    exact (congrArg (Nat.cast : ℕ → ℤ) ((list_sum_ofFn_zip' _ rfl _ _).trans rfl)).trans (Nat.cast_sum _ _)

lemma parC_eq (k : ℕ) : (parC k : ℚ) = (-1) ^ k * 2 ^ (k - 1) := by
  unfold parC; split_ifs with h
  · subst h; simp
  · push_cast; rfl

/-- The coefficient `σ 2^{-E}` of the case of `mk i κ` is the parity coefficient times the code
coefficients. -/
lemma coef_case (hTr : TrBound K P ctr) {i : Idx K P S.length} (hi : i ∈ idxs P ctr b S)
    (κ : i.ι → Codes.Code) :
    ((mk i κ).case.1 : ℚ) * (2 : ℚ) ^ (-(mk i κ).case.2) =
      (cY i.1.2.2 : ℚ) * ∏ y, (κ y).coef (i.test y).2.2 := by
  rw [case_mk hTr hi κ]
  dsimp only
  rw [neg_sub, zpow_sub₀ (by norm_num), ← Nat.cast_sum, zpow_natCast, zpow_natCast,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  simp only [PaperII.Batch7.Proofs.coef_eq, cY, Finset.prod_mul_distrib]
  push_cast
  simp only [parC_eq, Finset.prod_mul_distrib]
  have h1 : ∀ y, ((sgnC (κ y) : ℤ) : ℚ) = if (κ y).plus then 1 else -1 := fun y => by
    unfold sgnC; split_ifs <;> simp
  simp only [h1, one_div, inv_pow, Finset.prod_inv_distrib]
  have hp : (∏ y, (2 : ℚ) ^ PaperII.Batch7.PF.cexp (i.test y).2.2 (κ y)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun _ _ => by positivity
  field_simp

end PaperII.Batch8.G.Enc8Trial

#print axioms PaperII.Batch8.G.Enc8Trial.valid_mk
#print axioms PaperII.Batch8.G.Enc8Trial.coef_case
