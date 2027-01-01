module

public import RingCSP.Unif.UOrun

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp

variable {O R : Type} [CommRing R]

private theorem UComb_getLast (env : O → R) (L : List (OInstr O)) (hL : L ≠ []) :
    (orun env L).getLast? = some ((orun env L).getD (L.length - 1) 0) := by
  have h := orun_length env L
  have hpos : 0 < L.length := List.length_pos_iff.mpr hL
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, h]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

private theorem UComb_struct (E : ℕ → ℕ → List (OInstr O)) (isMul : Bool) (a b : ℕ)
    (hne : ∀ k < a, ∀ b, E k b ≠ []) :
    ∀ k, 1 ≤ k → k ≤ a → ∃ Q r, (List.range k).foldl (combStep E isMul b) ([], none) = (Q, some r) ∧
      Q ≠ [] ∧ r = b + Q.length - 1 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro ha
    refine ⟨_, _, rfl, ?_, ?_⟩
    · simpa using hne 0 (by omega) b
    · simp
  | succ k hk ih =>
    intro ha
    obtain ⟨Q, r, hF, hQ, hr⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, hF]
    refine ⟨_, _, rfl, ?_, ?_⟩
    · simp
    · simp; omega

private theorem UComb_run (env : O → R) (E : ℕ → ℕ → List (OInstr O)) (v : ℕ → R) (a : ℕ)
    (hE : ∀ k < a, ∀ P : List (OInstr O), (orun env (P ++ E k P.length)).getLast? = some (v k))
    (hne : ∀ k < a, ∀ b, E k b ≠ []) (isMul : Bool) (P : List (OInstr O)) :
    ∀ k, 1 ≤ k → k ≤ a → ∃ Q r,
      (List.range k).foldl (combStep E isMul P.length) ([], none) = (Q, some r) ∧
      Q ≠ [] ∧ r = P.length + Q.length - 1 ∧
      (orun env (P ++ Q)).getLast? =
        some (if isMul then ∏ i ∈ Finset.range k, v i else ∑ i ∈ Finset.range k, v i) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro ha
    refine ⟨_, _, rfl, ?_, ?_, ?_⟩
    · simpa using hne 0 (by omega) P.length
    · simp
    · have := hE 0 (by omega) P
      cases isMul <;> simpa [combStep] using this
  | succ k hk ih =>
    intro ha
    obtain ⟨Q, r, hF, hQ, hr, hv⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, hF]
    refine ⟨_, _, rfl, ?_, ?_, ?_⟩
    · simp
    · simp; omega
    · have hEk := hE k (by omega) (P ++ Q)
      have hEne := hne k (by omega) ((P ++ Q).length)
      have hQpos : 0 < Q.length := List.length_pos_iff.mpr hQ
      have hEpos : 0 < (E k (P ++ Q).length).length := List.length_pos_iff.mpr hEne
      rw [List.length_append] at hEk hEne hEpos
      rw [← List.append_assoc, ← List.append_assoc, orun_snoc, List.getLast?_append_of_ne_nil _ (by simp)]
      simp only [List.getLast?_singleton, Option.some.injEq]
      rw [UComb_getLast env _ (by simp [hEne]), List.length_append, List.length_append] at hEk
      have hr' : r < (P ++ Q).length := by simp; omega
      have h1 := orun_getD_append env (P ++ Q) (E k (P.length + Q.length)) r hr'
      rw [UComb_getLast env _ (by simp [hQ])] at hv
      simp only [List.length_append] at hv
      have hrr : r = P.length + Q.length - 1 := hr
      cases isMul
      · simp only [Bool.false_eq_true, ↓reduceIte, ostep] at hv ⊢
        rw [h1, ← hrr] at *
        rw [Option.some.injEq] at hv hEk
        rw [Finset.sum_range_succ, hv, ← hEk]
      · simp only [↓reduceIte, ostep] at hv ⊢
        rw [h1, ← hrr] at *
        rw [Option.some.injEq] at hv hEk
        rw [Finset.prod_range_succ, hv, ← hEk]

private theorem UComb_len (E : ℕ → ℕ → List (OInstr O)) (isMul : Bool) (a b : ℕ)
    (hlen : ∀ k < a, ∀ b b', (E k b).length = (E k b').length) (hne : ∀ k < a, ∀ b, E k b ≠ []) :
    ∀ k, 1 ≤ k → k ≤ a → ((List.range k).foldl (combStep E isMul b) ([], none)).1.length =
      (∑ i ∈ Finset.range k, (E i 0).length) + (k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro ha
    simp [combStep, hlen 0 (by omega) b 0]
  | succ k hk ih =>
    intro ha
    obtain ⟨Q, r, hF, hQ, hr⟩ := UComb_struct E isMul a b hne k hk (by omega)
    have ih' := ih (by omega)
    rw [hF] at ih'
    rw [List.range_succ, List.foldl_append, hF]
    simp only [combStep, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    rw [ih', Finset.sum_range_succ, hlen k (by omega) _ 0]
    simp only at ih'
    omega

/-- **E03.** If every child program ends with its value wherever it is placed, the combined
program ends with the sum (`isMul = false`) or the product (`isMul = true`). -/
theorem combine_run (env : O → R) (E : ℕ → ℕ → List (OInstr O)) (v : ℕ → R) (a : ℕ)
    (hE : ∀ k < a, ∀ P : List (OInstr O), (orun env (P ++ E k P.length)).getLast? = some (v k))
    (hne : ∀ k < a, ∀ b, E k b ≠ []) (P : List (OInstr O)) :
    (orun env (P ++ combine E false a P.length)).getLast? = some (∑ k ∈ Finset.range a, v k) ∧
    (orun env (P ++ combine E true a P.length)).getLast? = some (∏ k ∈ Finset.range a, v k) := by
  obtain rfl | ha := Nat.eq_zero_or_pos a
  · simp only [combine, List.range_zero, List.foldl_nil, Finset.sum_range_zero,
      Finset.prod_range_zero, orun_snoc]
    simp [ostep]
  · obtain ⟨Q, r, hF, -, -, hv⟩ := UComb_run env E v a hE hne false P a ha le_rfl
    obtain ⟨Q', r', hF', -, -, hv'⟩ := UComb_run env E v a hE hne true P a ha le_rfl
    refine ⟨?_, ?_⟩
    · simp only [combine, hF]; simpa using hv
    · simp only [combine, hF']; simpa using hv'

/-- **E03.** The length of a combined program. -/
theorem combine_length (E : ℕ → ℕ → List (OInstr O)) (isMul : Bool) (a b : ℕ)
    (hlen : ∀ k < a, ∀ b b', (E k b).length = (E k b').length) (hne : ∀ k < a, ∀ b, E k b ≠ []) :
    (combine E isMul a b).length =
      if a = 0 then 1 else (∑ k ∈ Finset.range a, (E k 0).length) + (a - 1) := by
  split_ifs with ha
  · subst ha; simp [combine]
  · obtain ⟨Q, r, hF, -, -⟩ := UComb_struct E isMul a b hne a (by omega) le_rfl
    have := UComb_len E isMul a b hlen hne a (by omega) le_rfl
    rw [hF] at this
    simp only [combine, hF]
    exact this

/-- **E03.** Never empty. -/
theorem combine_ne_nil (E : ℕ → ℕ → List (OInstr O)) (isMul : Bool) (a b : ℕ)
    (hne : ∀ k < a, ∀ b, E k b ≠ []) : combine E isMul a b ≠ [] := by
  obtain rfl | ha := Nat.eq_zero_or_pos a
  · simp [combine]
  · obtain ⟨Q, r, hF, hQ, -⟩ := UComb_struct E isMul a b hne a ha le_rfl
    simp only [combine, hF]
    exact hQ

end RingCSP.Unif
