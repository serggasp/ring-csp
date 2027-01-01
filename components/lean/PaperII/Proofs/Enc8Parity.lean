/-
Paper II, Appendix A, Part G: proof of `enc:parity` (`PaperII.Batch8.G.ParityM`).
-/
import PaperII.Spec.Batch8b

namespace PaperII.Batch8

namespace G

open Finset

namespace Enc8Parity

/-- `Σ_{Y ⊆ T} (-2)^{|Y|} = (-1)^{|T|}`. -/
lemma sum_neg_two_pow {α : Type} [DecidableEq α] (T : Finset α) :
    ∑ Y ∈ T.powerset, (-2 : ℤ) ^ Y.card = (-1) ^ T.card := by
  have := Finset.prod_add (fun _ : α => (-2 : ℤ)) (fun _ => (1 : ℤ)) T
  simp only [prod_const, one_pow, mul_one] at this
  rw [← this]; norm_num

/-- The parity identity for one row, with the indicator set `T`. -/
lemma parity_one {α : Type} [DecidableEq α] (T : Finset α) :
    (if Even T.card then (1 : ℤ) else 0) =
      1 + ∑ Y ∈ T.powerset.filter (fun Y => Y.Nonempty), (-1) ^ Y.card * 2 ^ (Y.card - 1) := by
  have h2 : 2 * ∑ Y ∈ T.powerset.filter (fun Y => Y.Nonempty), (-1 : ℤ) ^ Y.card * 2 ^ (Y.card - 1)
      = (-1) ^ T.card - 1 := by
    rw [mul_sum]
    have : ∀ Y ∈ T.powerset.filter (fun Y => Y.Nonempty),
        2 * ((-1 : ℤ) ^ Y.card * 2 ^ (Y.card - 1)) = (-2) ^ Y.card := by
      intro Y hY
      have hc : 0 < Y.card := card_pos.mpr (mem_filter.mp hY).2
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
      rw [hk, Nat.succ_sub_one, show (-2 : ℤ) = (-1) * 2 by norm_num, mul_pow, pow_succ, pow_succ]
      ring
    rw [sum_congr rfl this, ← sum_neg_two_pow T]
    rw [← sum_filter_add_sum_filter_not T.powerset (fun Y => Y.Nonempty)]
    have h0 : T.powerset.filter (fun Y => ¬ Y.Nonempty) = {∅} := by
      ext Y
      simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨empty_subset _, rfl⟩
    rw [h0, sum_singleton]; simp
  rcases Nat.even_or_odd T.card with he | ho
  · rw [if_pos he]; rw [he.neg_one_pow] at h2; linarith
  · rw [if_neg (Nat.not_even_iff_odd.mpr ho)]; rw [ho.neg_one_pow] at h2; linarith

lemma parity_row {α : Type} [DecidableEq α] (z : α → Bool) (ς : Finset α) :
    (if Even ((ς.filter fun p => z p = true).card) then (1 : ℤ) else 0) =
      1 + ∑ Y ∈ ς.powerset.filter (fun Y => Y.Nonempty),
        (-1) ^ Y.card * 2 ^ (Y.card - 1) * ∏ p ∈ Y, (if z p then (1 : ℤ) else 0) := by
  rw [parity_one]
  congr 1
  simp only [prod_boole, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext Y
  simp only [mem_filter, mem_powerset, subset_iff]
  aesop

/-- The row identity with `parC`, summed over all subsets. -/
lemma parity_row_parC {α : Type} [DecidableEq α] (z : α → Bool) (ς : Finset α) :
    (if Even ((ς.filter fun p => z p = true).card) then (1 : ℤ) else 0) =
      ∑ Y ∈ ς.powerset, parC Y.card * ∏ p ∈ Y, (if z p then (1 : ℤ) else 0) := by
  have h0 : ς.powerset.filter (fun Y => ¬ Y.Nonempty) = {∅} := by
    ext Y
    simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨empty_subset _, rfl⟩
  rw [parity_row, ← sum_filter_add_sum_filter_not ς.powerset (fun Y => Y.Nonempty), h0,
    sum_singleton, add_comm]
  congr 1
  all_goals first
    | simp [parC]; done
    | (apply sum_congr rfl
       intro Y hY
       have hc : Y.card ≠ 0 := (card_pos.mpr (mem_filter.mp hY).2).ne'
       simp [parC, hc])

lemma abs_parC (k : ℕ) : |parC k| = 2 ^ (k - 1) := by
  unfold parC
  split_ifs with h
  · subst h; simp
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_two]

end Enc8Parity

open Enc8Parity in
/-- **enc:parity** (`ParityM`). -/
theorem parityM : ParityM := by
  intro α _ _ z
  refine ⟨parity_row z, fun S => ⟨?_, fun Y => ?_⟩⟩
  · conv_lhs => rw [← List.ofFn_get S]
    rw [List.map_ofFn, List.prod_ofFn]
    simp only [Function.comp_apply]
    simp_rw [parity_row_parC]
    rw [prod_univ_sum]
  · have habs : |∏ k, parC (Y k).card| = 2 ^ (∑ k, ((Y k).card - 1)) := by
      rw [abs_prod]
      simp_rw [abs_parC]
      rw [prod_pow_eq_pow_sum]
    refine ⟨habs, fun hle => ?_⟩
    rw [← dvd_abs, habs]
    apply pow_dvd_pow
    have : ∑ k : Fin S.length, (Y k).card ≤ ∑ k : Fin S.length, ((Y k).card - 1) + S.length := by
      have h1 : ∑ k : Fin S.length, (Y k).card ≤ ∑ k : Fin S.length, (((Y k).card - 1) + 1) :=
        sum_le_sum fun k _ => by omega
      rw [sum_add_distrib] at h1
      simpa using h1
    omega

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.parityM
