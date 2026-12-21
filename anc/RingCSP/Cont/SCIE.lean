module

public import RingCSP.Cont.SCDefs

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpecCont RingCSP.Cont

private theorem pyCoeff_eq (w : ℕ → ℕ) (l : List ℕ) (hl : l.Nodup) (r a : ℕ) :
    pyCoeff w l r a = ∑ t ∈ l.toFinset.powerset,
      (if t.card = r ∧ setWt w t = a then 1 else 0) := by
  induction l generalizing r a with
  | nil =>
    simp only [pyCoeff, List.toFinset_nil, powerset_empty, sum_singleton, card_empty, setWt,
      sum_empty]
    simp only [eq_comm]
  | cons j js ih =>
    have hj : j ∉ js.toFinset := by simpa using (List.nodup_cons.mp hl).1
    have hjs := (List.nodup_cons.mp hl).2
    rw [List.toFinset_cons, Finset.sum_powerset_insert hj, pyCoeff, ih hjs]
    congr 1
    have key : ∀ t ∈ js.toFinset.powerset, (#(insert j t) = r ∧ setWt w (insert j t) = a) ↔
        (1 ≤ r ∧ w j ≤ a) ∧ (#t = r - 1 ∧ setWt w t = a - w j) := by
      intro t ht
      have hjt : j ∉ t := fun h => hj (mem_powerset.mp ht h)
      rw [card_insert_of_notMem hjt, setWt, sum_insert hjt, ← setWt]
      omega
    split_ifs with h
    · rw [ih hjs]
      refine sum_congr rfl fun t ht => ?_
      simp only [key t ht, h, true_and]
    · refine (sum_eq_zero fun t ht => ?_).symm
      simp only [key t ht, h, false_and, ite_false]

theorem ieCountZ_eq (I : SCInst) (J Y : Finset ℕ) (r a : ℕ) :
    ieCountZ I J Y r a = ((J.powerset.filter fun J' =>
      J'.card = r ∧ setWt I.wtOf J' = a ∧ Y ⊆ unionOf I J').card : ℤ) := by
  have hJZ : ∀ Z : Finset ℕ, (J.filter fun j => Disjoint (I.setOf j) Z).powerset =
      J.powerset.filter fun t => Disjoint (unionOf I t) Z := by
    intro Z
    ext t
    simp only [mem_powerset, mem_filter, unionOf, disjoint_biUnion_left, subset_iff]
    constructor
    · intro h
      exact ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩
    · rintro ⟨h1, h2⟩ x hx
      exact ⟨h1 hx, h2 x hx⟩
  have hYZ : ∀ t : Finset ℕ, Y.powerset.filter (fun Z => Disjoint (unionOf I t) Z) =
      (Y \ unionOf I t).powerset := by
    intro t
    ext Z
    simp only [mem_filter, mem_powerset, subset_sdiff, disjoint_comm]
  unfold ieCountZ
  simp_rw [pyCoeff_eq _ _ (sort_nodup _ _), sort_toFinset, hJZ, sum_filter, Nat.cast_sum,
    mul_sum]
  rw [sum_comm]
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun t ht => ?_
  have : ∀ Z : Finset ℕ, ((-1 : ℤ) ^ #Z * ((if Disjoint (unionOf I t) Z then
      (if #t = r ∧ setWt I.wtOf t = a then 1 else 0 : ℕ) else 0 : ℕ) : ℤ)) =
      (if #t = r ∧ setWt I.wtOf t = a then 1 else 0 : ℤ) *
        (if Disjoint (unionOf I t) Z then (-1 : ℤ) ^ #Z else 0) := by
    intro Z
    split_ifs <;> simp
  simp_rw [this, ← mul_sum, ← sum_filter, hYZ, sum_powerset_neg_one_pow_card, sdiff_eq_empty_iff_subset]
  split_ifs <;> simp_all

end RingCSP.Cont.SC
