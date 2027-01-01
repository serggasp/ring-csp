module

public import RingCSP.Rcsp.SqrtDefs

@[expose] public section

namespace RingCSP.Rcsp

theorem one_le_pcount (n : ℕ) : 1 ≤ pcount n := by
  unfold pcount
  exact Fintype.card_pos

/-- Adding a part `1` to a partition of `n` gives a partition of `n + 1`. -/
private def PartBasic_addOne (n : ℕ) (p : Nat.Partition n) : Nat.Partition (n + 1) where
  parts := 1 ::ₘ p.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.1 hi with rfl | hi
    · exact Nat.one_pos
    · exact p.parts_pos hi
  parts_sum := by
    rw [Multiset.sum_cons, p.parts_sum]
    omega

private theorem PartBasic_addOne_injective (n : ℕ) :
    Function.Injective (PartBasic_addOne n) := by
  intro p q h
  have h' : (1 ::ₘ p.parts) = (1 ::ₘ q.parts) := congrArg Nat.Partition.parts h
  exact Nat.Partition.ext ((Multiset.cons_inj_right 1).1 h')

theorem pcount_mono (n : ℕ) : pcount n ≤ pcount (n + 1) :=
  Fintype.card_le_of_injective _ (PartBasic_addOne_injective n)

theorem pcount_monotone {a b : ℕ} (h : a ≤ b) : pcount a ≤ pcount b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (pcount_mono m)

end RingCSP.Rcsp
