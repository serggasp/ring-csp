module

public import RingCSP.A3.A3Defs

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

variable {S : Shape} (h2 : ∀ x, S.dom x = 2)
include h2

theorem width_bool (x : Fin S.n) : S.width x = 1 := by
  unfold Shape.width
  rw [h2 x]
  norm_num

theorem cwidth_bool (c : Fin S.m) : S.cwidth c = (S.scope c).card := by
  unfold Shape.cwidth
  simp only [width_bool h2, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem totalWidth_bool : S.totalWidth = ((∑ j, (S.scope j).card : ℕ) : ℝ) := by
  unfold Shape.totalWidth
  simp only [cwidth_bool h2, Nat.cast_sum]

theorem maxWidth_le_bool (hm : 0 < S.m) (b : ℝ) (hb : ∀ j, ((S.scope j).card : ℝ) ≤ b) :
    S.maxWidth ≤ b := by
  have : Nonempty (Fin S.m) := ⟨⟨0, hm⟩⟩
  unfold Shape.maxWidth
  apply ciSup_le
  intro c
  rw [cwidth_bool h2]
  exact hb c

theorem one_le_maxWidth_bool (hS : S.Reduced) : 1 ≤ S.maxWidth := by
  obtain ⟨hm, hne, -, -⟩ := hS
  let c : Fin S.m := ⟨0, hm⟩
  have h1 : (1 : ℝ) ≤ S.cwidth c := by
    rw [cwidth_bool h2]
    exact Nat.one_le_cast.mpr (Finset.card_pos.mpr (hne c))
  exact le_trans h1 (le_ciSup (f := fun c => S.cwidth c) (Finite.bddAbove_range _) c)

end RingCSP.A3
