module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.NecLower

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

private theorem necLowerC_cwidth (c : Fin (oneVarShape 2 two_pos).m) :
    (oneVarShape 2 two_pos).cwidth c = 1 := by
  simp [Shape.cwidth, Shape.width, oneVarShape]

theorem rem_necessary_lower_c : RemNecessaryLowerC := by
  intro ε C A hA
  have hred : (oneVarShape 2 two_pos).Reduced := by
    refine ⟨by simp [oneVarShape], fun c => ?_, fun x => le_refl _,
      fun x => ⟨⟨0, by simp [oneVarShape]⟩, Finset.mem_univ _⟩⟩
    exact ⟨⟨0, by simp [oneVarShape]⟩, Finset.mem_univ _⟩
  have hU : Unique (Fin (oneVarShape 2 two_pos).m) := inferInstanceAs (Unique (Fin 1))
  have hmw : (oneVarShape 2 two_pos).maxWidth = 1 := by
    rw [Shape.maxWidth, ciSup_unique, necLowerC_cwidth]
  have htw : (oneVarShape 2 two_pos).totalWidth = 1 := by
    rw [Shape.totalWidth, Fintype.sum_unique, necLowerC_cwidth]
  obtain ⟨hlen, hcomp⟩ := hA (oneVarShape 2 two_pos) hred
  rw [hmw, htw, Real.rpow_one, mul_one] at hlen
  have h2 : (2 : ℝ) ≤ (A (oneVarShape 2 two_pos)).length := by
    exact_mod_cast (rem_necessary_lower ℤ 2 two_pos (A (oneVarShape 2 two_pos)) (hcomp ℤ)).2
  have hpos : (0 : ℝ) < 2 ^ ε := by positivity
  rw [Real.rpow_sub two_pos, Real.rpow_one, div_le_iff₀ hpos]
  linarith

end RingCSP.A3
