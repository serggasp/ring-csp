module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.NecLower

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

private theorem necLowerW_maxWidth (d : ℕ) (hd : 0 < d) :
    (oneVarShape d hd).maxWidth = Real.logb 2 d := by
  have : Unique (Fin (oneVarShape d hd).m) := inferInstanceAs (Unique (Fin 1))
  rw [Shape.maxWidth, ciSup_unique]
  simp [Shape.cwidth, Shape.width, oneVarShape]

theorem rem_necessary_lower_w : RemNecessaryLowerW := by
  intro R _ _ B P hP
  have hmw : (oneVarShape (2 ^ B) (Nat.two_pow_pos B)).maxWidth = B := by
    rw [necLowerW_maxWidth]; push_cast; rw [Real.logb_pow]; simp
  refine ⟨hmw, ?_⟩
  rw [hmw, Real.rpow_natCast]
  have := (rem_necessary_lower R (2 ^ B) (Nat.two_pow_pos B) P hP).2
  exact_mod_cast this

end RingCSP.A3
