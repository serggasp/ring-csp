module

public import RingCSP.Front.PolyTDefs
public import ToTuring.Lib.Nat1
public import ToTuring.Lib.Bool

@[expose] public section

namespace RingCSP.Front

open Groundwork

/-- **F05.** -/
theorem natWord_zero : RingCSPSpec.natWord 0 = [] := by
  simp [RingCSPSpec.natWord]

/-- **F05.** -/
theorem natWord_eq_nil_iff (N : ℕ) : RingCSPSpec.natWord N = [] ↔ N = 0 := by
  constructor
  · intro h
    exact PolyT.eq_zero_of_bits_eq_nil h
  · rintro rfl
    simp [RingCSPSpec.natWord]

/-- **F05.** -/
theorem natWord_polyT : PolyT RingCSPSpec.natWord :=
  PolyT.bits (PolyT.id' (α := ℕ))

/-- **F05.** -/
theorem ethOut_eq_nil_iff (N : ℕ) : ethOut N = [] ↔ N ≠ 0 := by
  unfold ethOut
  by_cases h : N = 0 <;> simp [h]

/-- **F05.** -/
theorem ethOut_polyT : PolyT ethOut :=
  PolyT.ite' (c := fun N : ℕ => N = 0) (PolyT.decide_eq (PolyT.id' (α := ℕ)) (PolyT.const (α := ℕ) 0))
    (PolyT.const (α := ℕ) [true]) (PolyT.const (α := ℕ) [])

end RingCSP.Front
