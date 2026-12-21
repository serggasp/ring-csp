module

public import RingCSP.SumSq2.Polylog2
public import RingCSP.SumSq2.AllN

@[expose] public section

namespace RingCSP.SumSq2

open RingCSPSpecA3 RingCSPSpecSumSquares2

/-- `thm:sum-squares`(`it:sos-poly`): `r = O(N^{√2} (log₂ N + 2)^{2+2√2})`, `N = 2^λ`. -/
theorem thm_sum_squares_polylog2 : ThmSumSquaresPolylog2 := by
  refine ⟨polyC 1 300000, ?_, thm_sum_squares_polylog2_explicit⟩
  unfold polyC
  have hK : 0 < polyK 1 300000 := by unfold polyK; positivity
  have := Real.rpow_pos_of_pos hK (2 + Real.sqrt 2 * 1)
  positivity

example : ThmSumSquaresPolylog2Explicit := thm_sum_squares_polylog2_explicit
example : ThmSumSquaresPolylog2 := thm_sum_squares_polylog2
example : ThmSumSquaresAllN := thm_sum_squares_all_n

end RingCSP.SumSq2
