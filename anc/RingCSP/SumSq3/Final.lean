module

public import RingCSP.SumSq3.Polylog3
public import RingCSP.SumSq3.AllN3

@[expose] public section

namespace RingCSP.SumSq3

open RingCSPSpecA3 RingCSPSpecSumSquares3

/-- `thm:sum-squares`(`it:sos-poly`): `r = O(N^{√2} (log₂ N + 2)^{1+2√2})`, `N = 2^λ`. -/
theorem thm_sum_squares_polylog3 : ThmSumSquaresPolylog3 :=
  ⟨polyC3, polyC3_pos, thm_sum_squares_polylog3_explicit⟩

example : ThmSumSquaresPolylog3 := thm_sum_squares_polylog3
example : ThmSumSquaresAllN3 := thm_sum_squares_all_n3

end RingCSP.SumSq3
