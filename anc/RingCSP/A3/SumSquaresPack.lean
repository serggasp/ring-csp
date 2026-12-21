module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.SumSquares
public import RingCSP.A3.SqRateH

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open RingCSP.Rcsp RingCSP.Rcsp.Pc

theorem thm_sum_squares_pack : ThmSumSquaresPack := by
  obtain ⟨D, hD, hb⟩ := sos_bound_rate
  refine ⟨D, hD, fun lam hlam => ?_⟩
  obtain ⟨F, F', hF⟩ := sumSq_identity lam
  exact ⟨_, F, F', sum_kPc_le_bound lam hlam, hb lam hlam,
    fun R _ => sos_all_rings _ _ F F' hF R, sos_complex _ _ F F' hF⟩

end RingCSP.A3
