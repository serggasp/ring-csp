module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.SosPolylogOfU
public import RingCSP.A3.PartLowerThm

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

theorem thm_sum_squares_polylog : ThmSumSquaresPolylog := by
  intro lam hlam
  obtain ⟨r, F, F', hF, hr⟩ :=
    sos_polylog_of 2 (2 ^ 12) (by norm_num) (by norm_num) thm_part_lower lam hlam
  refine ⟨r, F, F', hF, hr.trans (le_of_eq ?_)⟩
  congr 2; ring

end RingCSP.A3
