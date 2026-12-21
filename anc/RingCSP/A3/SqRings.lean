module

public import RingCSP.A3.A3Defs

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

theorem sos_all_rings : SosAllRings := by
  intro N r F F' h R _
  have h' := congrArg (MvPolynomial.map (Int.castRingHom R)) h
  simpa [SosIdentity, sqNorms, bilin, map_sum, map_mul, map_pow, MvPolynomial.map_X,
    MvPolynomial.map_C, Finset.sum_mul, Finset.mul_sum] using h'

end RingCSP.A3
