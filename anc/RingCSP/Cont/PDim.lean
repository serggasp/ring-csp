module

public import RingCSP.Cont.PDefs

@[expose] public section

namespace RingCSP.Cont.Pack

open Finset

theorem homog_finiteDimensional (K : Type) [Field K] (q p : ℕ) :
    FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin (q + 1)) K p) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg _ _ p)

theorem finrank_homog (K : Type) [Field K] (q p : ℕ) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (q + 1)) K p) = (p + q).choose p := by
  classical
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
    (AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K)
      {d : Fin (q + 1) →₀ ℕ | d.degree = p}).finrank_eq]
  have hs : {d : Fin (q + 1) →₀ ℕ | d.degree = p} =
      ((univ : Finset (Fin (q + 1))).finsuppAntidiag p : Set _) := by
    ext d; simp [mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [hs, Module.finrank_finsupp_self]
  simp only [Finset.coe_sort_coe, Fintype.card_coe, card_finsuppAntidiag_nat_eq_choose]
  simp [Nat.add_comm]

end RingCSP.Cont.Pack
