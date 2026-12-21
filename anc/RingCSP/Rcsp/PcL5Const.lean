module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcL4Loc
public import RingCSP.Rcsp.PcL1Series
public import RingCSP.Rcsp.PcO3Comm

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

theorem lconst (μ ν : Multiset ℕ) (hμ : PosParts μ) (hν : PosParts ν) (c : ℚ)
    (hc : LocProp μ ν c) : c = (vop (tpowM μ) (-(ν.sum : ℤ)) (tpowM ν)).coeff 0 := by
  obtain ⟨P, h1, -, -, h4⟩ := hc 0 0
  rw [h4 rfl rfl] at h1
  have hphi := phiP_coeff (tpowM μ) (tpowM ν) ν.sum 0 0 0
  have hm0 : mwt 0 = 0 := by simp [mwt]
  rw [hm0, ← one_def] at hphi
  simp only [Nat.cast_zero, zero_sub, sub_zero, zero_add] at hphi
  rw [vop_tpowM_one ν hν] at hphi
  rw [← hphi]
  have hl : lpz (Finsupp.single 0 c) = HahnSeries.single 0 c := by
    rw [lpz, Finsupp.sum_single_index (by simp)]
  rw [hl] at h1
  have hne : (1 : LaurentSeries ℚ) - zV ≠ 0 := by
    intro h
    have := congrArg (fun f : LaurentSeries ℚ => f.coeff 0) h
    simp [zV] at this
  have hphi' : phiP (tpowM μ) (tpowM ν) ν.sum 0 0 =
      HahnSeries.single 0 c * ((1 : LaurentSeries ℚ) - zV)⁻¹ ^ (μ.sum + ν.sum) := by
    rw [← h1, inv_pow, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hne), one_mul]
  rw [hphi', HahnSeries.coeff_single_mul, sub_zero]
  rcases Nat.eq_zero_or_pos (μ.sum + ν.sum) with h0 | hpos
  · rw [h0]; simp
  · rw [coeff_geom_pow _ hpos]; simp

end RingCSP.Rcsp.Pc
