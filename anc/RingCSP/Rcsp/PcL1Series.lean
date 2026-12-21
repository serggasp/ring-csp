module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcO1Vop

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private theorem PcL1Series_coeff_ofPS (f : PowerSeries ℚ) (i : ℤ) :
    (HahnSeries.ofPowerSeries ℤ ℚ f).coeff i =
      if 0 ≤ i then PowerSeries.coeff i.toNat f else 0 := by
  have := PowerSeries.coeff_coe (f := f) i
  rw [this]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · rw [show i.natAbs = i.toNat by omega]
  · omega

private theorem PcL1Series_mono_mem (σ' : ℕ →₀ ℕ) : monomial σ' (1 : ℚ) ∈ VE (mwt σ') := by
  rw [VE, mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_monomial _ _ _ rfl

theorem phiP_coeff (a b : V) (h : ℕ) (σ σ' : ℕ →₀ ℕ) (k : ℤ) :
    (phiP a b h σ σ').coeff k =
      (vop a ((mwt σ : ℤ) - mwt σ' - h - k) (vop b (k + h) (monomial σ' 1))).coeff σ := by
  rw [phiP, HahnSeries.coeff_single_mul, one_mul, PcL1Series_coeff_ofPS]
  split_ifs with hk
  · rw [PowerSeries.coeff_mk, cP]
    have e : (((k - -((mwt σ' : ℤ) + h)).toNat : ℕ) : ℤ) = k + mwt σ' + h := by
      rw [Int.toNat_of_nonneg hk]; ring
    rw [e, show (mwt σ : ℤ) - (k + mwt σ' + h) = (mwt σ : ℤ) - mwt σ' - h - k by ring,
      show (mwt σ : ℤ) - mwt σ' - ((mwt σ : ℤ) - mwt σ' - h - k) = k + h by ring]
  · rw [vop_eq_zero b (k + h) (mwt σ') _ (PcL1Series_mono_mem σ') (by omega)]
    simp

theorem phiM_coeff (a b : V) (h : ℕ) (σ σ' : ℕ →₀ ℕ) (k : ℤ) :
    (phiM a b h σ σ').coeff k =
      (vop b ((h : ℤ) - k) (vop a (k + mwt σ - mwt σ' - h) (monomial σ' 1))).coeff σ := by
  rw [phiM, HahnSeries.coeff_single_mul, one_mul, PcL1Series_coeff_ofPS]
  split_ifs with hk
  · rw [PowerSeries.coeff_mk, cM]
    have e : (((k - ((h : ℤ) - mwt σ)).toNat : ℕ) : ℤ) = k - h + mwt σ := by
      rw [Int.toNat_of_nonneg hk]; ring
    rw [e, show k - h + (mwt σ : ℤ) - mwt σ' = k + mwt σ - mwt σ' - h by ring,
      show (mwt σ : ℤ) - mwt σ' - (k + mwt σ - mwt σ' - h) = h - k by ring]
  · rw [vop_eq_zero a _ (mwt σ') _ (PcL1Series_mono_mem σ') (by omega)]
    simp

private theorem PcL1Series_inv : ((1 : LaurentSeries ℚ) - zV)⁻¹ =
    HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk 1) := by
  have h1 : (1 : LaurentSeries ℚ) - zV = HahnSeries.ofPowerSeries ℤ ℚ (1 - PowerSeries.X) := by
    rw [map_sub, map_one, HahnSeries.ofPowerSeries_X, zV]
  rw [h1, inv_eq_of_mul_eq_one_right]
  rw [← map_mul, mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one, map_one]

private theorem PcL1Series_pow (m : ℕ) (hm : 1 ≤ m) :
    (PowerSeries.mk 1 : PowerSeries ℚ) ^ m =
      PowerSeries.mk fun n => ((n + m - 1).choose (m - 1) : ℚ) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  rw [PowerSeries.mk_one_pow_eq_mk_choose_add]
  ext n
  simp only [PowerSeries.coeff_mk]
  congr 2
  omega

theorem coeff_geom_pow (m : ℕ) (hm : 1 ≤ m) (q : ℤ) :
    (((1 : LaurentSeries ℚ) - zV)⁻¹ ^ m).coeff q =
      if 0 ≤ q then ((q.toNat + m - 1).choose (m - 1) : ℚ) else 0 := by
  rw [PcL1Series_inv, ← map_pow, PcL1Series_pow m hm, PcL1Series_coeff_ofPS]
  split_ifs
  · simp [PowerSeries.coeff_mk]
  · rfl

theorem coeff_epsM_pow (m : ℕ) (hm : 1 ≤ m) (q : ℤ) :
    ((-zV * ((1 : LaurentSeries ℚ) - zV)⁻¹) ^ m).coeff q =
      if (m : ℤ) ≤ q then (-1 : ℚ) ^ m * ((q.toNat - 1).choose (m - 1) : ℚ) else 0 := by
  have hz : -zV = HahnSeries.ofPowerSeries ℤ ℚ (-PowerSeries.X) := by
    rw [map_neg, HahnSeries.ofPowerSeries_X, zV]
  rw [PcL1Series_inv, hz, ← map_mul, ← map_pow, mul_pow, neg_pow, mul_assoc,
    PcL1Series_pow m hm, PcL1Series_coeff_ofPS]
  rw [show ((-1 : PowerSeries ℚ)) ^ m = PowerSeries.C ((-1 : ℚ) ^ m) by simp,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  split_ifs with h1 h2 h2 h3 h3 <;>
    first
    | omega
    | rfl
    | rw [show q.toNat - m + m - 1 = q.toNat - 1 by omega]
    | simp

end RingCSP.Rcsp.Pc
