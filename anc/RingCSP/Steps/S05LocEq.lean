module

public import RingCSP.SpecSteps
public import RingCSP.Rcsp.PcL4Loc
public import RingCSP.Rcsp.PcL5Const

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc

private theorem S05_pow_coeff (e : ℤ) (H : ℕ) (f : LaurentSeries ℚ) (k : ℤ) :
    ((1 - HahnSeries.single e (1:ℚ)) ^ H * f).coeff k =
      ∑ i ∈ Finset.range (H + 1), (-1 : ℚ) ^ i * (H.choose i : ℚ) * f.coeff (k - i * e) := by
  have hy : (1 - HahnSeries.single e (1:ℚ)) = HahnSeries.single e (-1 : ℚ) + 1 := by
    rw [HahnSeries.single_neg]; abel
  rw [hy, add_pow, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, HahnSeries.single_pow, ← map_natCast (HahnSeries.C (Γ := ℤ) (R := ℚ)),
    HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, HahnSeries.coeff_single_mul]
  simp

private theorem S05_lpz_coeff (P : ℤ →₀ ℚ) (n : ℤ) : (lpz P).coeff n = P n := by
  classical
  rw [lpz, Finsupp.sum, HahnSeries.coeff_sum]
  have : ∀ x ∈ P.support, (HahnSeries.single x (P x)).coeff n = if n = x then P x else 0 :=
    fun x _ => by rw [HahnSeries.coeff_single]; congr 1
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

private theorem S05_lpw_coeff (P : ℤ →₀ ℚ) (n : ℤ) : (lpw P).coeff n = P (-n) := by
  classical
  rw [lpw, Finsupp.sum, HahnSeries.coeff_sum]
  have : ∀ x ∈ P.support, (HahnSeries.single (-x) (P x)).coeff n = if -n = x then P x else 0 := by
    intro x _
    rw [HahnSeries.coeff_single]
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

private theorem S05_mono_mem (σ' : ℕ →₀ ℕ) : monomial σ' (1 : ℚ) ∈ VE (mwt σ') := by
  rw [VE, mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_monomial _ _ _ rfl

/-- Homogeneity: a matrix element of `a[r₁] b[r₂]` between monomials vanishes unless the
weights match. -/
private theorem S05_coeff_zero (a b : V) (r1 r2 : ℤ) (σ σ' : ℕ →₀ ℕ)
    (h : (mwt σ : ℤ) ≠ mwt σ' + r1 + r2) :
    (vop a r1 (vop b r2 (monomial σ' 1))).coeff σ = 0 := by
  by_cases h2 : (mwt σ' : ℤ) + r2 < 0
  · rw [vop_eq_zero b r2 _ _ (S05_mono_mem σ') h2, map_zero]; rfl
  have hg := vop_mem_VE b r2 _ _ (S05_mono_mem σ') (by omega)
  by_cases h1 : (((mwt σ' : ℤ) + r2).toNat : ℤ) + r1 < 0
  · rw [vop_eq_zero a r1 _ _ hg h1]; rfl
  have hf := vop_mem_VE a r1 _ _ hg (by omega)
  rw [VE, mem_weightedHomogeneousSubmodule] at hf
  by_contra hne
  have := hf hne
  have hm : (mwt σ : ℤ) = ((((mwt σ' : ℤ) + r2).toNat : ℤ) + r1).toNat := by
    rw [← this]; rfl
  omega

/-- The matrix element of `locL` between monomials is a coefficient of `(1-z)^N φ₊`. -/
private theorem S05_locL_coeff (N : ℕ) (a : V) (h' : ℕ) (b : V) (h : ℕ) (hN : N = h' + h)
    (P Q : ℤ) (σ σ' : ℕ →₀ ℕ) (hPQ : P + Q = (mwt σ : ℤ) - mwt σ') :
    (locL N a h' b h P Q (monomial σ' 1)).coeff σ =
      ((1 - zV) ^ N * phiP a b h σ σ').coeff Q := by
  rw [zV, S05_pow_coeff]
  simp only [locL, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, coeff_sum, coeff_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [phiP_coeff]
  rw [show P - ((N : ℤ) - i) + h' = (mwt σ : ℤ) - mwt σ' - h - (Q - i * 1) by subst hN; push_cast; omega,
    show Q - (i : ℤ) + h = Q - i * 1 + h by ring]

/-- The matrix element of `locR` between monomials is a coefficient of `(1-w⁻¹)^N φ₋`. -/
private theorem S05_locR_coeff (N : ℕ) (a : V) (h' : ℕ) (b : V) (h : ℕ) (hN : N = h' + h)
    (P Q : ℤ) (σ σ' : ℕ →₀ ℕ) (hPQ : P + Q = (mwt σ : ℤ) - mwt σ') :
    (locR N a h' b h P Q (monomial σ' 1)).coeff σ =
      ((1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^ N * phiM a b h σ σ').coeff (-Q) := by
  rw [S05_pow_coeff]
  simp only [locR, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, coeff_sum, coeff_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [phiM_coeff]
  rw [show P - ((N : ℤ) - i) + h' = -Q - i * (-1) + mwt σ - mwt σ' - h by subst hN; push_cast; omega,
    show Q - (i : ℤ) + h = h - (-Q - i * (-1)) by ring]

theorem loc_mono_eq (μ ν : Multiset ℕ) (hμ : PosParts μ) (hν : PosParts ν)
    (h1 : 1 ≤ μ.sum + ν.sum) (P Q : ℤ) :
    locL (μ.sum + ν.sum) (tpowM μ) μ.sum (tpowM ν) ν.sum P Q =
      locR (μ.sum + ν.sum) (tpowM μ) μ.sum (tpowM ν) ν.sum P Q := by
  refine (basisMonomials ℕ ℚ).ext fun σ' => ?_
  rw [coe_basisMonomials]
  refine MvPolynomial.ext _ _ fun σ => ?_
  by_cases hPQ : P + Q = (mwt σ : ℤ) - mwt σ'
  · rw [S05_locL_coeff _ _ _ _ _ rfl P Q σ σ' hPQ, S05_locR_coeff _ _ _ _ _ rfl P Q σ σ' hPQ]
    obtain ⟨c, hc⟩ := lloc μ ν hμ hν
    obtain ⟨Pl, hz, hw, -, -⟩ := hc σ σ'
    rw [hz, hw, S05_lpz_coeff, S05_lpw_coeff, neg_neg]
  · simp only [locL, locR, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, coeff_sum, coeff_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [S05_coeff_zero _ _ _ _ σ σ' (by omega), S05_coeff_zero _ _ _ _ σ σ' (by omega)]

end RingCSP.Steps
