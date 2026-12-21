module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcL4Loc
public import RingCSP.Rcsp.PcL5Const
public import RingCSP.Rcsp.PcL1Series
public import RingCSP.Rcsp.PcN1Mono

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private theorem PcL6Mono_pow_coeff (e : ℤ) (H : ℕ) (f : LaurentSeries ℚ) (k : ℤ) :
    ((1 - HahnSeries.single e (1:ℚ)) ^ H * f).coeff k =
      ∑ i ∈ Finset.range (H + 1), (-1 : ℚ) ^ i * (H.choose i : ℚ) * f.coeff (k - i * e) := by
  have hy : (1 - HahnSeries.single e (1:ℚ)) = HahnSeries.single e (-1 : ℚ) + 1 := by
    rw [HahnSeries.single_neg]; abel
  rw [hy, add_pow, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, HahnSeries.single_pow, ← map_natCast (HahnSeries.C (Γ := ℤ) (R := ℚ)),
    HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, HahnSeries.coeff_single_mul]
  simp

private theorem PcL6Mono_lpz_coeff (P : ℤ →₀ ℚ) (n : ℤ) : (lpz P).coeff n = P n := by
  classical
  rw [lpz, Finsupp.sum, HahnSeries.coeff_sum]
  have : ∀ x ∈ P.support, (HahnSeries.single x (P x)).coeff n = if n = x then P x else 0 :=
    fun x _ => by rw [HahnSeries.coeff_single]; congr 1
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

private theorem PcL6Mono_lpw_coeff (P : ℤ →₀ ℚ) (n : ℤ) : (lpw P).coeff n = P (-n) := by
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

private theorem PcL6Mono_extend (H N : ℕ) (hHN : H ≤ N) (g : ℕ → ℚ) :
    ∑ i ∈ Finset.range (H + 1), (-1 : ℚ) ^ i * (H.choose i : ℚ) * g i =
      ∑ i ∈ Finset.range (N + 1), (-1 : ℚ) ^ i * (H.choose i : ℚ) * g i := by
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun i _ hi => ?_
  rw [Finset.mem_range] at hi
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

private theorem PcL6Mono_abr (μ : Multiset ℕ) (hμ : PosParts μ) (h i : ℕ) (hh : μ.sum ≤ h) :
    abr (tpowM μ) h i = ((μ.sum + h).choose i : ℚ) • tpowM μ := by
  classical
  have hm := tpowM_mem_VE μ hμ
  unfold VE at hm
  unfold abr wcomp
  simp only [weightedHomogeneousComponent_of_mem hm, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq']
  rw [ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]

private theorem PcL6Mono_Qs (μ ν : Multiset ℕ) (hμ : PosParts μ)
    (hμν : μ.sum ≤ ν.sum) (σ σ' : ℕ →₀ ℕ) (hσ : mwt σ = mwt σ') (s : ℤ) :
    (Qs (tpowM μ) (tpowM ν) ν.sum s (monomial σ' 1)).coeff σ =
      ∑ i ∈ Finset.range (μ.sum + ν.sum + 1), (-1 : ℚ) ^ i * ((μ.sum + ν.sum).choose i : ℚ) *
        (phiP (tpowM μ) (tpowM ν) ν.sum σ σ').coeff (-s - i * 1) := by
  rw [PcL6Mono_extend _ (2 * ν.sum) (by omega)]
  unfold Qs
  rw [LinearMap.sum_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, PcL6Mono_abr μ hμ _ i hμν, vop_smul,
    LinearMap.smul_apply, coeff_smul, coeff_smul, phiP_coeff, smul_eq_mul, smul_eq_mul, hσ]
  have e1 : (mwt σ' : ℤ) - mwt σ' - ν.sum - (-s - i * 1) = s - ν.sum + i := by ring
  have e2 : (-s - i * 1) + ν.sum = (ν.sum : ℤ) - s - i := by ring
  rw [e1, e2]; ring

private theorem PcL6Mono_QsSwap (μ ν : Multiset ℕ) (hμ : PosParts μ)
    (hμν : μ.sum ≤ ν.sum) (σ σ' : ℕ →₀ ℕ) (hσ : mwt σ = mwt σ') (s : ℤ) :
    (QsSwap (tpowM μ) (tpowM ν) ν.sum s (monomial σ' 1)).coeff σ =
      ∑ i ∈ Finset.range (μ.sum + ν.sum + 1), (-1 : ℚ) ^ i * ((μ.sum + ν.sum).choose i : ℚ) *
        (phiM (tpowM μ) (tpowM ν) ν.sum σ σ').coeff (s - i * (-1)) := by
  rw [PcL6Mono_extend _ (2 * ν.sum) (by omega)]
  unfold QsSwap
  rw [LinearMap.sum_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, PcL6Mono_abr μ hμ _ i hμν, vop_smul,
    LinearMap.smul_apply, map_smul, coeff_smul, coeff_smul, phiM_coeff, smul_eq_mul, smul_eq_mul,
    hσ]
  have e1 : (s - i * (-1)) + mwt σ' - mwt σ' - ν.sum = s - ν.sum + i := by ring
  have e2 : (ν.sum : ℤ) - (s - i * (-1)) = (ν.sum : ℤ) - s - i := by ring
  rw [e1, e2]; ring

/-- Both `⟨σ|Q_s|σ'⟩` and `⟨σ|Q_s^swap|σ'⟩` are `P_{-s}`. -/
private theorem PcL6Mono_both (μ ν : Multiset ℕ) (hμ : PosParts μ)
    (hμν : μ.sum ≤ ν.sum) (σ σ' : ℕ →₀ ℕ) (hσ : mwt σ = mwt σ') (P : ℤ →₀ ℚ)
    (hP1 : (1 - zV) ^ (μ.sum + ν.sum) * phiP (tpowM μ) (tpowM ν) ν.sum σ σ' = lpz P)
    (hP2 : (1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^ (μ.sum + ν.sum) *
        phiM (tpowM μ) (tpowM ν) ν.sum σ σ' = lpw P) (s : ℤ) :
    (Qs (tpowM μ) (tpowM ν) ν.sum s (monomial σ' 1)).coeff σ = P (-s) ∧
    (QsSwap (tpowM μ) (tpowM ν) ν.sum s (monomial σ' 1)).coeff σ = P (-s) := by
  constructor
  · rw [PcL6Mono_Qs μ ν hμ hμν σ σ' hσ s, ← PcL6Mono_lpz_coeff, ← hP1, zV, PcL6Mono_pow_coeff]
  · rw [PcL6Mono_QsSwap μ ν hμ hμν σ σ' hσ s, ← PcL6Mono_lpw_coeff, ← hP2, PcL6Mono_pow_coeff]

theorem lemma9_mono_swap (μ ν : Multiset ℕ) (hμ : PosParts μ) (hν : PosParts ν)
    (hμν : μ.sum ≤ ν.sum) (σ σ' : ℕ →₀ ℕ) (hσ : mwt σ = mwt σ') (s : ℤ) :
    (Qs (tpowM μ) (tpowM ν) ν.sum s (monomial σ' 1)).coeff σ =
      (QsSwap (tpowM μ) (tpowM ν) ν.sum s (monomial σ' 1)).coeff σ := by
  obtain ⟨c, hc⟩ := lloc μ ν hμ hν
  obtain ⟨P, hP1, hP2, -, -⟩ := hc σ σ'
  obtain ⟨h1, h2⟩ := PcL6Mono_both μ ν hμ hμν σ σ' hσ P hP1 hP2 s
  rw [h1, h2]

theorem lemma9_mono_sum (μ ν : Multiset ℕ) (hμ : PosParts μ) (hν : PosParts ν)
    (hμν : μ.sum ≤ ν.sum) (σ σ' : ℕ →₀ ℕ) (hσ : mwt σ = mwt σ') :
    ∑ s ∈ Finset.Icc (-((mwt σ' + ν.sum : ℕ) : ℤ)) ((mwt σ' + ν.sum : ℕ) : ℤ),
        (Qs (tpowM μ) (tpowM ν) ν.sum s (monomial σ' 1)).coeff σ =
      if σ = σ' then (vop (tpowM μ) (-(ν.sum : ℤ)) (tpowM ν)).coeff 0 else 0 := by
  obtain ⟨c, hc⟩ := lloc μ ν hμ hν
  obtain ⟨P, hP1, hP2, hPs, -⟩ := hc σ σ'
  have hboth := PcL6Mono_both μ ν hμ hμν σ σ' hσ P hP1 hP2
  have hmem : monomial σ' (1 : ℚ) ∈ VE (mwt σ') := by
    rw [VE, mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ rfl
  set N : ℕ := mwt σ' + ν.sum with hN
  -- support of `P`
  have hsupp : P.support ⊆ Finset.Icc (-(N : ℤ)) N := by
    intro j hj
    rw [Finsupp.mem_support_iff] at hj
    rw [Finset.mem_Icc]
    by_contra hcon
    apply hj
    rcases not_and_or.mp hcon with h1 | h1
    · -- `j < -N`: use `Q_s` with `s = -j > N`
      rw [← neg_neg j, ← (hboth (-j)).1]
      unfold Qs
      rw [LinearMap.sum_apply, Finset.sum_eq_zero]
      · simp
      intro i hi
      rw [LinearMap.smul_apply, LinearMap.comp_apply,
        vop_eq_zero (tpowM ν) _ (mwt σ') _ hmem (by omega), map_zero, smul_zero]
    · -- `j > N`: use `Q_s^swap` with `s = -j < -N`
      rw [← neg_neg j, ← (hboth (-j)).2]
      unfold QsSwap
      rw [LinearMap.sum_apply, Finset.sum_eq_zero]
      · simp
      intro i hi
      rw [Finset.mem_range] at hi
      rw [LinearMap.smul_apply, LinearMap.comp_apply,
        vop_eq_zero _ _ (mwt σ') _ hmem (by omega), map_zero, smul_zero]
  rw [Finset.sum_congr rfl fun s _ => (hboth s).1]
  have hre : ∑ s ∈ Finset.Icc (-(N : ℤ)) N, P (-s) = ∑ j ∈ Finset.Icc (-(N : ℤ)) N, P j :=
    Finset.sum_nbij' (fun s => -s) (fun s => -s) (by intro s hs; simp at hs ⊢; omega)
      (by intro s hs; simp at hs ⊢; omega) (by simp) (by simp) (by simp)
  rw [hre, ← Finset.sum_subset hsupp (fun j _ hj => Finsupp.notMem_support_iff.mp hj)]
  have := hPs hσ
  rw [Finsupp.sum] at this
  rw [this, ← lconst μ ν hμ hν c hc]

end RingCSP.Rcsp.Pc
