module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcL1Series
public import RingCSP.Rcsp.PcL2Contr
public import RingCSP.Rcsp.PcO2Rec
public import RingCSP.Rcsp.PcO3Comm
public import RingCSP.Rcsp.PcO1Vop
public import RingCSP.Rcsp.PcN1Mono

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma pcl3p_geom (m : ℕ) (hm : 1 ≤ m) :
    ((1 : LaurentSeries ℚ) - zV)⁻¹ ^ m =
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk fun q => ((q + m - 1).choose (m - 1) : ℚ)) := by
  ext q
  rw [coeff_geom_pow m hm q, PowerSeries.coeff_coe, PowerSeries.coeff_mk]
  by_cases hq : 0 ≤ q
  · rw [if_pos hq, if_neg (by omega)]
    congr 3
    omega
  · rw [if_neg hq, if_pos (by omega)]

private lemma pcl3p_prod_coeff (m : ℕ) (hm : 1 ≤ m) (s k : ℤ) (A : PowerSeries ℚ) :
    (((1 : LaurentSeries ℚ) - zV)⁻¹ ^ m *
        (HahnSeries.single s (1 : ℚ) * HahnSeries.ofPowerSeries ℤ ℚ A)).coeff k =
      if k - s < 0 then 0 else
        ∑ q ∈ Finset.range ((k - s).toNat + 1),
          ((q + m - 1).choose (m - 1) : ℚ) * PowerSeries.coeff ((k - s).toNat - q) A := by
  rw [pcl3p_geom m hm, mul_left_comm, ← map_mul, HahnSeries.coeff_single_mul, one_mul,
    PowerSeries.coeff_coe]
  by_cases hk : k - s < 0
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have : (k - s).natAbs = (k - s).toNat := by omega
    rw [this]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [PowerSeries.coeff_mk]

private lemma pcl3p_Icc (f : ℕ → ℚ) (E : ℕ) :
    ∑ k ∈ Finset.Icc 1 E, f k = ∑ i ∈ Finset.range E, f (i + 1) := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

private lemma pcl3p_range_eq (f : ℕ → ℚ) (N : ℕ) (S : Finset ℕ)
    (h1 : ∀ i, i < N → i ∉ S → f i = 0) (h2 : ∀ i ∈ S, N ≤ i → f i = 0) :
    ∑ i ∈ Finset.range N, f i = ∑ i ∈ S, f i := by
  classical
  have e1 : ∑ i ∈ Finset.range N, f i = ∑ i ∈ Finset.range N ∪ S, f i := by
    refine Finset.sum_subset Finset.subset_union_left fun i hi hiN => ?_
    rcases Finset.mem_union.1 hi with h | h
    · exact absurd h hiN
    · exact h2 i h (by simpa using hiN)
  have e2 : ∑ i ∈ S, f i = ∑ i ∈ Finset.range N ∪ S, f i := by
    refine Finset.sum_subset Finset.subset_union_right fun i hi hiS => ?_
    rcases Finset.mem_union.1 hi with h | h
    · exact h1 i (Finset.mem_range.1 h) hiS
    · exact absurd h hiS
  rw [e1, e2]

private lemma pcl3p_mwt_sub (σ : ℕ →₀ ℕ) (i : ℕ) (hi : σ i ≠ 0) :
    mwt (σ - Finsupp.single i 1) + (i + 1) = mwt σ := by
  conv_rhs => rw [← Finsupp.sub_add_single_one_cancel hi]
  rw [mwt, mwt, map_add, Finsupp.weight_apply (f := Finsupp.single i 1),
    Finsupp.sum_single_index (by simp)]
  simp [wt]

private lemma pcl3p_hmsum (s : Multiset ℕ) (f : ℕ → LaurentSeries ℚ) (k : ℤ) :
    ((s.map f).sum).coeff k = (s.map fun x => (f x).coeff k).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [HahnSeries.coeff_add, ih]

private lemma pcl3p_vmsum (s : Multiset ℕ) (f : ℕ → V) (m : ℕ →₀ ℕ) :
    ((s.map f).sum).coeff m = (s.map fun x => (f x).coeff m).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma pcl3p_swap (S : Finset ℕ) (s : Multiset ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ x ∈ S, (s.map (f x)).sum = (s.map fun p => ∑ x ∈ S, f x p).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Finset.sum_add_distrib, ih]

private lemma pcl3p_nab_mono (i : ℕ) (s : ℕ →₀ ℕ) :
    nab (i + 1) (monomial s (1 : ℚ)) =
      (((i : ℚ) + 1) * (s i : ℚ)) • monomial (s - Finsupp.single i 1) 1 := by
  rw [nab, LinearMap.smul_apply, pd, Nat.add_sub_cancel]
  erw [pderiv_monomial]
  rw [smul_monomial, smul_monomial]
  congr 1
  push_cast
  ring

private lemma pcl3p_Y (a b f : V) (σ : ℕ →₀ ℕ) (r1 r2 s1 s2 : ℤ) (h1 : r1 = s1) (h2 : r2 = s2) :
    (vop a r1 (vop b r2 f)).coeff σ = (vop a s1 (vop b s2 f)).coeff σ := by
  subst h1 h2; rfl

private lemma pcl3p_mono_mem (m : ℕ →₀ ℕ) : monomial m (1 : ℚ) ∈ VE (mwt m) := by
  rw [mem_VE_iff]
  intro m' hm'
  rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm'
  rw [hm']

/-- (L-step) for `φ₊`: the `J⁺`, `J⁻` terms (with `l = i+1`, `k = i+1`) and the contraction
terms with `ε₊^m = (1-z)^{-m}`, `m = n + ν_j`. -/
theorem lstep_plus (n : ℕ) (hn : 1 ≤ n) (μ ν : Multiset ℕ) (hμ : PosParts μ) (hν : PosParts ν)
    (σ σ' : ℕ →₀ ℕ) :
    phiP (tpowM (n ::ₘ μ)) (tpowM ν) ν.sum σ σ' =
    ∑ i ∈ σ.support, ((i.choose (n - 1) : ℚ)) •
        phiP (tpowM μ) (tpowM ν) ν.sum (σ - Finsupp.single i 1) σ' +
      ∑ i ∈ σ'.support,
        ((-1 : ℚ) ^ (n - 1) * ((i + n).choose (n - 1) : ℚ) * ((i : ℚ) + 1) * (σ' i : ℚ)) •
          phiP (tpowM μ) (tpowM ν) ν.sum σ (σ' - Finsupp.single i 1) +
      (ν.map fun p => Gam n p •
        ((1 - zV)⁻¹ ^ (n + p) * phiP (tpowM μ) (tpowM (ν.erase p)) (ν.erase p).sum σ σ')).sum := by
  classical
  have hsplit : tpowM (n ::ₘ μ) = t n * tpowM μ := by simp [tpowM]
  ext k
  rw [phiP_coeff, hsplit]
  set a' := tpowM μ with ha'
  set b := tpowM ν with hb
  set h : ℕ := ν.sum with hh
  set D : ℕ := mwt σ with hD
  set D' : ℕ := mwt σ' with hD'
  set g := vop b (k + h) (monomial σ' 1) with hg_def
  set E : ℕ := ((D' : ℤ) + (k + h)).toNat with hE
  have hg : g ∈ VE E := by
    by_cases h0 : 0 ≤ (D' : ℤ) + (k + h)
    · exact vop_mem_VE b (k + h) D' _ (pcl3p_mono_mem σ') h0
    · rw [hg_def, vop_eq_zero b (k + h) D' _ (pcl3p_mono_mem σ') (by omega)]
      exact Submodule.zero_mem _
  rw [vop_t_mul n hn a' _ E g hg, MvPolynomial.coeff_add, HahnSeries.coeff_add,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_sum, pcl3p_hmsum, add_assoc]
  congr 1
  · rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, HahnSeries.coeff_smul, smul_eq_mul]
    set N := ((E : ℤ) + (D - D' - h - k)).toNat with hN
    have hND : D ≤ N := by
      have := Int.self_le_toNat ((D' : ℤ) + (k + h))
      have := Int.self_le_toNat ((E : ℤ) + (D - D' - h - k))
      omega
    set F : ℕ → ℚ := fun l => ((l - 1).choose (n - 1) : ℚ) *
      (t l * vop a' ((D : ℤ) - D' - h - k - l) g).coeff σ with hF
    have hL : ∑ l ∈ Finset.Icc n N, F l = ∑ i ∈ Finset.range N, F (i + 1) := by
      rw [← pcl3p_Icc]
      refine Finset.sum_subset (fun l hl => ?_) (fun l hl hl' => ?_)
      · simp only [Finset.mem_Icc] at hl ⊢; omega
      · simp only [Finset.mem_Icc, not_and, not_le] at hl hl'
        simp only [hF]
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    refine hL.trans ((pcl3p_range_eq _ N σ.support ?_ ?_).trans
      (Finset.sum_congr rfl fun i hi => ?_))
    · intro i _ hi
      simp only [hF, t, Nat.add_sub_cancel, MvPolynomial.coeff_X_mul', if_neg hi, mul_zero]
    · intro i hi hNi
      exfalso
      have := pcl3p_mwt_sub σ i (Finsupp.mem_support_iff.1 hi)
      omega
    · have hσi := Finsupp.mem_support_iff.1 hi
      have hw := pcl3p_mwt_sub σ i hσi
      simp only [hF, t, Nat.add_sub_cancel, MvPolynomial.coeff_X_mul', if_pos hi]
      rw [phiP_coeff]
      congr 1
      exact pcl3p_Y _ _ _ _ _ _ _ _ (by push_cast; omega) rfl
  · have hnab : ∀ k' : ℕ, 1 ≤ k' → nab k' g = vop b (k + h) (nab k' (monomial σ' 1)) +
        (ν.map fun p => ((k' : ℚ) * ((k' - 1).choose (p - 1) : ℚ)) •
          vop (tpowM (ν.erase p)) (k + h - k') (monomial σ' 1)).sum := fun k' hk' =>
      sub_eq_iff_eq_add'.1 (nab_vop_comm ν hν k' hk' (k + h) (monomial σ' 1))
    rw [Finset.sum_congr rfl fun k' hk' => by
      rw [hnab k' (Finset.mem_Icc.1 hk').1, map_add, smul_add], Finset.sum_add_distrib,
      MvPolynomial.coeff_add]
    congr 1
    · rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_smul, HahnSeries.coeff_smul, smul_eq_mul]
      rw [pcl3p_Icc]
      refine (pcl3p_range_eq _ E σ'.support ?_ ?_).trans (Finset.sum_congr rfl fun i hi => ?_)
      · intro i _ hi
        rw [Finsupp.notMem_support_iff] at hi
        simp [pcl3p_nab_mono, hi]
      · intro i hi hEi
        have hw := pcl3p_mwt_sub σ' i (Finsupp.mem_support_iff.1 hi)
        rw [pcl3p_nab_mono, map_smul, vop_eq_zero b (k + h) _ _ (pcl3p_mono_mem _) ?_]
        · simp
        · have := Int.self_le_toNat ((D' : ℤ) + (k + h))
          have h3 : ((D' : ℤ) + (k + h)).toNat ≤ i := hEi
          rw [Int.toNat_le] at h3
          omega
      · have hw := pcl3p_mwt_sub σ' i (Finsupp.mem_support_iff.1 hi)
        rw [pcl3p_nab_mono, map_smul, map_smul, MvPolynomial.coeff_smul, smul_eq_mul, phiP_coeff,
          show i + 1 + n - 1 = i + n by omega,
          pcl3p_Y _ _ _ _ _ _ ((D : ℤ) - (mwt (σ' - Finsupp.single i 1) : ℕ) - h - k) (k + h)
            (by push_cast; omega) rfl]
        ring
    · simp only [map_multiset_sum, Multiset.map_map, Function.comp_def, map_smul]
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_smul, pcl3p_vmsum, smul_eq_mul, HahnSeries.coeff_smul]
      simp only [← Multiset.sum_map_mul_left]
      rw [pcl3p_swap]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
      have hp1 : 1 ≤ p := hν p hp
      have hhp : p + (ν.erase p).sum = h := Multiset.sum_erase hp
      set hp' := (ν.erase p).sum with hhp'
      have key : ∀ x : ℕ, 1 ≤ x → ∀ Y : ℚ, ((-1 : ℚ) ^ (n - 1) * ((x + n - 1).choose (n - 1) : ℚ)) *
          ((x : ℚ) * ((x - 1).choose (p - 1) : ℚ) * Y) =
          Gam n p * (((x + n - 1).choose (n + p - 1) : ℚ) * Y) := fun x hx Y => by
        have := lcontr n p x hn hp1 hx
        linear_combination Y * this
      rw [Finset.sum_congr rfl fun x hx => key x (Finset.mem_Icc.1 hx).1 _, ← Finset.mul_sum]
      congr 1
      rw [phiP, pcl3p_prod_coeff (n + p) (by omega)]
      by_cases hneg : k - -((D' : ℤ) + hp') < 0
      · rw [if_pos hneg]
        refine Finset.sum_eq_zero fun x hx => ?_
        by_cases hxp : x < p
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp
        · rw [vop_eq_zero _ _ D' _ (pcl3p_mono_mem σ') (by omega)]
          simp
      · rw [if_neg hneg]
        set N := (k - -((D' : ℤ) + hp')).toNat with hN
        have hN' : (N : ℤ) = k + D' + hp' := by omega
        have hEN : E = (p - 1) + (N + 1) := by omega
        rw [pcl3p_Icc, hEN, Finset.sum_range_add, Finset.sum_eq_zero, zero_add]
        · refine Finset.sum_congr rfl fun q hq => ?_
          have hqN : q ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
          rw [PowerSeries.coeff_mk, cP, show p - 1 + q + 1 + n - 1 = q + (n + p) - 1 by omega]
          rw [pcl3p_Y _ _ _ _ _ _ ((mwt σ : ℤ) - ((N - q : ℕ) : ℤ))
            ((mwt σ : ℤ) - (mwt σ' : ℤ) - ((mwt σ : ℤ) - ((N - q : ℕ) : ℤ)))
            (by push_cast; omega) (by push_cast; omega)]
        · intro x hx
          have := Finset.mem_range.1 hx
          rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp

end RingCSP.Rcsp.Pc
