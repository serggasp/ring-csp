module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcL1Series
public import RingCSP.Rcsp.PcL2Contr
public import RingCSP.Rcsp.PcO2Rec
public import RingCSP.Rcsp.PcO3Comm

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private theorem PcL3Minus_ofPS (f : PowerSeries ℚ) (i : ℤ) :
    (HahnSeries.ofPowerSeries ℤ ℚ f).coeff i =
      if 0 ≤ i then PowerSeries.coeff i.toNat f else 0 := by
  have := PowerSeries.coeff_coe (f := f) i
  rw [this]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · rw [show i.natAbs = i.toNat by omega]
  · omega

private theorem PcL3Minus_mono_mem (σ' : ℕ →₀ ℕ) : monomial σ' (1 : ℚ) ∈ VE (mwt σ') := by
  rw [VE, mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_monomial _ _ _ rfl

private theorem PcL3Minus_mul_coeff (x : LaurentSeries ℚ) (hx : ∀ q < 0, x.coeff q = 0)
    (c : ℤ) (Y : PowerSeries ℚ) (y : LaurentSeries ℚ)
    (hy : y = HahnSeries.single c 1 * HahnSeries.ofPowerSeries ℤ ℚ Y) (k : ℤ) :
    (x * y).coeff k = ∑ j ∈ Finset.range (k - c + 1).toNat, x.coeff j * y.coeff (k - j) := by
  subst hy
  set X : PowerSeries ℚ := PowerSeries.mk fun n => x.coeff n with hXdef
  have hX : x = HahnSeries.ofPowerSeries ℤ ℚ X := by
    ext q
    rw [PcL3Minus_ofPS]
    split_ifs with hq
    · rw [hXdef, PowerSeries.coeff_mk, Int.toNat_of_nonneg hq]
    · exact hx q (by omega)
  have e : x * (HahnSeries.single c 1 * HahnSeries.ofPowerSeries ℤ ℚ Y) =
      HahnSeries.single c 1 * HahnSeries.ofPowerSeries ℤ ℚ (X * Y) := by
    rw [hX, map_mul]; ring
  rw [e, HahnSeries.coeff_single_mul, one_mul, PcL3Minus_ofPS]
  split_ifs with hk
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      show (k - c + 1).toNat = ((k - c).toNat).succ by omega]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [HahnSeries.coeff_single_mul, one_mul, PcL3Minus_ofPS, ite_eq_left (by omega), hXdef,
      PowerSeries.coeff_mk]
    rw [show (k - ↑j - c).toNat = (k - c).toNat - j by omega]
  · rw [show (k - c + 1).toNat = 0 by omega]; simp

private theorem PcL3Minus_mv_msum (s : Multiset V) (m : ℕ →₀ ℕ) :
    s.sum.coeff m = (s.map fun p => p.coeff m).sum :=
  map_multiset_sum (coeffAddMonoidHom m) s

private theorem PcL3Minus_hs_msum (s : Multiset (LaurentSeries ℚ)) (k : ℤ) :
    s.sum.coeff k = (s.map fun p => p.coeff k).sum :=
  map_multiset_sum (HahnSeries.coeff.addMonoidHom k) s

private theorem PcL3Minus_mwt_sub (σ : ℕ →₀ ℕ) (i : ℕ) (hi : i ∈ σ.support) :
    mwt (σ - Finsupp.single i 1) + (i + 1) = mwt σ := by
  have hle : Finsupp.single i 1 ≤ σ := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  rw [mwt, mwt, map_add, Finsupp.weight_single]
  simp [wt]

private theorem PcL3Minus_comm (s : Finset ℕ) (ν : Multiset ℕ) (F : ℕ → ℕ → ℚ) :
    -∑ x ∈ s, (ν.map (F x)).sum = (ν.map fun p => -∑ x ∈ s, F x p).sum := by
  induction ν using Multiset.induction_on with
  | empty => simp
  | cons a ν ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ← ih]
    ring

/-- (L-step) for `φ₋`, with `ε₋^m = (-w/(1-w))^m`, `m = n + ν_j`. -/
theorem lstep_minus (n : ℕ) (hn : 1 ≤ n) (μ ν : Multiset ℕ) (hμ : PosParts μ) (hν : PosParts ν)
    (σ σ' : ℕ →₀ ℕ) :
    phiM (tpowM (n ::ₘ μ)) (tpowM ν) ν.sum σ σ' =
    ∑ i ∈ σ.support, ((i.choose (n - 1) : ℚ)) •
        phiM (tpowM μ) (tpowM ν) ν.sum (σ - Finsupp.single i 1) σ' +
      ∑ i ∈ σ'.support,
        ((-1 : ℚ) ^ (n - 1) * ((i + n).choose (n - 1) : ℚ) * ((i : ℚ) + 1) * (σ' i : ℚ)) •
          phiM (tpowM μ) (tpowM ν) ν.sum σ (σ' - Finsupp.single i 1) +
      (ν.map fun p => Gam n p •
        ((-zV * (1 - zV)⁻¹) ^ (n + p) * phiM (tpowM μ) (tpowM (ν.erase p)) (ν.erase p).sum σ σ')).sum := by
  ext k
  have hσ' := PcL3Minus_mono_mem σ'
  have htn : tpowM (n ::ₘ μ) = t n * tpowM μ := by simp [tpowM]
  rw [phiM_coeff, htn, vop_t_mul n hn (tpowM μ) _ (mwt σ') _ hσ']
  simp only [map_add, map_sum, map_smul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, coeff_smul,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul]
  set A := tpowM μ with hA
  set B := tpowM ν with hB
  set h := ν.sum with hh
  set R : ℤ := (h : ℤ) - k with hR
  set r : ℤ := k + mwt σ - mwt σ' - h with hr
  have hS1 : ∀ x ∈ Finset.Icc n ((mwt σ' : ℤ) + r).toNat,
      ((x - 1).choose (n - 1) : ℚ) * (vop B R (t x * vop A (r - x) (monomial σ' 1))).coeff σ =
      ((x - 1).choose (n - 1) : ℚ) * (if x - 1 ∈ σ.support then
          (vop B R (vop A (r - x) (monomial σ' 1))).coeff (σ - Finsupp.single (x - 1) 1) else 0) -
      (ν.map fun p => ((x - 1).choose (n - 1) : ℚ) *
        ((-(x : ℚ) * ((-1 : ℚ) ^ (p - 1) * ((x + p - 1).choose (p - 1) : ℚ))) *
          (vop (tpowM (ν.erase p)) (R + x) (vop A (r - x) (monomial σ' 1))).coeff σ)).sum := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    have hc := t_vop_comm ν hν x (by omega) R (vop A (r - x) (monomial σ' 1))
    have e : vop B R (t x * vop A (r - x) (monomial σ' 1)) =
        t x * vop B R (vop A (r - x) (monomial σ' 1)) - (ν.map fun p =>
          (-(x : ℚ) * ((-1 : ℚ) ^ (p - 1) * ((x + p - 1).choose (p - 1) : ℚ))) •
            vop (tpowM (ν.erase p)) (R + x) (vop A (r - x) (monomial σ' 1))).sum := by
      rw [← hc]; abel
    rw [e, MvPolynomial.coeff_sub, t, coeff_X_mul', PcL3Minus_mv_msum, Multiset.map_map, mul_sub,
      ← Multiset.sum_map_mul_left]
    simp [smul_eq_mul]
  rw [Finset.sum_congr rfl hS1, Finset.sum_sub_distrib]
  have key1 : ∀ b ∈ σ.support,
      (vop B R (vop A (r - ((b + 1 : ℕ) : ℤ)) (monomial σ' 1))).coeff (σ - Finsupp.single b 1) =
        (phiM A B h (σ - Finsupp.single b 1) σ').coeff k := by
    intro b hb
    have hw := PcL3Minus_mwt_sub σ b hb
    rw [phiM_coeff, show r - ((b + 1 : ℕ) : ℤ) = k + mwt (σ - Finsupp.single b 1) - mwt σ' - h by
      push_cast; omega]
  have hT1 : (∑ x ∈ Finset.Icc n ((mwt σ' : ℤ) + r).toNat, ((x - 1).choose (n - 1) : ℚ) *
        (if x - 1 ∈ σ.support then
          (vop B R (vop A (r - x) (monomial σ' 1))).coeff (σ - Finsupp.single (x - 1) 1) else 0)) =
      ∑ x ∈ σ.support, ((x.choose (n - 1) : ℚ)) * (phiM A B h (σ - Finsupp.single x 1) σ').coeff k := by
    refine Finset.sum_bij_ne_zero (fun x _ _ => x - 1) ?_ ?_ ?_ ?_
    · intro x hx hne
      by_contra hc
      exact hne (by rw [ite_eq_right hc, mul_zero])
    · intro x1 hx1 _ x2 hx2 _ he
      rw [Finset.mem_Icc] at hx1 hx2
      omega
    · intro b hb hne
      have hw := PcL3Minus_mwt_sub σ b hb
      have hmem : b + 1 ∈ Finset.Icc n ((mwt σ' : ℤ) + r).toNat := by
        rw [Finset.mem_Icc]
        constructor
        · by_contra hc
          exact hne (by rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul])
        · by_contra hc
          apply hne
          rw [phiM_coeff, vop_eq_zero A _ (mwt σ') _ hσ' (by omega)]
          simp
      refine ⟨b + 1, hmem, ?_, by simp⟩
      rw [Nat.add_sub_cancel, ite_eq_left hb, key1 b hb]
      exact hne
    · intro x hx hne
      rw [Finset.mem_Icc] at hx
      have hx1 : x - 1 ∈ σ.support := by
        by_contra hc
        exact hne (by rw [ite_eq_right hc, mul_zero])
      rw [ite_eq_left hx1, ← key1 _ hx1, Nat.sub_add_cancel (by omega)]
  rw [hT1]
  have hnab : ∀ x : ℕ, nab x (monomial σ' 1) =
      ((x : ℚ) * (σ' (x - 1) : ℚ)) • monomial (σ' - Finsupp.single (x - 1) 1) (1 : ℚ) := by
    intro x
    simp [nab, pd, pderiv_monomial, smul_monomial]
  have key2 : ∀ b ∈ σ'.support,
      (-1 : ℚ) ^ (n - 1) * (((b + 1) + n - 1).choose (n - 1) : ℚ) *
        (vop B R (vop A (r + ((b + 1 : ℕ) : ℤ)) (nab (b + 1) (monomial σ' 1)))).coeff σ =
      (-1 : ℚ) ^ (n - 1) * ((b + n).choose (n - 1) : ℚ) * ((b : ℚ) + 1) * (σ' b : ℚ) *
        (phiM A B h σ (σ' - Finsupp.single b 1)).coeff k := by
    intro b hb
    have hw := PcL3Minus_mwt_sub σ' b hb
    rw [hnab, map_smul, map_smul, coeff_smul, phiM_coeff, Nat.add_sub_cancel,
      show b + 1 + n - 1 = b + n by omega,
      show r + ((b + 1 : ℕ) : ℤ) = k + mwt σ - mwt (σ' - Finsupp.single b 1) - h by
        push_cast; omega, smul_eq_mul]
    push_cast
    ring
  have hT2 : (∑ x ∈ Finset.Icc 1 (mwt σ'), (-1 : ℚ) ^ (n - 1) * ((x + n - 1).choose (n - 1) : ℚ) *
        (vop B R (vop A (r + x) (nab x (monomial σ' 1)))).coeff σ) =
      ∑ x ∈ σ'.support, (-1 : ℚ) ^ (n - 1) * ((x + n).choose (n - 1) : ℚ) * ((x : ℚ) + 1) *
        (σ' x : ℚ) * (phiM A B h σ (σ' - Finsupp.single x 1)).coeff k := by
    refine Finset.sum_bij_ne_zero (fun x _ _ => x - 1) ?_ ?_ ?_ ?_
    · intro x hx hne
      by_contra hc
      apply hne
      rw [Finsupp.notMem_support_iff] at hc
      rw [hnab, hc]
      simp
    · intro x1 hx1 _ x2 hx2 _ he
      rw [Finset.mem_Icc] at hx1 hx2
      omega
    · intro b hb hne
      have hw := PcL3Minus_mwt_sub σ' b hb
      refine ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, by simp⟩
      rw [key2 b hb]
      exact hne
    · intro x hx hne
      rw [Finset.mem_Icc] at hx
      obtain ⟨b, rfl⟩ : ∃ b, x = b + 1 := ⟨x - 1, by omega⟩
      have hb : b ∈ σ'.support := by
        by_contra hc
        apply hne
        rw [Finsupp.notMem_support_iff] at hc
        rw [hnab, Nat.add_sub_cancel, hc]
        simp
      simp only [Nat.add_sub_cancel]
      exact key2 b hb
  rw [hT2]
  have hT3 : -(∑ x ∈ Finset.Icc n ((mwt σ' : ℤ) + r).toNat,
      (ν.map fun p => ((x - 1).choose (n - 1) : ℚ) *
        ((-(x : ℚ) * ((-1 : ℚ) ^ (p - 1) * ((x + p - 1).choose (p - 1) : ℚ))) *
          (vop (tpowM (ν.erase p)) (R + x) (vop A (r - x) (monomial σ' 1))).coeff σ)).sum) =
      (ν.map fun p => Gam n p • ((-zV * (1 - zV)⁻¹) ^ (n + p) *
        phiM A (tpowM (ν.erase p)) (ν.erase p).sum σ σ')).sum.coeff k := by
    rw [PcL3Minus_comm, PcL3Minus_hs_msum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
    have hp1 : 1 ≤ p := hν p hp
    have hsum : p + (ν.erase p).sum = h := Multiset.sum_erase hp
    have hε : ∀ q < 0, ((-zV * ((1 : LaurentSeries ℚ) - zV)⁻¹) ^ (n + p)).coeff q = 0 := by
      intro q hq
      rw [coeff_epsM_pow _ (by omega), ite_eq_right (by omega)]
    simp only [Function.comp_apply, HahnSeries.coeff_smul, smul_eq_mul]
    rw [PcL3Minus_mul_coeff _ hε _ _ _ (phiM.eq_1 _ _ _ _ _), Finset.mul_sum, ← Finset.sum_neg_distrib]
    have keyv : ∀ x : ℕ,
        (phiM A (tpowM (ν.erase p)) (ν.erase p).sum σ σ').coeff (k - ((x + p : ℕ) : ℤ)) =
          (vop (tpowM (ν.erase p)) (R + x) (vop A (r - x) (monomial σ' 1))).coeff σ := by
      intro x
      rw [phiM_coeff, show ((ν.erase p).sum : ℤ) - (k - ((x + p : ℕ) : ℤ)) = R + x by
          simp only [Nat.cast_add]; omega,
        show k - ((x + p : ℕ) : ℤ) + mwt σ - mwt σ' - (ν.erase p).sum = r - x by simp only [Nat.cast_add]; omega]
    have hval : ∀ x : ℕ, n ≤ x →
        -(((x - 1).choose (n - 1) : ℚ) *
          ((-(x : ℚ) * ((-1 : ℚ) ^ (p - 1) * ((x + p - 1).choose (p - 1) : ℚ))) *
            (vop (tpowM (ν.erase p)) (R + x) (vop A (r - x) (monomial σ' 1))).coeff σ)) =
        Gam n p * (((-zV * (1 - zV)⁻¹) ^ (n + p)).coeff ((x + p : ℕ) : ℤ) *
          (phiM A (tpowM (ν.erase p)) (ν.erase p).sum σ σ').coeff (k - ((x + p : ℕ) : ℤ))) := by
      intro x hx
      rw [keyv, coeff_epsM_pow _ (by omega), ite_eq_left (by omega), Int.toNat_natCast,
        show x + p - 1 = x + p - 1 by rfl, show n + p - 1 = p + n - 1 by omega]
      have e1 := lcontr p n x hp1 hn (by omega)
      have e2 := Gam_symm n p hn hp1
      have e3 : ((-1 : ℚ) ^ (n + p)) * ((-1 : ℚ) ^ (n + p)) = 1 := by
        rw [← mul_pow]; simp
      linear_combination ((vop (tpowM (ν.erase p)) (R + x) (vop A (r - x) (monomial σ' 1))).coeff σ) * e1 -
        ((-1 : ℚ) ^ (n + p) * ((x + p - 1).choose (p + n - 1) : ℚ) *
          (vop (tpowM (ν.erase p)) (R + x) (vop A (r - x) (monomial σ' 1))).coeff σ) * e2 -
        (((x + p - 1).choose (p + n - 1) : ℚ) *
          (vop (tpowM (ν.erase p)) (R + x) (vop A (r - x) (monomial σ' 1))).coeff σ * Gam p n) * e3
    refine Finset.sum_bij_ne_zero (fun x _ _ => x + p) ?_ ?_ ?_ ?_
    · intro x hx _
      rw [Finset.mem_Icc] at hx
      rw [Finset.mem_range]
      omega
    · intro x1 _ _ x2 _ _ he
      omega
    · intro b hb hne
      rw [Finset.mem_range] at hb
      have hbp : n + p ≤ b := by
        by_contra hc
        apply hne
        rw [coeff_epsM_pow _ (by omega), ite_eq_right (by omega)]
        simp
      have hmem : b - p ∈ Finset.Icc n ((mwt σ' : ℤ) + r).toNat := by
        rw [Finset.mem_Icc]; omega
      refine ⟨b - p, hmem, ?_, by omega⟩
      rw [hval _ (by omega), show b - p + p = b by omega]
      exact hne
    · intro x hx _
      rw [Finset.mem_Icc] at hx
      exact hval x hx.1
  linarith [hT3]

end RingCSP.Rcsp.Pc
