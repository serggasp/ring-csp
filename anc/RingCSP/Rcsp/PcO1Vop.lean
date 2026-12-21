module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcO0Wt
public import RingCSP.Rcsp.PcC1Sym

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

theorem vop_monomial (a : V) (r : ℤ) (m : ℕ →₀ ℕ) : vop a r (monomial m 1) = opMono a r m := by
  have h := (basisMonomials ℕ ℚ).constr_basis ℚ (opMono a r) m
  rw [coe_basisMonomials] at h
  exact h

private theorem PcO1Vop_vop_eq (a : V) (r : ℤ) (E : ℕ) (f : V) (hf : f ∈ VE E) :
    vop a r f = Nord (scomp r (Yhat E ((E : ℤ) + r).toNat a)) f := by
  rw [mem_VE_iff] at hf
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmon : monomial m (f.coeff m) = f.coeff m • monomial m (1 : ℚ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, map_smul, vop_monomial, opMono, hf m hm]

private theorem PcO1Vop_that_mem (E T l : ℕ) (hl : T < l) : that l ∈ Jtr E T := by
  apply Ideal.subset_span
  refine ⟨Finsupp.single (Sum.inl (l - 1)) 1, Or.inr ?_, rfl⟩
  rw [tWt, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp only [Sum.elim_inl, wt, smul_eq_mul, one_mul]
  omega

private theorem PcO1Vop_dhat_mem (E T k : ℕ) (hk : E < k) : dhat k ∈ Jtr E T := by
  apply Ideal.subset_span
  refine ⟨Finsupp.single (Sum.inr (k - 1)) 1, Or.inl ?_, rfl⟩
  rw [dWt, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp only [Sum.elim_inr, wt, smul_eq_mul, one_mul]
  omega

private theorem PcO1Vop_Jhat_sub (E E' T0 T n : ℕ) (hE : E ≤ E') (hT : T0 ≤ T) :
    Jhat E' T n - Jhat E T0 n ∈ Jtr E T0 := by
  have h1 : Finset.Icc 1 T0 ⊆ Finset.Icc 1 T := Finset.Icc_subset_Icc le_rfl hT
  have h2 : Finset.Icc 1 E ⊆ Finset.Icc 1 E' := Finset.Icc_subset_Icc le_rfl hE
  unfold Jhat
  rw [← Finset.sum_sdiff h1, ← Finset.sum_sdiff h2]
  have e : ∀ A B C D : Sym, A + B + (C + D) - (B + D) = A + C := by intros; ring
  rw [e]
  refine Ideal.add_mem _ (Ideal.sum_mem _ fun l hl => ?_) (Ideal.sum_mem _ fun k hk => ?_)
  · simp only [Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le] at hl
    exact Submodule.smul_of_tower_mem _ _ (PcO1Vop_that_mem E T0 l (hl.2 hl.1.1))
  · simp only [Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le] at hk
    exact Submodule.smul_of_tower_mem _ _ (PcO1Vop_dhat_mem E T0 k (hk.2 hk.1.1))

private theorem PcO1Vop_Yhat_sub (E E' T0 T : ℕ) (hE : E ≤ E') (hT : T0 ≤ T) (a : V) :
    Yhat E' T a - Yhat E T0 a ∈ Jtr E T0 := by
  have : (Ideal.Quotient.mkₐ ℚ (Jtr E T0)).comp (Yhat E' T) =
      (Ideal.Quotient.mkₐ ℚ (Jtr E T0)).comp (Yhat E T0) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, Yhat, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq.mpr (PcO1Vop_Jhat_sub E E' T0 T (i + 1) hE hT)
  have h := congrArg (fun φ => φ a) this
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
  exact Ideal.Quotient.eq.mp h

/-- The definition does not depend on the truncations, once they are large enough. -/
theorem vop_trunc (a : V) (r : ℤ) (E E' T : ℕ) (f : V) (hf : f ∈ VE E) (hE : E ≤ E')
    (hT : (E : ℤ) + r ≤ T) : vop a r f = Nord (scomp r (Yhat E' T a)) f := by
  rw [PcO1Vop_vop_eq a r E f hf]
  set T1 := ((E : ℤ) + r).toNat
  have h1 := PcO1Vop_Yhat_sub E E' (min T T1) T hE (min_le_left _ _) a
  have h2 := PcO1Vop_Yhat_sub E E (min T T1) T1 le_rfl (min_le_right _ _) a
  have hT0 : (E : ℤ) + r ≤ (min T T1 : ℕ) := by
    simp only [Nat.cast_min]
    exact le_min hT (Int.self_le_toNat _)
  have h3 := Nord_scomp_Jtr E (min T T1) r hT0 (Ideal.sub_mem _ h1 h2) hf
  rw [sub_sub_sub_cancel_right, map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at h3
  exact h3.symm

private theorem PcO1Vop_scomp_mem (r : ℤ) (y : Sym) :
    scomp r y ∈ weightedHomogeneousSubmodule ℚ swt r := by
  rw [mem_weightedHomogeneousSubmodule]
  exact weightedHomogeneousComponent_isWeightedHomogeneous r y

theorem vop_mem_VE (a : V) (r : ℤ) (E : ℕ) (f : V) (hf : f ∈ VE E) (hr : 0 ≤ (E : ℤ) + r) :
    vop a r f ∈ VE ((E : ℤ) + r).toNat := by
  rw [PcO1Vop_vop_eq a r E f hf]
  exact Nord_mem_VE _ r (PcO1Vop_scomp_mem r _) hf hr

theorem vop_eq_zero (a : V) (r : ℤ) (E : ℕ) (f : V) (hf : f ∈ VE E) (hr : (E : ℤ) + r < 0) :
    vop a r f = 0 := by
  rw [PcO1Vop_vop_eq a r E f hf]
  exact Nord_eq_zero_of_neg _ r (PcO1Vop_scomp_mem r _) hf hr

theorem vop_add (a a' : V) (r : ℤ) : vop (a + a') r = vop a r + vop a' r := by
  refine (basisMonomials ℕ ℚ).ext fun m => ?_
  rw [coe_basisMonomials]
  simp only [LinearMap.add_apply, vop_monomial, opMono, map_add]

theorem vop_smul (c : ℚ) (a : V) (r : ℤ) : vop (c • a) r = c • vop a r := by
  refine (basisMonomials ℕ ℚ).ext fun m => ?_
  rw [coe_basisMonomials]
  simp only [LinearMap.smul_apply, vop_monomial, opMono, map_smul]

theorem vop_one (r : ℤ) : vop 1 r = if r = 0 then LinearMap.id else 0 := by
  refine (basisMonomials ℕ ℚ).ext fun m => ?_
  rw [coe_basisMonomials]
  simp only [vop_monomial, opMono, map_one]
  have h1 : (1 : Sym) ∈ weightedHomogeneousSubmodule ℚ swt 0 := by
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one (R := ℚ) swt
  rw [scomp, weightedHomogeneousComponent_of_mem h1]
  split_ifs with hr
  · rw [Nord_one]; rfl
  · simp

end RingCSP.Rcsp.Pc
