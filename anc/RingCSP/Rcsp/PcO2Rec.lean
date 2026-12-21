module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcO1Vop
public import RingCSP.Rcsp.PcO0Nord

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private theorem PcO2Rec_weight_single {σ : Type*} {M : Type*} [AddCommMonoid M] (w : σ → M)
    (i : σ) : Finsupp.weight w (Finsupp.single i 1) = w i := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem PcO2Rec_scomp_X_mul (i : ℕ ⊕ ℕ) (r : ℤ) (y : Sym) :
    scomp r (X i * y) = X i * scomp (r - swt i) y := by
  ext m
  simp only [scomp, coeff_X_mul', coeff_weightedHomogeneousComponent]
  by_cases h : i ∈ m.support
  · have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
    have key := congrArg (Finsupp.weight swt) (tsub_add_cancel_of_le hle)
    rw [map_add, PcO2Rec_weight_single] at key
    rw [if_pos h, if_pos h, ← key]
    by_cases h2 : (Finsupp.weight swt) (m - Finsupp.single i 1) = r - swt i
    · rw [if_pos h2, if_pos (by rw [h2]; ring)]
    · rw [if_neg h2, if_neg (by intro h3; apply h2; rw [← h3]; ring)]
  · simp only [if_neg h, ite_self]

private theorem PcO2Rec_pderiv_mem (k : ℕ) (hk : 1 ≤ k) (E : ℕ) (hkE : k ≤ E) (f : V)
    (hf : f ∈ VE E) : pderiv (k - 1) f ∈ VE (E - k) := by
  rw [mem_VE_iff] at hf
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [pderiv_monomial]
  by_cases h0 : m (k - 1) = 0
  · simp [h0]
  rw [mem_VE_iff]
  intro m' hm'
  have hm'' : m' = m - Finsupp.single (k - 1) 1 := by
    by_contra hne
    rw [mem_support_iff, coeff_monomial, if_neg (Ne.symm hne)] at hm'
    exact hm' rfl
  subst hm''
  have hle : Finsupp.single (k - 1) 1 ≤ m := by
    rw [Finsupp.single_le_iff]; omega
  have := congrArg (Finsupp.weight wt) (tsub_add_cancel_of_le hle)
  rw [map_add, PcO2Rec_weight_single] at this
  have hw := hf m hm
  simp only [mwt, wt] at this hw ⊢
  omega

theorem vop_t_mul (n : ℕ) (hn : 1 ≤ n) (a' : V) (r : ℤ) (E : ℕ) (f : V) (hf : f ∈ VE E) :
    vop (t n * a') r f =
      ∑ l ∈ Finset.Icc n ((E : ℤ) + r).toNat,
          ((l - 1).choose (n - 1) : ℚ) • (t l * vop a' (r - l) f) +
        ∑ k ∈ Finset.Icc 1 E,
          ((-1 : ℚ) ^ (n - 1) * ((k + n - 1).choose (n - 1) : ℚ)) • vop a' (r + k) (nab k f) := by
  set T := ((E : ℤ) + r).toNat with hTdef
  have hT : (E : ℤ) + r ≤ T := Int.self_le_toNat _
  rw [vop_trunc (t n * a') r E E T f hf le_rfl hT]
  have hY : Yhat E T (t n * a') = Jhat E T n * Yhat E T a' := by
    rw [map_mul, Yhat, t, aeval_X, Nat.sub_add_cancel hn]
  rw [hY, Jhat, add_mul, Finset.sum_mul, Finset.sum_mul, map_add, map_sum, map_sum, map_add,
    map_sum, map_sum, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  congr 1
  · rw [← Finset.sum_subset (Finset.Icc_subset_Icc hn le_rfl)]
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_Icc] at hl
      have hl1 : 1 ≤ l := le_trans hn hl.1
      rw [smul_mul_assoc, map_smul, map_smul, LinearMap.smul_apply, that,
        PcO2Rec_scomp_X_mul, ← that, Nord_that_mul l hl1]
      have hs : r - swt (Sum.inl (l - 1)) = r - l := by
        simp only [swt, Sum.elim_inl]; push_cast [Nat.cast_sub hl1]; ring
      rw [hs, vop_trunc a' _ E E T f hf le_rfl (by omega)]
    · intro l hl hl'
      rw [Finset.mem_Icc] at hl hl'
      have : (l - 1).choose (n - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [smul_mul_assoc, map_smul, map_smul, LinearMap.smul_apply, dhat,
      PcO2Rec_scomp_X_mul, ← dhat, Nord_dhat_mul k hk.1]
    have hmem := PcO2Rec_pderiv_mem k hk.1 E hk.2 f hf
    rw [nab, LinearMap.smul_apply, show pd (k - 1) f = pderiv (k - 1) f from rfl, map_smul,
      vop_trunc a' _ (E - k) E T _ hmem (Nat.sub_le _ _) (by push_cast [Nat.cast_sub hk.2]; omega),
      smul_smul]
    have hs : r - swt (Sum.inr (k - 1)) = r + k := by
      simp only [swt, Sum.elim_inr]; push_cast [Nat.cast_sub hk.1]; ring
    rw [hs]

end RingCSP.Rcsp.Pc
