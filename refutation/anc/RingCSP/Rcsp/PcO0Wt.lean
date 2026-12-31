module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcO0Nord
public import RingCSP.Rcsp.PcN1Mono

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma PcO0Wt_weight_zero {M : Type*} [AddCommMonoid M] (b : ℕ →₀ ℕ) :
    Finsupp.weight (fun _ : ℕ => (0 : M)) b = 0 := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private lemma PcO0Wt_weight_inl {M : Type*} [AddCommMonoid M] (w1 w2 : ℕ → M) (a : ℕ →₀ ℕ) :
    Finsupp.weight (Sum.elim w1 w2) (Finsupp.sumElim a (0 : ℕ →₀ ℕ) : ℕ ⊕ ℕ →₀ ℕ) =
      Finsupp.weight w1 a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [show (Finsupp.sumElim (f + g) (0 : ℕ →₀ ℕ) : ℕ ⊕ ℕ →₀ ℕ) =
      Finsupp.sumElim f 0 + Finsupp.sumElim g 0 by
        rw [← Finsupp.sumElim_add, add_zero], map_add, map_add, hf, hg]
  | single x n => simp [Finsupp.weight_single]

private lemma PcO0Wt_weight_inr {M : Type*} [AddCommMonoid M] (w1 w2 : ℕ → M) (b : ℕ →₀ ℕ) :
    Finsupp.weight (Sum.elim w1 w2) (Finsupp.sumElim (0 : ℕ →₀ ℕ) b : ℕ ⊕ ℕ →₀ ℕ) =
      Finsupp.weight w2 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [show (Finsupp.sumElim (0 : ℕ →₀ ℕ) (f + g) : ℕ ⊕ ℕ →₀ ℕ) =
      Finsupp.sumElim 0 f + Finsupp.sumElim 0 g by
        rw [← Finsupp.sumElim_add, zero_add], map_add, map_add, hf, hg]
  | single x n => simp [Finsupp.weight_single]

private lemma PcO0Wt_weight_split {M : Type*} [AddCommMonoid M] (w1 w2 : ℕ → M)
    (m : ℕ ⊕ ℕ →₀ ℕ) :
    Finsupp.weight (Sum.elim w1 w2) m =
      Finsupp.weight w1 (Finsupp.sumFinsuppEquivProdFinsupp m).1 +
        Finsupp.weight w2 (Finsupp.sumFinsuppEquivProdFinsupp m).2 := by
  have h : m = Finsupp.sumElim (Finsupp.sumFinsuppEquivProdFinsupp m).1
      (Finsupp.sumFinsuppEquivProdFinsupp m).2 := by
    ext x
    rcases x with x | x
    · simp
    · simp
  have h2 : (Finsupp.sumElim (Finsupp.sumFinsuppEquivProdFinsupp m).1
      (Finsupp.sumFinsuppEquivProdFinsupp m).2 : ℕ ⊕ ℕ →₀ ℕ) =
      Finsupp.sumElim (Finsupp.sumFinsuppEquivProdFinsupp m).1 0 +
        Finsupp.sumElim 0 (Finsupp.sumFinsuppEquivProdFinsupp m).2 := by
    rw [← Finsupp.sumElim_add, add_zero, zero_add]
  conv_lhs => rw [h, h2]
  rw [map_add, PcO0Wt_weight_inl, PcO0Wt_weight_inr]

private lemma PcO0Wt_tWt_eq (m : ℕ ⊕ ℕ →₀ ℕ) :
    tWt m = mwt (Finsupp.sumFinsuppEquivProdFinsupp m).1 := by
  unfold tWt mwt
  rw [PcO0Wt_weight_split, PcO0Wt_weight_zero, add_zero]

private lemma PcO0Wt_dWt_eq (m : ℕ ⊕ ℕ →₀ ℕ) :
    dWt m = mwt (Finsupp.sumFinsuppEquivProdFinsupp m).2 := by
  unfold dWt mwt
  rw [PcO0Wt_weight_split, PcO0Wt_weight_zero, zero_add]

private lemma PcO0Wt_weight_pos (a : ℕ →₀ ℕ) :
    Finsupp.weight (fun i : ℕ => (i : ℤ) + 1) a = ((mwt a : ℕ) : ℤ) := by
  unfold mwt wt
  simp [Finsupp.weight_apply, Finsupp.sum]

private lemma PcO0Wt_weight_neg (a : ℕ →₀ ℕ) :
    Finsupp.weight (fun i : ℕ => -((i : ℤ) + 1)) a = -((mwt a : ℕ) : ℤ) := by
  unfold mwt wt
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  simp only [Finsupp.sum, Nat.cast_sum, Nat.cast_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

private lemma PcO0Wt_swt_eq (m : ℕ ⊕ ℕ →₀ ℕ) :
    Finsupp.weight swt m =
      (mwt (Finsupp.sumFinsuppEquivProdFinsupp m).1 : ℤ) -
        (mwt (Finsupp.sumFinsuppEquivProdFinsupp m).2 : ℤ) := by
  unfold swt
  rw [PcO0Wt_weight_split, PcO0Wt_weight_pos, PcO0Wt_weight_neg]
  ring

/-- Normal ordering of a symbol monomial: `t̂^α d̂^β ↦ (f ↦ t^α ∂^β f)`. -/
private lemma PcO0Wt_nord_monomial (m : ℕ ⊕ ℕ →₀ ℕ) (c : ℚ) (f : V) :
    Nord (monomial m c) f = c • (monomial (Finsupp.sumFinsuppEquivProdFinsupp m).1 (1 : ℚ) *
      dOp (monomial (Finsupp.sumFinsuppEquivProdFinsupp m).2 1) f) := by
  have hb : (monomial m c : Sym) = c • (basisMonomials (ℕ ⊕ ℕ) ℚ m) := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [hb, map_smul, LinearMap.smul_apply, Nord, Module.Basis.constr_basis]
  simp [LinearMap.mulLeft_apply, mul_apply_eq_comp]

private lemma PcO0Wt_pd_supp (i : ℕ) (h : V) (k E' : ℕ)
    (hh : ∀ m ∈ h.support, mwt m + k = E') :
    ∀ m ∈ (pd i h).support, mwt m + (k + wt i) = E' := by
  intro m hm
  have hc : (pd i h).coeff m ≠ 0 := mem_support_iff.mp hm
  have hpd : pd i h = pderiv i h := rfl
  rw [hpd, coeff_pderiv] at hc
  have h2 : h.coeff (m + Finsupp.single i 1) ≠ 0 := fun h0 => hc (by rw [h0, zero_mul])
  have h3 := hh _ (mem_support_iff.mpr h2)
  have h4 : mwt (m + Finsupp.single i 1) = mwt m + wt i := by
    unfold mwt
    rw [map_add, Finsupp.weight_single, smul_eq_mul, one_mul]
  rw [h4] at h3
  omega

private lemma PcO0Wt_pd_pow_supp (i : ℕ) (b : ℕ) : ∀ (h : V) (k E' : ℕ),
    (∀ m ∈ h.support, mwt m + k = E') →
    ∀ m ∈ (((pd i) ^ b) h).support, mwt m + (k + b * wt i) = E' := by
  induction b with
  | zero =>
    intro h k E' hh m hm
    rw [pow_zero, one_apply_eq_self] at hm
    have := hh m hm
    simp only [zero_mul, add_zero]
    exact this
  | succ b ih =>
    intro h k E' hh m hm
    rw [pow_succ, mul_apply_eq_comp] at hm
    have := ih (pd i h) (k + wt i) E' (PcO0Wt_pd_supp i h k E' hh) m hm
    rw [Nat.succ_mul]
    linarith

private lemma PcO0Wt_dOp_X (a : ℕ) : dOp (X a) = pd a := by
  simp [dOp, dAlg]

private lemma PcO0Wt_dOp_mono_supp (β : ℕ →₀ ℕ) : ∀ (f : V) (E : ℕ),
    (∀ m ∈ f.support, mwt m = E) →
    ∀ m ∈ (dOp (monomial β 1) f).support, mwt m + mwt β = E := by
  induction β using Finsupp.induction with
  | zero =>
    intro f E hf m hm
    have h1 : (monomial (0 : ℕ →₀ ℕ) (1 : ℚ) : V) = 1 := by simp
    rw [h1, map_one, one_apply_eq_self] at hm
    have h0 : mwt (0 : ℕ →₀ ℕ) = 0 := by unfold mwt; simp
    rw [h0, add_zero]
    exact hf m hm
  | single_add a b β' ha hb ih =>
    intro f E hf m hm
    have e1 : (monomial (Finsupp.single a b + β') (1 : ℚ) : V) =
        X a ^ b * monomial β' 1 := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    rw [e1, map_mul, map_pow, PcO0Wt_dOp_X, mul_apply_eq_comp] at hm
    have h2 := PcO0Wt_pd_pow_supp a b (dOp (monomial β' 1) f) (mwt β') E
      (ih f E hf) m hm
    unfold mwt at h2 ⊢
    rw [map_add, Finsupp.weight_single, smul_eq_mul]
    linarith

theorem Nord_monomial_eq_zero (m : ℕ ⊕ ℕ →₀ ℕ) (c : ℚ) {E : ℕ} {f : V} (hf : f ∈ VE E)
    (h : E < dWt m) : Nord (monomial m c) f = 0 := by
  rw [PcO0Wt_nord_monomial]
  have hz : dOp (monomial (Finsupp.sumFinsuppEquivProdFinsupp m).2 1) f = 0 := by
    rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have h1 := PcO0Wt_dOp_mono_supp _ f E ((mem_VE_iff E f).mp hf) x hx
    rw [PcO0Wt_dWt_eq] at h
    omega
  rw [hz, mul_zero, smul_zero]

theorem Nord_mem_VE (y : Sym) (r : ℤ) (hy : y ∈ weightedHomogeneousSubmodule ℚ swt r) {E : ℕ}
    {f : V} (hf : f ∈ VE E) (hr : 0 ≤ (E : ℤ) + r) : Nord y f ∈ VE ((E : ℤ) + r).toNat := by
  rw [mem_weightedHomogeneousSubmodule] at hy
  have hsum : Nord y f = ∑ d ∈ y.support, Nord (monomial d (y.coeff d)) f := by
    conv_lhs => rw [as_sum y]
    rw [map_sum, LinearMap.sum_apply]
  rw [hsum]
  apply Submodule.sum_mem
  intro d hd
  have hwd : Finsupp.weight swt d = r := hy (mem_support_iff.mp hd)
  by_cases hE : E < dWt d
  · rw [Nord_monomial_eq_zero d _ hf hE]
    exact zero_mem _
  · replace hE := not_lt.mp hE
    rw [PcO0Wt_nord_monomial]
    have hW := PcO0Wt_swt_eq d
    have hβ := PcO0Wt_dWt_eq d
    have h1 : dOp (monomial (Finsupp.sumFinsuppEquivProdFinsupp d).2 1) f ∈
        VE (E - mwt (Finsupp.sumFinsuppEquivProdFinsupp d).2) := by
      rw [mem_VE_iff]
      intro x hx
      have := PcO0Wt_dOp_mono_supp _ f E ((mem_VE_iff E f).mp hf) x hx
      omega
    have h2 : monomial (Finsupp.sumFinsuppEquivProdFinsupp d).1 (1 : ℚ) ∈
        VE (mwt (Finsupp.sumFinsuppEquivProdFinsupp d).1) :=
      (mem_weightedHomogeneousSubmodule ℚ wt _ _).mpr
        (isWeightedHomogeneous_monomial wt _ 1 rfl)
    have h3 : monomial (Finsupp.sumFinsuppEquivProdFinsupp d).1 (1 : ℚ) *
        dOp (monomial (Finsupp.sumFinsuppEquivProdFinsupp d).2 1) f ∈
        VE (mwt (Finsupp.sumFinsuppEquivProdFinsupp d).1 +
          (E - mwt (Finsupp.sumFinsuppEquivProdFinsupp d).2)) :=
      (mem_weightedHomogeneousSubmodule ℚ wt _ _).mpr
        (IsWeightedHomogeneous.mul ((mem_weightedHomogeneousSubmodule ℚ wt _ _).mp h2)
          ((mem_weightedHomogeneousSubmodule ℚ wt _ _).mp h1))
    have hnat : ((E : ℤ) + r).toNat =
        mwt (Finsupp.sumFinsuppEquivProdFinsupp d).1 +
          (E - mwt (Finsupp.sumFinsuppEquivProdFinsupp d).2) := by
      have : (E : ℤ) + r = ((mwt (Finsupp.sumFinsuppEquivProdFinsupp d).1 +
          (E - mwt (Finsupp.sumFinsuppEquivProdFinsupp d).2) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (show mwt (Finsupp.sumFinsuppEquivProdFinsupp d).2 ≤ E by omega)]
        omega
      rw [this, Int.toNat_natCast]
    rw [hnat]
    exact Submodule.smul_mem _ _ h3

theorem Nord_eq_zero_of_neg (y : Sym) (r : ℤ) (hy : y ∈ weightedHomogeneousSubmodule ℚ swt r)
    {E : ℕ} {f : V} (hf : f ∈ VE E) (hr : (E : ℤ) + r < 0) : Nord y f = 0 := by
  rw [mem_weightedHomogeneousSubmodule] at hy
  have hsum : Nord y f = ∑ d ∈ y.support, Nord (monomial d (y.coeff d)) f := by
    conv_lhs => rw [as_sum y]
    rw [map_sum, LinearMap.sum_apply]
  rw [hsum]
  apply Finset.sum_eq_zero
  intro d hd
  have hwd : Finsupp.weight swt d = r := hy (mem_support_iff.mp hd)
  by_cases hE : E < dWt d
  · exact Nord_monomial_eq_zero d _ hf hE
  · exfalso
    have hW := PcO0Wt_swt_eq d
    have hβ := PcO0Wt_dWt_eq d
    replace hE := not_lt.mp hE
    omega

end RingCSP.Rcsp.Pc
