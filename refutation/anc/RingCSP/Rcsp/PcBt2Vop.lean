module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcBt1L1
public import RingCSP.Rcsp.PcO2Rec
public import RingCSP.Rcsp.PcO1Vop
public import RingCSP.Rcsp.PcN1Mono
public import RingCSP.Rcsp.PcD0Perp

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private theorem PcBt2Vop_nab_mem (k : ℕ) (hk : 1 ≤ k) {E : ℕ} {f : V} (hf : f ∈ VE E) :
    nab k f ∈ VE (E - k) := by
  rw [← perp_t k hk]
  exact perp_mem_VE (t_mem_VE k hk) hf

private theorem PcBt2Vop_num (W : ℕ) :
    W * 2 ^ W + W * 4 ^ W * W ≤ (2 * W + 2) ^ 3 * 4 ^ W := by
  have h1 : 2 ^ W ≤ 4 ^ W := Nat.pow_le_pow_left (by norm_num) W
  have h2 : W + W * W ≤ (2 * W + 2) ^ 3 := by nlinarith
  calc W * 2 ^ W + W * 4 ^ W * W ≤ W * 4 ^ W + W * 4 ^ W * W := by gcongr
    _ = (W + W * W) * 4 ^ W := by ring
    _ ≤ (2 * W + 2) ^ 3 * 4 ^ W := by gcongr

private theorem PcBt2Vop_K_ge_one (W : ℕ) : (1 : ℚ) ≤ (((2 * W + 2) ^ 3 * 4 ^ W : ℕ) : ℚ) := by
  have : 1 ≤ (2 * W + 2) ^ 3 * 4 ^ W := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact_mod_cast this

private theorem PcBt2Vop_main (K : ℚ) (W : ℕ) (hK1 : 1 ≤ K)
    (hnum : (W : ℚ) * 2 ^ W + W * 4 ^ W * W ≤ K) (μ : Multiset ℕ) (hμ : PosParts μ) (E : ℕ)
    (r : ℤ) (f : V) (hf : f ∈ VE E) (hE : E ≤ W) (hr : (E : ℤ) + r ≤ W) (hμW : μ.sum ≤ W) :
    l1 (vop (tpowM μ) r f) ≤ K ^ μ.card * l1 f := by
  induction μ using Multiset.induction_on generalizing r E f with
  | empty =>
    have h1 : tpowM (0 : Multiset ℕ) = 1 := by simp [tpowM]
    rw [h1, vop_one]
    simp only [Multiset.card_zero, pow_zero, one_mul]
    split_ifs
    · exact le_refl _
    · rw [LinearMap.zero_apply, show l1 0 = 0 by simp [l1]]
      exact l1_nonneg f
  | cons n μ' ih =>
    have hn : 1 ≤ n := hμ n (Multiset.mem_cons_self _ _)
    have hμ' : PosParts μ' := fun p hp => hμ p (Multiset.mem_cons_of_mem hp)
    have hsum : n + μ'.sum ≤ W := by simpa using hμW
    have hμ'W : μ'.sum ≤ W := by omega
    have htp : tpowM (n ::ₘ μ') = t n * tpowM μ' := by simp [tpowM]
    rw [htp, vop_t_mul n hn _ r E f hf]
    have hB0 : 0 ≤ K ^ μ'.card * l1 f := mul_nonneg (pow_nonneg (by linarith) _) (l1_nonneg f)
    have hTW : ((E : ℤ) + r).toNat ≤ W := by omega
    -- first sum
    have hS1 : l1 (∑ l ∈ Finset.Icc n ((E : ℤ) + r).toNat,
          ((l - 1).choose (n - 1) : ℚ) • (t l * vop (tpowM μ') (r - (l : ℤ)) f)) ≤
        ((W : ℚ) * 2 ^ W) * (K ^ μ'.card * l1 f) := by
      refine (l1_sum_le _ _).trans ?_
      have hterm : ∀ l ∈ Finset.Icc n ((E : ℤ) + r).toNat,
          l1 (((l - 1).choose (n - 1) : ℚ) • (t l * vop (tpowM μ') (r - (l : ℤ)) f)) ≤ 2 ^ W * (K ^ μ'.card * l1 f) := by
        intro l hl
        rw [Finset.mem_Icc] at hl
        rw [l1_smul, l1_t_mul l (by omega)]
        have hc : ((l - 1).choose (n - 1) : ℚ) ≤ 2 ^ W := by
          have : (l - 1).choose (n - 1) ≤ 2 ^ W :=
            (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          exact_mod_cast this
        have hv := ih hμ' E (r - (l : ℤ)) f hf hE (by omega) hμ'W
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul hc hv (l1_nonneg _) (by positivity)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : ((Finset.Icc n ((E : ℤ) + r).toNat).card : ℚ) ≤ W := by
        have : (Finset.Icc n ((E : ℤ) + r).toNat).card ≤ W := by rw [Nat.card_Icc]; omega
        exact_mod_cast this
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hB0
    -- second sum
    have hS2 : l1 (∑ k ∈ Finset.Icc 1 E,
          ((-1 : ℚ) ^ (n - 1) * ((k + n - 1).choose (n - 1) : ℚ)) •
            vop (tpowM μ') (r + (k : ℤ)) (nab k f)) ≤ ((W : ℚ) * 4 ^ W * W) * (K ^ μ'.card * l1 f) := by
      refine (l1_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ Finset.Icc 1 E,
          l1 (((-1 : ℚ) ^ (n - 1) * ((k + n - 1).choose (n - 1) : ℚ)) •
            vop (tpowM μ') (r + (k : ℤ)) (nab k f)) ≤ 4 ^ W * (W * (K ^ μ'.card * l1 f)) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [l1_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hc : ((k + n - 1).choose (n - 1) : ℚ) ≤ 4 ^ W := by
          have : (k + n - 1).choose (n - 1) ≤ 4 ^ W := by
            refine (Nat.choose_le_two_pow _ _).trans ?_
            rw [show (4 : ℕ) ^ W = 2 ^ (2 * W) by rw [pow_mul]; norm_num]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        have hnab := PcBt2Vop_nab_mem k hk.1 hf
        have hv := ih hμ' (E - k) (r + (k : ℤ)) (nab k f) hnab (by omega) (by push_cast [Nat.cast_sub hk.2]; omega) hμ'W
        have hnl := l1_nab_le k hk.1 hf
        have hv2 : l1 (vop (tpowM μ') (r + (k : ℤ)) (nab k f)) ≤ W * (K ^ μ'.card * l1 f) := by
          refine hv.trans ?_
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left (hnl.trans ?_) (pow_nonneg (by linarith) _)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hE) (l1_nonneg f)
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul hc hv2 (l1_nonneg _) (by positivity)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      push_cast
      have hc : (((E + 1 - 1 : ℕ)) : ℚ) ≤ W := by
        have : E + 1 - 1 ≤ W := by omega
        exact_mod_cast this
      calc ((E + 1 - 1 : ℕ) : ℚ) * (4 ^ W * (W * (K ^ μ'.card * l1 f))) ≤ (W : ℚ) * (4 ^ W * (W * (K ^ μ'.card * l1 f))) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (W : ℚ) * 4 ^ W * W * (K ^ μ'.card * l1 f) := by ring
    refine (l1_add_le _ _).trans ?_
    refine (add_le_add hS1 hS2).trans ?_
    rw [← add_mul, Multiset.card_cons, pow_succ]
    calc ((W : ℚ) * 2 ^ W + W * 4 ^ W * W) * (K ^ μ'.card * l1 f)
        ≤ K * (K ^ μ'.card * l1 f) := mul_le_mul_of_nonneg_right hnum hB0
      _ = K ^ μ'.card * K * l1 f := by ring

theorem l1_vop_tpowM_le (μ : Multiset ℕ) (hμ : PosParts μ) (W E : ℕ) (r : ℤ) (f : V)
    (hf : f ∈ VE E) (hE : E ≤ W) (hr : (E : ℤ) + r ≤ W) (hμW : μ.sum ≤ W) :
    l1 (vop (tpowM μ) r f) ≤ (((2 * W + 2) ^ 3 * 4 ^ W : ℕ) : ℚ) ^ μ.card * l1 f := by
  exact PcBt2Vop_main _ W (PcBt2Vop_K_ge_one W) (by exact_mod_cast PcBt2Vop_num W) μ hμ E r f hf hE hr hμW

theorem l1_vop_le (a : V) (W E : ℕ) (r : ℤ) (f : V) (ha : WtLe a W) (hf : f ∈ VE E)
    (hE : E ≤ W) (hr : (E : ℤ) + r ≤ W) :
    l1 (vop a r f) ≤ (((2 * W + 2) ^ 3 * 4 ^ W : ℕ) : ℚ) ^ W * l1 a * l1 f := by
  have hK1 := PcBt2Vop_K_ge_one W
  set K : ℚ := (((2 * W + 2) ^ 3 * 4 ^ W : ℕ) : ℚ) with hK
  have key : ∀ m ∈ a.support, l1 (vop (monomial m 1) r f) ≤ K ^ W * l1 f := by
    intro m hm
    obtain ⟨h1, h2, h3⟩ := monomial_one_eq_tpowM m
    rw [h1]
    refine (l1_vop_tpowM_le _ h2 W E r f hf hE hr (h3 ▸ ha m hm)).trans ?_
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 ?_) (l1_nonneg f)
    have hc := Multiset.card_nsmul_le_sum (s := Multiset.map (· + 1) (Finsupp.toMultiset m))
      (a := 1) h2
    rw [smul_eq_mul, mul_one, h3] at hc
    exact hc.trans (ha m hm)
  have hz : vop (0 : V) r = 0 := by simpa using vop_smul 0 0 r
  let φ : V →+ V :=
    { toFun := fun b => vop b r f
      map_zero' := by simp only [hz, LinearMap.zero_apply]
      map_add' := fun x y => by simp only [vop_add, LinearMap.add_apply] }
  have hsum : vop a r f = ∑ m ∈ a.support, a.coeff m • vop (monomial m 1) r f := by
    have e1 : vop a r f = φ a := rfl
    conv_lhs => rw [e1, a.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    show vop (monomial m (a.coeff m)) r f = _
    rw [show monomial m (a.coeff m) = a.coeff m • monomial m (1 : ℚ) by
      rw [smul_monomial, smul_eq_mul, mul_one], vop_smul, LinearMap.smul_apply]
  rw [hsum]
  refine (l1_sum_le _ _).trans ?_
  calc ∑ m ∈ a.support, l1 (a.coeff m • vop (monomial m 1) r f)
      ≤ ∑ m ∈ a.support, |a.coeff m| * (K ^ W * l1 f) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [l1_smul]
        exact mul_le_mul_of_nonneg_left (key m hm) (abs_nonneg _)
    _ = K ^ W * l1 a * l1 f := by
        rw [← Finset.sum_mul]
        show _ = K ^ W * (∑ m ∈ a.support, |a.coeff m|) * l1 f
        ring

end RingCSP.Rcsp.Pc
