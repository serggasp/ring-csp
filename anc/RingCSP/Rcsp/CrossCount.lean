module

public import RingCSP.Rcsp.CrossDefs

@[expose] public section

namespace RingCSP.Rcsp.Cross

open Finset

variable {lam : ℕ}

/-! ### Helper lemmas -/

private lemma cc_abs_RL_val_le (c : RL) (z z' : Bool) : |c.val z z'| ≤ 1 := by
  cases c <;> cases z <;> cases z' <;> simp [RL.val, sgn, chi]

private lemma cc_abs_RL_partner_le (c : RL) (z z' : Bool) : |c.partner z z'| ≤ 1 := by
  cases c <;> cases z <;> cases z' <;> simp [RL.partner, chi]

private lemma cc_abs_CL_val_le (c : CL) (z z' : Bool) : |c.val z z'| ≤ 1 := by
  cases c <;> cases z <;> cases z' <;> simp [CL.val, eta, chi]

private lemma cc_abs_CL_partner_le (c : CL) (z z' : Bool) : |c.partner z z'| ≤ 1 := by
  cases c <;> cases z <;> cases z' <;> simp [CL.partner, chi]

private lemma cc_abs_sgn_le (z z' : Bool) : |sgn z z'| ≤ 1 := by
  cases z <;> cases z' <;> simp [sgn]

private lemma cc_abs_eta_le (z z' : Bool) : |eta z z'| ≤ 1 := by
  cases z <;> cases z' <;> simp [eta]

private lemma cc_abs_mul_le_one {x y : ℤ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg x, abs_nonneg y]

private lemma cc_abs_prod_le_one {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) (h : ∀ i, |f i| ≤ 1) :
    |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact cc_abs_mul_le_one (h a) ih

private lemma cc_abs_sum_filter_le (lam : ℕ) (P : Finset (Fin lam) → Prop) [DecidablePred P]
    (t : Finset (Fin lam) → ℤ) (h : ∀ S, |t S| ≤ 1) :
    |∑ S ∈ (univ : Finset (Finset (Fin lam))).filter P, t S| ≤ 2 ^ lam := by
  calc |∑ S ∈ (univ : Finset (Finset (Fin lam))).filter P, t S|
      ≤ ∑ S ∈ (univ : Finset (Finset (Fin lam))).filter P, |t S| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ (univ : Finset (Finset (Fin lam))).filter P, (1 : ℤ) :=
        Finset.sum_le_sum fun S _ => h S
    _ = (((univ : Finset (Finset (Fin lam))).filter P).card : ℤ) := by simp
    _ ≤ ((univ : Finset (Finset (Fin lam))).card : ℤ) := by
        exact_mod_cast Finset.card_filter_le _ _
    _ = 2 ^ lam := by simp [Finset.card_univ, Fintype.card_finset]

private lemma cc_abs_D0_le (x y u v : Bool) : |D0 x y u v| ≤ 1 :=
  cc_abs_mul_le_one (cc_abs_eta_le _ _) (cc_abs_eta_le _ _)

private lemma cc_abs_D1_le (x y u v : Bool) : |D1 x y u v| ≤ 1 := by
  unfold D1
  rw [abs_neg]
  exact cc_abs_mul_le_one (cc_abs_sgn_le _ _) (cc_abs_sgn_le _ _)

private lemma cc_abs_term_le (S : Finset (Fin lam)) (x y u v : Word lam) :
    |term S x y u v| ≤ 1 := by
  unfold term
  exact cc_abs_mul_le_one
    (cc_abs_prod_le_one _ _ (fun i => cc_abs_D1_le _ _ _ _))
    (cc_abs_prod_le_one _ _ (fun i => cc_abs_D0_le _ _ _ _))

private lemma cc_sum_RL : ∑ c : RL, ((1 : ℝ) / 3) ^ (if c = RL.s then 0 else 1) = 2 := by
  rw [show (Finset.univ : Finset RL) = {RL.s, RL.c00, RL.c11, RL.c10} from rfl]
  norm_num [Finset.sum_insert]

private lemma cc_sum_CL : ∑ c : CL, ((1 : ℝ) / 3) ^ (if c = CL.e then 0 else 1) = 2 := by
  rw [show (Finset.univ : Finset CL) = {CL.e, CL.c11, CL.c01, CL.c10} from rfl]
  norm_num [Finset.sum_insert]

private lemma cc_conv (lam : ℕ) : Real.sqrt 3 ^ lam * 2 ^ lam = (12 : ℝ) ^ ((lam : ℝ) / 2) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h12 : ((2 : ℝ) * Real.sqrt 3) ^ (2 : ℝ) = 12 := by
    rw [Real.rpow_two, mul_pow, hsq]; norm_num
  calc Real.sqrt 3 ^ lam * 2 ^ lam = ((2 : ℝ) * Real.sqrt 3) ^ lam := by
        rw [mul_pow]; ring
    _ = ((2 : ℝ) * Real.sqrt 3) ^ ((lam : ℝ)) := (Real.rpow_natCast _ _).symm
    _ = (((2 : ℝ) * Real.sqrt 3) ^ (2 : ℝ)) ^ ((lam : ℝ) / 2) := by
        rw [← Real.rpow_mul (show (0 : ℝ) ≤ 2 * Real.sqrt 3 by positivity)]
        congr 1
        ring
    _ = (12 : ℝ) ^ ((lam : ℝ) / 2) := by rw [h12]

private lemma cc_pow_bound {k lam : ℕ} (hk : 2 * k ≤ lam) :
    (1 : ℝ) ≤ ((1 : ℝ) / 3) ^ k * Real.sqrt 3 ^ lam := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : (1 : ℝ) ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have h1 : (3 : ℝ) ^ k ≤ Real.sqrt 3 ^ lam := by
    calc (3 : ℝ) ^ k = (Real.sqrt 3 ^ 2) ^ k := by rw [hsq]
      _ = Real.sqrt 3 ^ (2 * k) := by rw [← pow_mul]
      _ ≤ Real.sqrt 3 ^ lam := pow_le_pow_right₀ hs1 hk
  have h3 : ((1 : ℝ) / 3) ^ k * (3 : ℝ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  calc (1 : ℝ) = ((1 : ℝ) / 3) ^ k * (3 : ℝ) ^ k := h3.symm
    _ ≤ ((1 : ℝ) / 3) ^ k * Real.sqrt 3 ^ lam :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Counting bound: a set of words in which each word has at most `lam/2` letters other
than the distinguished letter `a` has at most `12^{lam/2}` elements. -/
private lemma cc_card_le_weight {α : Type} [Fintype α] [DecidableEq α] (a : α)
    (hsum : ∑ c : α, ((1 : ℝ) / 3) ^ (if c = a then 0 else 1) = 2)
    (S : Finset (Fin lam → α))
    (hS : ∀ ω ∈ S, 2 * (univ.filter fun i => ω i ≠ a).card ≤ lam) :
    (S.card : ℝ) ≤ (12 : ℝ) ^ ((lam : ℝ) / 2) := by
  have hw : ∀ ω : Fin lam → α, ∏ i, ((1 : ℝ) / 3) ^ (if ω i = a then 0 else 1)
      = ((1 : ℝ) / 3) ^ (univ.filter fun i => ω i ≠ a).card := by
    intro ω
    rw [Finset.prod_pow_eq_pow_sum, Finset.card_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : ω i = a <;> simp [h]
  have hsumw : ∑ ω : Fin lam → α, ∏ i, ((1 : ℝ) / 3) ^ (if ω i = a then 0 else 1)
      = 2 ^ lam := by
    have h2 : ∏ _i : Fin lam, ∑ c : α, ((1 : ℝ) / 3) ^ (if c = a then 0 else 1)
        = ∑ ω : Fin lam → α, ∏ i, ((1 : ℝ) / 3) ^ (if ω i = a then 0 else 1) :=
      Fintype.prod_sum (fun _ c => ((1 : ℝ) / 3) ^ (if c = a then 0 else 1))
    rw [← h2]
    simp only [hsum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have key : ∀ ω ∈ S, (1 : ℝ) ≤ Real.sqrt 3 ^ lam * ∏ i, ((1 : ℝ) / 3) ^ (if ω i = a then 0 else 1) := by
    intro ω hω
    rw [hw ω, mul_comm]
    exact cc_pow_bound (hS ω hω)
  have hsum_le : ∑ ω ∈ S, Real.sqrt 3 ^ lam * ∏ i, ((1 : ℝ) / 3) ^ (if ω i = a then 0 else 1)
      ≤ ∑ ω : Fin lam → α, Real.sqrt 3 ^ lam * ∏ i, ((1 : ℝ) / 3) ^ (if ω i = a then 0 else 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun ω _ _ => by positivity)
  have hmul : ∑ ω : Fin lam → α, Real.sqrt 3 ^ lam * ∏ i, ((1 : ℝ) / 3) ^ (if ω i = a then 0 else 1)
      = Real.sqrt 3 ^ lam * 2 ^ lam := by
    rw [← Finset.mul_sum, hsumw]
  have hlow : (S.card : ℝ) ≤ ∑ ω ∈ S, Real.sqrt 3 ^ lam * ∏ i, ((1 : ℝ) / 3) ^ (if ω i = a then 0 else 1) := by
    have h1 : (S.card : ℝ) = ∑ _ω ∈ S, (1 : ℝ) := by simp
    rw [h1]
    exact Finset.sum_le_sum fun ω hω => key ω hω
  rw [← cc_conv lam]
  linarith [hlow, hsum_le, hmul]

/-! ### Statements -/

theorem card_Lrow_le (lam : ℕ) : ((Lrow lam).card : ℝ) ≤ (12 : ℝ) ^ ((lam : ℝ) / 2) :=
  cc_card_le_weight RL.s cc_sum_RL (Lrow lam) (fun _ω hω => (Finset.mem_filter.mp hω).2)

theorem card_Lcol_le (lam : ℕ) : ((Lcol lam).card : ℝ) ≤ (12 : ℝ) ^ ((lam : ℝ) / 2) :=
  cc_card_le_weight CL.e cc_sum_CL (Lcol lam) (fun _ω hω => by
    have := (Finset.mem_filter.mp hω).2
    omega)

theorem one_le_card_Lrow (lam : ℕ) : 1 ≤ (Lrow lam).card := by
  have hmem : (fun _ : Fin lam => RL.s) ∈ Lrow lam := by
    simp [Lrow]
  have := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

theorem one_le_card_Lcol (hlam : 1 ≤ lam) : 1 ≤ (Lcol lam).card := by
  have hmem : (fun _ : Fin lam => CL.e) ∈ Lcol lam := by
    simp [Lcol]
    omega
  have := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

theorem abs_tauRow_le (ω : Fin lam → RL) (x y : Word lam) : |tauRow ω x y| ≤ 1 := by
  unfold tauRow
  exact cc_abs_prod_le_one _ (fun i => (ω i).val (x i) (y i))
    (fun i => cc_abs_RL_val_le _ _ _)

theorem abs_tauCol_le (ω : Fin lam → CL) (x u : Word lam) : |tauCol ω x u| ≤ 1 := by
  unfold tauCol
  exact cc_abs_prod_le_one _ (fun i => (ω i).val (x i) (u i))
    (fun i => cc_abs_CL_val_le _ _ _)

theorem abs_betaRow_le (ω : Fin lam → RL) (u v : Word lam) : |betaRow ω u v| ≤ 2 ^ lam := by
  unfold betaRow
  exact cc_abs_sum_filter_le lam _ (fun S => (∏ i ∈ S, -(sgn (u i) (v i)))
      * ∏ i ∈ Sᶜ, (ω i).partner (u i) (v i))
    (fun S => cc_abs_mul_le_one
      (cc_abs_prod_le_one _ _ (fun i => by rw [abs_neg]; exact cc_abs_sgn_le _ _))
      (cc_abs_prod_le_one _ _ (fun i => cc_abs_RL_partner_le _ _ _)))

theorem abs_betaCol_le (ω : Fin lam → CL) (y v : Word lam) : |betaCol ω y v| ≤ 2 ^ lam := by
  unfold betaCol
  exact cc_abs_sum_filter_le lam _ (fun S => (∏ i ∈ S, (ω i).partner (y i) (v i))
      * ∏ i ∈ Sᶜ, eta (y i) (v i))
    (fun S => cc_abs_mul_le_one
      (cc_abs_prod_le_one _ _ (fun i => cc_abs_CL_partner_le _ _ _))
      (cc_abs_prod_le_one _ _ (fun i => cc_abs_eta_le _ _)))

theorem abs_Trow_le (x y u v : Word lam) : |Trow x y u v| ≤ 2 ^ lam := by
  unfold Trow
  exact cc_abs_sum_filter_le lam _ (fun S => term S x y u v)
    (fun S => cc_abs_term_le S x y u v)

theorem abs_Tcol_le (x y u v : Word lam) : |Tcol x y u v| ≤ 2 ^ lam := by
  unfold Tcol
  exact cc_abs_sum_filter_le lam _ (fun S => term S x y u v)
    (fun S => cc_abs_term_le S x y u v)

theorem bitsOf_inj {a b : ℕ} (ha : a < 2 ^ lam) (hb : b < 2 ^ lam)
    (h : bitsOf lam a = bitsOf lam b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < lam
  · exact congrFun h ⟨i, hi⟩
  · have hi' : lam ≤ i := Nat.le_of_not_lt hi
    have h2 : 2 ^ lam ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi'
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha h2),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb h2)]

end RingCSP.Rcsp.Cross
