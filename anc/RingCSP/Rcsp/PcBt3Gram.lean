module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcBt1L1
public import RingCSP.Rcsp.PcD6Dual
public import RingCSP.Rcsp.PcD0Hall
public import RingCSP.Rcsp.PcB3Coord
public import RingCSP.Rcsp.PcN1Mono
public import RingCSP.Rcsp.PcN1Homog

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma PcBt3Gram_l1_one : l1 (1 : V) = 1 := by
  rw [← C_1, C_apply, l1_monomial, abs_one]

private lemma PcBt3Gram_l1_pow_le (F : V) (n : ℕ) : l1 (F ^ n) ≤ l1 F ^ n := by
  induction n with
  | zero => simp [PcBt3Gram_l1_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (l1_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (l1_nonneg _))

private lemma PcBt3Gram_l1_prod_le {ι : Type*} (s : Finset ι) (F : ι → V) :
    l1 (∏ i ∈ s, F i) ≤ ∏ i ∈ s, l1 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PcBt3Gram_l1_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (l1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (l1_nonneg _))

private lemma PcBt3Gram_l1_t (j : ℕ) : l1 (t j) = 1 := by
  rw [t, X, l1_monomial, abs_one]

private lemma PcBt3Gram_l1_Phi_X (i : ℕ) : l1 (Phi (X i)) ≤ 2 ^ (i + 1) := by
  rw [Phi, aeval_X, l1_smul]
  have h1 : |(-1 : ℚ) ^ i| = 1 := by simp
  rw [h1, one_mul]
  refine (l1_sum_le _ _).trans ?_
  simp_rw [l1_smul, PcBt3Gram_l1_t, mul_one, Nat.abs_cast]
  have hN : (∑ j ∈ Finset.Icc 1 (i + 1), (i + 1).choose j) ≤ 2 ^ (i + 1) := by
    rw [← Nat.sum_range_choose]
    apply Finset.sum_le_sum_of_subset
    intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  exact_mod_cast hN

private lemma PcBt3Gram_l1_eq_sum (f : V) (S : Finset (ℕ →₀ ℕ)) (hS : f.support ⊆ S) :
    l1 f = ∑ m ∈ S, |f.coeff m| := by
  unfold l1
  apply Finset.sum_subset hS
  intro m _ hm
  rw [notMem_support_iff.mp hm, abs_zero]

private lemma PcBt3Gram_l1_Phi_monomial (m : ℕ →₀ ℕ) (c : ℚ) :
    l1 (Phi (monomial m c)) ≤ |c| * 2 ^ mwt m := by
  rw [Phi, aeval_monomial, algebraMap_eq, C_mul', l1_smul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finsupp.prod]
  refine (PcBt3Gram_l1_prod_le _ _).trans ?_
  have hw : mwt m = ∑ i ∈ m.support, (i + 1) * m i := by
    rw [mwt, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [wt, mul_comm]
  rw [hw, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · intro i _; exact l1_nonneg _
  intro i _
  rw [pow_mul]
  refine (PcBt3Gram_l1_pow_le _ _).trans ?_
  have := PcBt3Gram_l1_Phi_X i
  rw [Phi, aeval_X] at this
  exact pow_le_pow_left₀ (l1_nonneg _) this _

theorem l1_Phi_le (f : V) (W : ℕ) (hf : WtLe f W) : l1 (Phi f) ≤ 2 ^ W * l1 f := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine (l1_sum_le _ _).trans ?_
  rw [l1, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  refine (PcBt3Gram_l1_Phi_monomial m _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hf m hm)) (abs_nonneg _)

private lemma PcBt3Gram_l1_wcomp_eq (n : ℕ) (a : V) :
    l1 (wcomp n a) = ∑ m ∈ a.support, if mwt m = n then |a.coeff m| else 0 := by
  classical
  have hsub : (wcomp n a).support ⊆ a.support := by
    intro m hm
    rw [mem_support_iff] at hm ⊢
    intro h0
    apply hm
    rw [wcomp, coeff_weightedHomogeneousComponent, h0]
    simp
  rw [PcBt3Gram_l1_eq_sum _ _ hsub]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [wcomp, coeff_weightedHomogeneousComponent]
  unfold mwt
  split_ifs <;> simp

theorem l1_abr_le (a : V) (h i : ℕ) : l1 (abr a h i) ≤ 4 ^ h * l1 a := by
  classical
  unfold abr
  refine (l1_sum_le _ _).trans ?_
  simp_rw [l1_smul, Nat.abs_cast]
  have hC : ∀ h' ∈ Finset.range (h + 1), (((h' + h).choose i : ℕ) : ℚ) ≤ 4 ^ h := by
    intro h' hh'
    rw [Finset.mem_range] at hh'
    have h1 : (h' + h).choose i ≤ 4 ^ h := by
      refine (Nat.choose_le_two_pow _ _).trans ?_
      rw [show (4 : ℕ) ^ h = 2 ^ (2 * h) by rw [pow_mul]; norm_num]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1
  calc ∑ h' ∈ Finset.range (h + 1), (((h' + h).choose i : ℕ) : ℚ) * l1 (wcomp h' a)
      ≤ ∑ h' ∈ Finset.range (h + 1), 4 ^ h * l1 (wcomp h' a) :=
        Finset.sum_le_sum fun h' hh' => mul_le_mul_of_nonneg_right (hC h' hh') (l1_nonneg _)
    _ = 4 ^ h * ∑ h' ∈ Finset.range (h + 1), l1 (wcomp h' a) := by rw [Finset.mul_sum]
    _ ≤ 4 ^ h * l1 a := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp_rw [PcBt3Gram_l1_wcomp_eq]
      rw [Finset.sum_comm, l1]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [Finset.sum_ite_eq]
      split_ifs
      · exact le_rfl
      · exact abs_nonneg _

private lemma PcBt3Gram_pow_mul_fact (k c : ℕ) : k ^ c * c.factorial ≤ (k * c).factorial := by
  induction c with
  | zero => simp
  | succ c ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have e : (j + 1) * (c + 1) = (j + 1) * c + j + 1 := by ring
    rw [e, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
    have h2 : ((j + 1) * c).factorial ≤ ((j + 1) * c + j).factorial :=
      Nat.factorial_le (by omega)
    calc (j + 1) ^ c * (j + 1) * ((c + 1) * c.factorial)
        = ((j + 1) ^ c * c.factorial) * ((j + 1) * (c + 1)) := by ring
      _ ≤ ((j + 1) * c + j).factorial * ((j + 1) * c + j + 1) :=
          Nat.mul_le_mul (ih.trans h2) (by rw [e])
      _ = ((j + 1) * c + j + 1) * ((j + 1) * c + j).factorial := by ring

private lemma PcBt3Gram_zM_le (s : Multiset ℕ) : zM s ≤ s.sum.factorial := by
  classical
  unfold zM
  rw [Finset.sum_multiset_count]
  calc ∏ k ∈ s.toFinset, k ^ s.count k * (s.count k).factorial
      ≤ ∏ k ∈ s.toFinset, (s.count k • k).factorial := by
        apply Finset.prod_le_prod₀
        · intro i _; exact Nat.zero_le _
        intro k _
        rw [smul_eq_mul, mul_comm (s.count k)]
        exact PcBt3Gram_pow_mul_fact _ _
    _ ≤ (∑ k ∈ s.toFinset, s.count k • k).factorial :=
        Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum _ _)

private lemma PcBt3Gram_hall_zero_left (g : V) : hall 0 g = 0 := by
  have := hall_smul_left 0 0 g
  simpa using this

private lemma PcBt3Gram_hall_zero_right (f : V) : hall f 0 = 0 := by
  have := hall_smul_right 0 f 0
  simpa using this

private lemma PcBt3Gram_hall_sum_left {ι : Type*} (s : Finset ι) (F : ι → V) (g : V) :
    hall (∑ i ∈ s, F i) g = ∑ i ∈ s, hall (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PcBt3Gram_hall_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hall_add_left, ih]

private lemma PcBt3Gram_hall_sum_right {ι : Type*} (s : Finset ι) (f : V) (G : ι → V) :
    hall f (∑ i ∈ s, G i) = ∑ i ∈ s, hall f (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PcBt3Gram_hall_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hall_add_right, ih]

private lemma PcBt3Gram_hall_mono (E : ℕ) (m m' : ℕ →₀ ℕ) (hm : mwt m = E) :
    |hall (monomial m 1) (monomial m' 1)| ≤ E.factorial := by
  obtain ⟨e1, p1, s1⟩ := monomial_one_eq_tpowM m
  obtain ⟨e2, p2, _⟩ := monomial_one_eq_tpowM m'
  rw [e1, e2, hall_tpowM _ _ p1 p2]
  split_ifs with h
  · rw [abs_of_nonneg (by positivity)]
    have := PcBt3Gram_zM_le (Multiset.map (· + 1) (Finsupp.toMultiset m))
    rw [s1, hm] at this
    exact_mod_cast this
  · simp

theorem abs_hall_le (E : ℕ) {f g : V} (hf : f ∈ VE E) (hg : g ∈ VE E) :
    |hall f g| ≤ (E.factorial : ℚ) * l1 f * l1 g := by
  have hfE := (mem_VE_iff E f).mp hf
  have key : ∀ (p : V), p = ∑ m ∈ p.support, p.coeff m • monomial m (1 : ℚ) := by
    intro p
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hexp : hall f g = ∑ m ∈ f.support, ∑ m' ∈ g.support,
      f.coeff m * (g.coeff m' * hall (monomial m 1) (monomial m' 1)) := by
    conv_lhs => rw [key f, key g, PcBt3Gram_hall_sum_left]
    simp_rw [PcBt3Gram_hall_sum_right, hall_smul_left, hall_smul_right]
  rw [hexp]
  refine (Finset.abs_sum_le_sum_abs (G := ℚ) _ _).trans ?_
  rw [l1, l1, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  refine (Finset.abs_sum_le_sum_abs (G := ℚ) _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m' _ => ?_
  rw [abs_mul, abs_mul]
  have := PcBt3Gram_hall_mono E m m' (hfE m hm)
  calc |f.coeff m| * (|g.coeff m'| * |hall (monomial m 1) (monomial m' 1)|)
      ≤ |f.coeff m| * (|g.coeff m'| * E.factorial) := by gcongr
    _ = E.factorial * (|f.coeff m| * |g.coeff m'|) := by ring

theorem abs_gram_le (E : ℕ) (μ ν : Nat.Partition E) : |gram E μ ν| ≤ E.factorial := by
  have h1 : hP μ ∈ VE E := by simpa [hP, μ.parts_sum] using hM_mem_VE μ.parts
  have h2 : eP ν ∈ VE E := by simpa [eP, ν.parts_sum] using eM_mem_VE ν.parts
  refine (abs_hall_le E h1 h2).trans ?_
  have a1 : l1 (hP μ) ≤ 1 := l1_hM_le _
  have a2 : l1 (eP ν) ≤ 1 := l1_eM_le _
  have a3 : (0 : ℚ) ≤ E.factorial := by positivity
  calc (E.factorial : ℚ) * l1 (hP μ) * l1 (eP ν) ≤ E.factorial * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left a1 a3) a2 (l1_nonneg _) (by rw [mul_one]; exact a3)
    _ = E.factorial := by ring

theorem abs_gramInv_le (E : ℕ) (μ ν : Nat.Partition E) :
    |(gram E)⁻¹ μ ν| ≤ ((pcount E).factorial : ℚ) * (E.factorial : ℚ) ^ pcount E := by
  classical
  have hdetInt : ∀ B : Matrix (Nat.Partition E) (Nat.Partition E) ℚ,
      (∀ i j, ∃ z : ℤ, B i j = z) → ∃ z : ℤ, B.det = z := by
    intro B hB
    choose Z hZ using hB
    refine ⟨(Matrix.of Z).det, ?_⟩
    have hBZ : B = (Int.castRingHom ℚ).mapMatrix (Matrix.of Z) := by
      ext i j; simp [hZ]
    rw [hBZ, ← RingHom.map_det]
    rfl
  have hinv : |Ring.inverse (gram E).det| ≤ 1 := by
    by_cases h0 : (gram E).det = 0
    · rw [h0, Ring.inverse_zero, abs_zero]; norm_num
    obtain ⟨a, ha⟩ := hdetInt _ (gram_int E)
    obtain ⟨b, hb⟩ := hdetInt _ (gramInv_int E)
    rw [Matrix.det_nonsing_inv] at hb
    rw [hb]
    have hab : (a : ℚ) * b = 1 := by
      rw [← ha, ← hb, Ring.inverse_eq_inv', mul_inv_cancel₀ h0]
    have hab' : a * b = 1 := by exact_mod_cast hab
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hab' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hadj : |(gram E).adjugate μ ν| ≤ ((pcount E).factorial : ℚ) * (E.factorial : ℚ) ^ pcount E := by
    rw [Matrix.adjugate_apply]
    have hx : ∀ i j, AbsoluteValue.abs (((gram E).updateRow ν (Pi.single μ 1)) i j) ≤
        (E.factorial : ℚ) := by
      intro i j
      rw [Matrix.updateRow_apply]
      split_ifs
      · have h1 : (1 : ℚ) ≤ E.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero E)
        refine le_trans ?_ h1
        rcases eq_or_ne j μ with rfl | hj
        · simp
        · simp [hj]
      · exact abs_gram_le E i j
    have := Matrix.det_le hx
    simpa [pcount, nsmul_eq_mul] using this
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul]
  calc |Ring.inverse (gram E).det| * |(gram E).adjugate μ ν|
      ≤ 1 * (((pcount E).factorial : ℚ) * (E.factorial : ℚ) ^ pcount E) :=
        mul_le_mul hinv hadj (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem l1_dualF_le (E : ℕ) (ν : Nat.Partition E) :
    l1 (dualF E ν) ≤ (pcount E : ℚ) * (pcount E).factorial * (E.factorial : ℚ) ^ pcount E := by
  unfold dualF
  refine (l1_sum_le _ _).trans ?_
  calc ∑ ρ, l1 ((gram E)⁻¹ ν ρ • hP ρ)
      ≤ ∑ _ρ : Nat.Partition E, ((pcount E).factorial : ℚ) * (E.factorial : ℚ) ^ pcount E := by
        refine Finset.sum_le_sum fun ρ _ => ?_
        rw [l1_smul]
        have := abs_gramInv_le E ν ρ
        have h1 : l1 (hP ρ) ≤ 1 := l1_hM_le _
        calc |(gram E)⁻¹ ν ρ| * l1 (hP ρ) ≤ |(gram E)⁻¹ ν ρ| * 1 :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ ≤ _ := by rw [mul_one]; exact this
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pcount]
        ring

theorem abs_coordE_le (E : ℕ) (ν : Nat.Partition E) (v : V) :
    |coordE E ν v| ≤
      (E.factorial : ℚ) * ((pcount E : ℚ) * (pcount E).factorial * (E.factorial : ℚ) ^ pcount E) *
        l1 v := by
  rw [coordE_eq_hall]
  have hw : wcomp E v ∈ VE E := by
    unfold wcomp VE
    rw [mem_weightedHomogeneousSubmodule]
    exact weightedHomogeneousComponent_isWeightedHomogeneous E v
  refine (abs_hall_le E (dualF_mem_VE E ν) hw).trans ?_
  have a3 : (0 : ℚ) ≤ E.factorial := by positivity
  have b1 := l1_dualF_le E ν
  have b2 := l1_wcomp_le E v
  exact mul_le_mul (mul_le_mul_of_nonneg_left b1 a3) b2 (l1_nonneg _)
    (mul_nonneg a3 ((l1_nonneg _).trans b1))

end RingCSP.Rcsp.Pc
