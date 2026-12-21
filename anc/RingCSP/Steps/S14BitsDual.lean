module

public import RingCSP.Steps.BitsDefs
public import RingCSP.Steps.S13BitsProd
public import RingCSP.Rcsp.PcD0Hall
public import RingCSP.Rcsp.PcD6Dual
public import RingCSP.Rcsp.PcBt1L1

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc

/-- The multiset of parts attached to a monomial exponent `m`: `t^{S14_ms m} = X^m`. -/
private def S14_ms (m : ℕ →₀ ℕ) : Multiset ℕ := Multiset.map (· + 1) (Finsupp.toMultiset m)

private theorem S14_ms_pos (m : ℕ →₀ ℕ) : PosParts (S14_ms m) :=
  (monomial_one_eq_tpowM m).2.1

private theorem S14_ms_sum (m : ℕ →₀ ℕ) : (S14_ms m).sum = mwt m :=
  (monomial_one_eq_tpowM m).2.2

private theorem S14_tpow (m : ℕ →₀ ℕ) : tpowM (S14_ms m) = monomial m (1 : ℚ) :=
  (monomial_one_eq_tpowM m).1.symm

private theorem S14_ms_inj {m m' : ℕ →₀ ℕ} (h : S14_ms m = S14_ms m') : m = m' := by
  have h1 : Finsupp.toMultiset m = Finsupp.toMultiset m' :=
    Multiset.map_injective (fun a b hab => by omega) h
  classical
  have h2 := congrArg Multiset.toFinsupp h1
  rwa [Finsupp.toMultiset_toFinsupp, Finsupp.toMultiset_toFinsupp] at h2

private theorem S14_zM_pos (s : Multiset ℕ) (hs : PosParts s) : 1 ≤ zM s := by
  classical
  unfold zM
  refine Finset.one_le_prod fun k hk => ?_
  have hk1 : 1 ≤ k := hs k (Multiset.mem_toFinset.1 hk)
  have h1 : 1 ≤ k ^ s.count k := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (s.count k).factorial := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  calc 1 = 1 * 1 := by norm_num
    _ ≤ k ^ s.count k * (s.count k).factorial := Nat.mul_le_mul h1 h2

private theorem S14_hall_sum_left {ι : Type*} (s : Finset ι) (F : ι → V) (g : V) :
    hall (∑ i ∈ s, F i) g = ∑ i ∈ s, hall (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : hall 0 g = 0 := by
      have := hall_smul_left 0 0 g
      simpa using this
    simpa using h0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hall_add_left, ih]

/-- The Hall pairing of `f` with the monomial `t^σ` reads off the coefficient. -/
private theorem S14_hall_coeff (f : V) (m : ℕ →₀ ℕ) :
    hall f (tpowM (S14_ms m)) = f.coeff m * zM (S14_ms m) := by
  classical
  have hexp : f = ∑ m' ∈ f.support, f.coeff m' • monomial m' (1 : ℚ) := by
    conv_lhs => rw [f.as_sum]
    exact Finset.sum_congr rfl fun m' _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  have hterm : ∀ m' ∈ f.support,
      hall (f.coeff m' • monomial m' (1 : ℚ)) (tpowM (S14_ms m))
        = if m' = m then f.coeff m' * zM (S14_ms m) else 0 := by
    intro m' _
    rw [hall_smul_left, ← S14_tpow m', hall_tpowM _ _ (S14_ms_pos m') (S14_ms_pos m)]
    by_cases hm : m' = m
    · subst hm
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hm, if_neg fun h => hm (S14_ms_inj h)]
      ring
  conv_lhs => rw [hexp]
  rw [S14_hall_sum_left, Finset.sum_congr rfl hterm, Finset.sum_ite_eq' f.support m]
  by_cases hm : m ∈ f.support
  · rw [if_pos hm]
  · rw [if_neg hm, notMem_support_iff.1 hm, zero_mul]

/-- Coordinates are bounded by the `ℓ¹` norm of the coordinate vector. -/
private theorem S14_abs_coordE_le_el1 (E : ℕ) (ν : Nat.Partition E) (q : V) :
    |coordE E ν q| ≤ el1 E q := by
  unfold el1
  exact Finset.single_le_sum (f := fun β : Nat.Partition E => |coordE E β q|)
    (fun β _ => abs_nonneg _) (Finset.mem_univ ν)

private theorem S14_mwt_term_le (m : ℕ →₀ ℕ) (i : ℕ) : m i * (i + 1) ≤ mwt m := by
  classical
  by_cases hi : i ∈ m.support
  · unfold mwt
    rw [Finsupp.weight_apply, Finsupp.sum]
    have := Finset.single_le_sum (f := fun j => m j • wt j) (fun j _ => Nat.zero_le _) hi
    simpa [wt, smul_eq_mul] using this
  · rw [Finsupp.notMem_support_iff.1 hi, zero_mul]
    exact Nat.zero_le _

/-- A weight-`E` polynomial has at most `(E+1)^E` monomials. -/
private theorem S14_card_support_le (E : ℕ) (f : V) (hf : f ∈ VE E) :
    f.support.card ≤ (E + 1) ^ E := by
  classical
  have hwt := (mem_VE_iff E f).mp hf
  have hcard : Fintype.card (Fin E → Fin (E + 1)) = (E + 1) ^ E := by
    simp
  have hle : f.support.card ≤ Fintype.card (Fin E → Fin (E + 1)) := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn
      (fun m => fun i : Fin E => (⟨min (m i) E, by omega⟩ : Fin (E + 1)))
      (fun m _ => Finset.mem_univ _) ?_
    intro m hm m' hm' h
    have hbound : ∀ (p : ℕ →₀ ℕ), p ∈ f.support → ∀ i, p i * (i + 1) ≤ E := by
      intro p hp i
      have := S14_mwt_term_le p i
      rw [hwt p hp] at this
      exact this
    refine Finsupp.ext fun i => ?_
    by_cases hiE : i < E
    · have := congrFun h ⟨i, hiE⟩
      have h1 : min (m i) E = min (m' i) E := by
        simpa using congrArg Fin.val this
      have h2 := hbound m hm i
      have h3 := hbound m' hm' i
      have h4 : m i ≤ E := by nlinarith [Nat.zero_le (m i)]
      have h5 : m' i ≤ E := by nlinarith [Nat.zero_le (m' i)]
      omega
    · have h2 := hbound m hm i
      have h3 := hbound m' hm' i
      have h6 : m i = 0 := by nlinarith [Nat.zero_le (m i)]
      have h7 : m' i = 0 := by nlinarith [Nat.zero_le (m' i)]
      rw [h6, h7]
  omega

private theorem S14_pow_le (E : ℕ) : (E + 1) ^ E ≤ 2 ^ (E * (E + 1)) := by
  calc (E + 1) ^ E ≤ (2 ^ (E + 1)) ^ E :=
        Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self)) E
    _ = 2 ^ ((E + 1) * E) := by rw [← pow_mul]
    _ = 2 ^ (E * (E + 1)) := by rw [Nat.mul_comm]

private theorem S14_exp_le (c E : ℕ) :
    E * (E + 1) + (E + 1) ^ c ≤ (E + 1) ^ (max c 2 + 1) := by
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · simp
  · have h2 : E * (E + 1) ≤ (E + 1) ^ (max c 2) := by
      calc E * (E + 1) ≤ (E + 1) * (E + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = (E + 1) ^ 2 := by ring
        _ ≤ (E + 1) ^ (max c 2) := Nat.pow_le_pow_right (by omega) (le_max_right c 2)
    have h3 : (E + 1) ^ c ≤ (E + 1) ^ (max c 2) :=
      Nat.pow_le_pow_right (by omega) (le_max_left c 2)
    have h4 : 2 * (E + 1) ^ (max c 2) ≤ (E + 1) ^ (max c 2 + 1) := by
      rw [pow_succ]
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

theorem bits_dualF : ∃ c : ℕ, ∀ (E : ℕ) (ν : Nat.Partition E),
    l1 (dualF E ν) ≤ 2 ^ ((E + 1) ^ c) := by
  classical
  obtain ⟨c, hc⟩ := bits_tpowM
  refine ⟨max c 2 + 1, fun E ν => ?_⟩
  have hdV : dualF E ν ∈ VE E := dualF_mem_VE E ν
  have hwt := (mem_VE_iff E _).mp hdV
  -- coefficientwise bound
  have hcoeff : ∀ m ∈ (dualF E ν).support,
      |(dualF E ν).coeff m| ≤ 2 ^ ((E + 1) ^ c) := by
    intro m hm
    have hmw : mwt m = E := hwt m hm
    have hσsum : (S14_ms m).sum = E := by rw [S14_ms_sum m, hmw]
    have hσV : tpowM (S14_ms m) ∈ VE E := by
      have := tpowM_mem_VE (S14_ms m) (S14_ms_pos m)
      rwa [hσsum] at this
    have hwc : wcomp E (tpowM (S14_ms m)) = tpowM (S14_ms m) := by
      unfold wcomp
      rw [weightedHomogeneousComponent_of_mem hσV, if_pos rfl]
    have hhall : hall (dualF E ν) (tpowM (S14_ms m))
        = (dualF E ν).coeff m * zM (S14_ms m) := S14_hall_coeff _ m
    have hco : coordE E ν (tpowM (S14_ms m))
        = (dualF E ν).coeff m * zM (S14_ms m) := by
      rw [coordE_eq_hall, hwc, hhall]
    have hb1 : el1 E (tpowM (S14_ms m)) ≤ 2 ^ ((E + 1) ^ c) := by
      have := hc (S14_ms m) (S14_ms_pos m)
      rwa [hσsum] at this
    have hb2 : |(dualF E ν).coeff m * zM (S14_ms m)| ≤ 2 ^ ((E + 1) ^ c) :=
      (hco ▸ S14_abs_coordE_le_el1 E ν (tpowM (S14_ms m))).trans hb1
    have hz : (1 : ℚ) ≤ (zM (S14_ms m) : ℚ) := by
      exact_mod_cast S14_zM_pos (S14_ms m) (S14_ms_pos m)
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℚ) ≤ (zM (S14_ms m) : ℚ))] at hb2
    calc |(dualF E ν).coeff m| = |(dualF E ν).coeff m| * 1 := by ring
      _ ≤ |(dualF E ν).coeff m| * (zM (S14_ms m) : ℚ) :=
          mul_le_mul_of_nonneg_left hz (abs_nonneg _)
      _ ≤ 2 ^ ((E + 1) ^ c) := hb2
  have hcard : ((dualF E ν).support.card : ℚ) ≤ ((2 : ℚ) ^ (E * (E + 1))) := by
    have h1 : (dualF E ν).support.card ≤ 2 ^ (E * (E + 1)) :=
      (S14_card_support_le E _ hdV).trans (S14_pow_le E)
    exact_mod_cast h1
  have hsum : l1 (dualF E ν) ≤ ((dualF E ν).support.card : ℚ) * 2 ^ ((E + 1) ^ c) := by
    unfold l1
    calc ∑ m ∈ (dualF E ν).support, |(dualF E ν).coeff m|
        ≤ ∑ _m ∈ (dualF E ν).support, (2 : ℚ) ^ ((E + 1) ^ c) :=
          Finset.sum_le_sum hcoeff
      _ = ((dualF E ν).support.card : ℚ) * 2 ^ ((E + 1) ^ c) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  refine hsum.trans ?_
  calc ((dualF E ν).support.card : ℚ) * 2 ^ ((E + 1) ^ c)
      ≤ (2 : ℚ) ^ (E * (E + 1)) * 2 ^ ((E + 1) ^ c) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 : ℚ) ^ (E * (E + 1) + (E + 1) ^ c) := (pow_add _ _ _).symm
    _ ≤ (2 : ℚ) ^ ((E + 1) ^ (max c 2 + 1)) :=
        pow_le_pow_right₀ (by norm_num) (S14_exp_le c E)

end RingCSP.Steps
