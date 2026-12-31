module

public import RingCSP.Rcsp.PartHRU
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section

namespace RingCSP.Rcsp

theorem gf_summable (t : ℝ) (ht0 : 0 < t) :
    Summable (fun k : ℕ => (pcount k : ℝ) * Real.exp (-(t * k))) := by
  have hbound : ∀ k : ℕ, (pcount k : ℝ) * Real.exp (-(t * k)) ≤
      Real.exp (Real.pi ^ 2 / (3 * t)) * (Real.exp (-(t / 2))) ^ k := by
    intro k
    have hp : (1 : ℝ) ≤ pcount k := by exact_mod_cast one_le_pcount k
    have hlog := hr_upper k
    have hexp : (pcount k : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 * k / 3)) := by
      calc (pcount k : ℝ) = Real.exp (Real.log (pcount k)) :=
            (Real.exp_log (by linarith)).symm
        _ ≤ _ := Real.exp_le_exp.mpr hlog
    have hr : Real.pi * Real.sqrt (2 * k / 3) ≤ t / 2 * k + Real.pi ^ 2 / (3 * t) := by
      set r := Real.sqrt (2 * k / 3) with hr_def
      have hr2 : r ^ 2 = 2 * k / 3 := Real.sq_sqrt (by positivity)
      have hkr : (k : ℝ) = 3 * r ^ 2 / 2 := by rw [hr2]; ring
      have key : 3 * t / 4 * r ^ 2 + Real.pi ^ 2 / (3 * t) - Real.pi * r
          = (3 * t * r - 2 * Real.pi) ^ 2 / (12 * t) := by
        field_simp
        ring
      have hnn : 0 ≤ (3 * t * r - 2 * Real.pi) ^ 2 / (12 * t) := by positivity
      rw [hkr]
      nlinarith [key, hnn]
    have hA : (pcount k : ℝ) * Real.exp (-(t * k))
        ≤ Real.exp (Real.pi * Real.sqrt (2 * k / 3)) * Real.exp (-(t * k)) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    rw [← Real.exp_add] at hA
    refine hA.trans ?_
    rw [show Real.exp (Real.pi ^ 2 / (3 * t)) * (Real.exp (-(t / 2))) ^ k
        = Real.exp (Real.pi ^ 2 / (3 * t) + k * (-(t / 2))) by
      rw [Real.exp_add, ← Real.exp_nat_mul]]
    apply Real.exp_le_exp.mpr
    nlinarith [hr]
  have hr1 : Real.exp (-(t / 2)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  exact Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)) hbound
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left _)

private lemma partLogL_one_sub_mul_exp (x : ℝ) : (1 - x) * Real.exp x ≤ 1 := by
  rcases le_or_gt 1 x with hx | hx
  · have h1 : (1 - x) ≤ 0 := by linarith
    have h2 := Real.exp_pos x
    nlinarith
  · have h := Real.add_one_le_exp (-x)
    have hpos := Real.exp_pos x
    have hmul : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_right (show 1 - x ≤ Real.exp (-x) by linarith) hpos.le
    linarith

private lemma partLogL_mono :
    MonotoneOn (fun s : ℝ => (2 + s) - (2 - s) * Real.exp s) (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · apply Continuous.continuousOn
    fun_prop
  · apply Differentiable.differentiableOn
    fun_prop
  · intro x _
    have hd : HasDerivAt (fun s : ℝ => (2 + s) - (2 - s) * Real.exp s)
        (1 - (1 - x) * Real.exp x) x := by
      have h0 : HasDerivAt (fun s : ℝ => 2 - s) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub 2
      have h1 : HasDerivAt (fun s : ℝ => (2 - s) * Real.exp s)
          ((-1) * Real.exp x + (2 - x) * Real.exp x) x :=
        h0.mul (Real.hasDerivAt_exp x)
      have h2 : HasDerivAt (fun s : ℝ => (2 + s)) 1 x := by
        simpa using (hasDerivAt_id' x).const_add 2
      have := h2.sub h1
      convert this using 1
      ring
    rw [hd.deriv]
    linarith [partLogL_one_sub_mul_exp x]

private lemma partLogL_exp_aux (s : ℝ) (hs : 0 ≤ s) : (2 - s) * Real.exp s ≤ 2 + s := by
  have h0 := partLogL_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  dsimp only at h0
  rw [Real.exp_zero] at h0
  linarith

private lemma partLogL_term (s : ℝ) (hs : 0 < s) :
    1 / s - 1 / 2 ≤ Real.exp (-s) / (1 - Real.exp (-s)) := by
  have hu0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hu1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hmul : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  have h1 := partLogL_exp_aux s hs.le
  have h2 : 2 - s ≤ (2 + s) * Real.exp (-s) := by
    have := mul_le_mul_of_nonneg_right h1 hu0.le
    nlinarith [this, hmul]
  have h3 : 1 / s - 1 / 2 = (2 - s) / (2 * s) := by
    field_simp
  rw [h3, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [h2]

private lemma partLogL_card_le (M N n : ℕ) :
    ((Fintype.piFinset (fun _ : Fin M => Finset.range N)).filter
      (fun f : Fin M → ℕ => ∑ k : Fin M, ((k : ℕ) + 1) * f k = n)).card ≤ pcount n := by
  classical
  set S := (Fintype.piFinset (fun _ : Fin M => Finset.range N)).filter
      (fun f : Fin M → ℕ => ∑ k : Fin M, ((k : ℕ) + 1) * f k = n) with hS
  have hmem : ∀ f ∈ S, ∑ k : Fin M, ((k : ℕ) + 1) * f k = n :=
    fun f hf => (Finset.mem_filter.mp hf).2
  have hpos : ∀ (f : Fin M → ℕ), ∀ {i : ℕ},
      i ∈ ∑ k : Fin M, Multiset.replicate (f k) ((k : ℕ) + 1) → 0 < i := by
    intro f i hi
    obtain ⟨k, _, hk⟩ := Multiset.mem_sum.mp hi
    rw [Multiset.eq_of_mem_replicate hk]
    omega
  have hsum : ∀ f : Fin M → ℕ,
      (∑ k : Fin M, Multiset.replicate (f k) ((k : ℕ) + 1)).sum
        = ∑ k : Fin M, ((k : ℕ) + 1) * f k := by
    intro f
    rw [Multiset.sum_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have hinj : ∀ f g : Fin M → ℕ,
      (∑ k : Fin M, Multiset.replicate (f k) ((k : ℕ) + 1))
        = (∑ k : Fin M, Multiset.replicate (g k) ((k : ℕ) + 1)) → f = g := by
    intro f g h
    funext k
    have cnt : ∀ (h : Fin M → ℕ) (k : Fin M),
        Multiset.count ((k : ℕ) + 1) (∑ j : Fin M, Multiset.replicate (h j) ((j : ℕ) + 1))
          = h k := by
      intro h k
      rw [Multiset.count_sum']
      simp only [Multiset.count_replicate]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        rw [if_neg (by intro e; exact hjk (Fin.ext (by omega)))]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have h1 := cnt f k
    have h2 := cnt g k
    rw [h] at h1
    exact h1.symm.trans h2
  have key : Fintype.card {f // f ∈ S} ≤ Fintype.card (Nat.Partition n) := by
    refine Fintype.card_le_of_injective
      (fun a => (⟨∑ k : Fin M, Multiset.replicate (a.1 k) ((k : ℕ) + 1),
        fun {i} hi => hpos a.1 hi, by rw [hsum]; exact hmem a.1 a.2⟩ : Nat.Partition n)) ?_
    intro a b hab
    have hp := congrArg Nat.Partition.parts hab
    apply Subtype.ext
    exact hinj a.1 b.1 hp
  rw [Fintype.card_coe] at key
  exact key

private lemma partLogL_prod_eq (t : ℝ) (M N : ℕ) :
    ∏ k : Fin M, ∑ m ∈ Finset.range N, (Real.exp (-(t * (((k : ℕ) : ℝ) + 1)))) ^ m
      = ∑ f ∈ Fintype.piFinset (fun _ : Fin M => Finset.range N),
          Real.exp (-(t * ((∑ k : Fin M, ((k : ℕ) + 1) * f k : ℕ) : ℝ))) := by
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  simp only [← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

private lemma partLogL_prod_le (t : ℝ) (ht0 : 0 < t) (M N : ℕ) :
    ∏ k : Fin M, ∑ m ∈ Finset.range N, (Real.exp (-(t * (((k : ℕ) : ℝ) + 1)))) ^ m
      ≤ ∑' k : ℕ, (pcount k : ℝ) * Real.exp (-(t * k)) := by
  classical
  rw [partLogL_prod_eq t M N]
  set S := Fintype.piFinset (fun _ : Fin M => Finset.range N) with hS
  have hmaps : ∀ f ∈ S, (∑ k : Fin M, ((k : ℕ) + 1) * f k) ∈
      S.image (fun f : Fin M → ℕ => ∑ k : Fin M, ((k : ℕ) + 1) * f k) :=
    fun f hf => Finset.mem_image_of_mem _ hf
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ n ∈ S.image (fun f : Fin M → ℕ => ∑ k : Fin M, ((k : ℕ) + 1) * f k),
        ∑ f ∈ S.filter (fun f : Fin M → ℕ => ∑ k : Fin M, ((k : ℕ) + 1) * f k = n),
          Real.exp (-(t * ((∑ k : Fin M, ((k : ℕ) + 1) * f k : ℕ) : ℝ)))
      ≤ ∑ n ∈ S.image (fun f : Fin M → ℕ => ∑ k : Fin M, ((k : ℕ) + 1) * f k),
          (pcount n : ℝ) * Real.exp (-(t * n)) := by
        refine Finset.sum_le_sum (fun n _ => ?_)
        have e : ∑ f ∈ S.filter (fun f : Fin M → ℕ => ∑ k : Fin M, ((k : ℕ) + 1) * f k = n),
            Real.exp (-(t * ((∑ k : Fin M, ((k : ℕ) + 1) * f k : ℕ) : ℝ)))
            = ∑ f ∈ S.filter (fun f : Fin M → ℕ => ∑ k : Fin M, ((k : ℕ) + 1) * f k = n),
              Real.exp (-(t * (n : ℝ))) := by
          refine Finset.sum_congr rfl (fun f hf => ?_)
          rw [(Finset.mem_filter.mp hf).2]
        rw [e, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast partLogL_card_le M N n)
          (Real.exp_nonneg _)
    _ ≤ ∑' k : ℕ, (pcount k : ℝ) * Real.exp (-(t * k)) :=
        Summable.sum_le_tsum _ (fun n _ => mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
          (gf_summable t ht0)

private lemma partLogL_tendsto_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun N => ∏ i ∈ s, f i N) Filter.atTop (nhds (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private lemma partLogL_prodA (t : ℝ) (ht0 : 0 < t) (M : ℕ) :
    ∏ k : Fin M, (1 - Real.exp (-(t * (((k : ℕ) : ℝ) + 1))))⁻¹
      ≤ ∑' k : ℕ, (pcount k : ℝ) * Real.exp (-(t * k)) := by
  have hy : ∀ k : ℕ, 0 ≤ Real.exp (-(t * ((k : ℝ) + 1))) ∧
      Real.exp (-(t * ((k : ℝ) + 1))) < 1 := by
    intro k
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [Real.exp_lt_one_iff]
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hlim : Filter.Tendsto
      (fun N : ℕ => ∏ k : Fin M, ∑ m ∈ Finset.range N,
        (Real.exp (-(t * (((k : ℕ) : ℝ) + 1)))) ^ m) Filter.atTop
      (nhds (∏ k : Fin M, (1 - Real.exp (-(t * (((k : ℕ) : ℝ) + 1))))⁻¹)) := by
    refine partLogL_tendsto_prod _ _ _ (fun k _ => ?_)
    exact (hasSum_geometric_of_lt_one (hy k).1 (hy k).2).tendsto_sum_nat
  apply le_of_tendsto' hlim
  intro N
  exact partLogL_prod_le t ht0 M N

private lemma partLogL_summable_a (t : ℝ) (ht0 : 0 < t) :
    Summable (fun k : ℕ => -Real.log (1 - Real.exp (-(t * ((k : ℝ) + 1))))) := by
  set r := Real.exp (-t) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; linarith
  have hyr : ∀ k : ℕ, Real.exp (-(t * ((k : ℝ) + 1))) = r * r ^ k := by
    intro k
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hb : ∀ k : ℕ, -Real.log (1 - Real.exp (-(t * ((k : ℝ) + 1))))
      ≤ r / (1 - r) * r ^ k := by
    intro k
    have hyk := hyr k
    have hy0 : 0 ≤ Real.exp (-(t * ((k : ℝ) + 1))) := (Real.exp_pos _).le
    have hyle : Real.exp (-(t * ((k : ℝ) + 1))) ≤ r := by
      rw [hyr k]
      have hrk : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1.le
      nlinarith [mul_le_mul_of_nonneg_left hrk hr0]
    have hpos : 0 < 1 - Real.exp (-(t * ((k : ℝ) + 1))) := by linarith
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h1
    have h2 : (1 - Real.exp (-(t * ((k : ℝ) + 1))))⁻¹ - 1
        ≤ Real.exp (-(t * ((k : ℝ) + 1))) / (1 - r) := by
      have e : (1 - Real.exp (-(t * ((k : ℝ) + 1))))⁻¹ - 1
          = Real.exp (-(t * ((k : ℝ) + 1))) / (1 - Real.exp (-(t * ((k : ℝ) + 1)))) := by
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_left hy0 (by linarith) (by linarith)
    have h3 : Real.exp (-(t * ((k : ℝ) + 1))) / (1 - r) = r / (1 - r) * r ^ k := by
      rw [hyk]; ring
    linarith
  exact Summable.of_nonneg_of_le
    (fun k => by
      have hy0 : 0 < Real.exp (-(t * ((k : ℝ) + 1))) := Real.exp_pos _
      have hy1 : Real.exp (-(t * ((k : ℝ) + 1))) < 1 := by
        rw [Real.exp_lt_one_iff]
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      have : Real.log (1 - Real.exp (-(t * ((k : ℝ) + 1)))) ≤ 0 :=
        Real.log_nonpos (by linarith) (by linarith)
      linarith)
    hb ((summable_geometric_of_lt_one hr0 hr1).mul_left (r / (1 - r)))

private lemma partLogL_tail_aux (K : ℕ) (hK : 1 ≤ K) (n : ℕ) :
    ∑ j ∈ Finset.range n, 1 / (((K + j : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / (K : ℝ) - 1 / ((K : ℝ) + n) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hm : (0 : ℝ) < (K : ℝ) + n := by positivity
    have hc : (((K + n : ℕ) : ℝ)) = (K : ℝ) + n := by push_cast; ring
    have step : 1 / (((K + n : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((K : ℝ) + n) - 1 / ((K : ℝ) + n + 1) := by
      rw [hc]
      have e : 1 / ((K : ℝ) + n) - 1 / ((K : ℝ) + n + 1)
          = 1 / (((K : ℝ) + n) * ((K : ℝ) + n + 1)) := by
        field_simp
        ring
      rw [e]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have hc2 : ((K : ℝ) + ((n + 1 : ℕ) : ℝ)) = (K : ℝ) + n + 1 := by push_cast; ring
    rw [hc2]
    linarith [ih, step]

private lemma partLogL_tail (K : ℕ) (hK : 1 ≤ K) :
    Real.pi ^ 2 / 6 ≤ ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1) ^ 2 + 1 / (K : ℝ) := by
  have hzeta : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using h
  apply le_of_tendsto' hzeta.tendsto_sum_nat
  intro N
  have hsub : Finset.range N ⊆ Finset.range (K + N) :=
    Finset.range_mono (by omega)
  calc ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) ^ 2
      ≤ ∑ j ∈ Finset.range (K + N), 1 / ((j : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1) ^ 2
          + ∑ j ∈ Finset.range N, 1 / (((K + j : ℕ) : ℝ) + 1) ^ 2 := by
        rw [Finset.sum_range_add]
    _ ≤ ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1) ^ 2 + 1 / (K : ℝ) := by
        have := partLogL_tail_aux K hK N
        have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
        have : 0 ≤ 1 / ((K : ℝ) + N) := by positivity
        linarith

private lemma partLogL_harm (K : ℕ) :
    ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1) ≤ 1 + Real.log K := by
  have h := harmonic_le_one_add_log K
  have e : ((harmonic K : ℚ) : ℝ) = ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1) := by
    simp [harmonic, one_div]
  rw [← e]
  exact h

private lemma partLogL_finite (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.pi ^ 2 / (6 * t) - Real.log (1 / t) - 2 ≤
      ∑ j ∈ Finset.range ⌈1 / t⌉₊, 1 / ((j : ℝ) + 1) * (1 / (t * ((j : ℝ) + 1)) - 1 / 2) := by
  have hy1 : 1 ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
  have hK1 : 1 / t ≤ (⌈1 / t⌉₊ : ℝ) := Nat.le_ceil _
  have hK2 : (⌈1 / t⌉₊ : ℝ) < 1 / t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hKnat : 1 ≤ ⌈1 / t⌉₊ := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h0
    rw [h0] at hK1
    simp at hK1
    linarith
  set K := ⌈1 / t⌉₊ with hKdef
  have hKpos : (0 : ℝ) < K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hKnat
    linarith
  have hsum : ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1) * (1 / (t * ((j : ℝ) + 1)) - 1 / 2)
      = (1 / t) * ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1) ^ 2
        - (1 / 2) * ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hsum]
  have hA := partLogL_tail K hKnat
  have hB := partLogL_harm K
  have hlogK : Real.log K ≤ Real.log 2 - Real.log t := by
    have h2 : (K : ℝ) ≤ 2 / t := by
      have : 1 / t + 1 ≤ 2 / t := by
        rw [show 2 / t = 1 / t + 1 / t by ring]
        linarith
      linarith
    calc Real.log K ≤ Real.log (2 / t) := Real.log_le_log hKpos h2
      _ = Real.log 2 - Real.log t := Real.log_div (by norm_num) ht0.ne'
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogt0 : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
  have hlogt : Real.log (1 / t) = - Real.log t := by rw [one_div, Real.log_inv]
  have hinvt : 0 ≤ 1 / t := by positivity
  have htK : 1 ≤ t * K := by
    have : 1 / t ≤ K := hK1
    rw [div_le_iff₀ ht0] at this
    linarith
  have hAt : Real.pi ^ 2 / (6 * t) - 1 ≤ (1 / t) * ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (show Real.pi ^ 2 / 6 - 1 / (K : ℝ) ≤ ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1) ^ 2 by linarith)
      hinvt
    have h2 : (1 / t) * (1 / (K : ℝ)) ≤ 1 := by
      have e : (1 / t) * (1 / (K : ℝ)) = 1 / (t * K) := by field_simp
      rw [e, div_le_one (by positivity)]
      exact htK
    have e2 : (1 / t) * (Real.pi ^ 2 / 6 - 1 / (K : ℝ)) = Real.pi ^ 2 / (6 * t) - (1 / t) * (1 / (K : ℝ)) := by
      field_simp
    linarith
  linarith

private lemma partLogL_tsum_lower (t : ℝ) (ht0 : 0 < t) (K : ℕ) :
    ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1) * (1 / (t * ((j : ℝ) + 1)) - 1 / 2)
      ≤ ∑' k : ℕ, -Real.log (1 - Real.exp (-(t * ((k : ℝ) + 1)))) := by
  have hsw : ∀ k j : ℕ, (Real.exp (-(t * ((k : ℝ) + 1)))) ^ (j + 1)
      = (Real.exp (-(t * ((j : ℝ) + 1)))) ^ (k + 1) := by
    intro k j
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hu1 : ∀ j : ℕ, Real.exp (-(t * ((j : ℝ) + 1))) < 1 := by
    intro j
    rw [Real.exp_lt_one_iff]
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith
  have hGfun : ∀ j : ℕ, (fun k : ℕ => (Real.exp (-(t * ((k : ℝ) + 1)))) ^ (j + 1) / ((j : ℝ) + 1))
      = fun k : ℕ => (Real.exp (-(t * ((j : ℝ) + 1)))) ^ (k + 1) / ((j : ℝ) + 1) := by
    intro j
    funext k
    rw [hsw]
  have hGs : ∀ j : ℕ, Summable (fun k : ℕ =>
      (Real.exp (-(t * ((k : ℝ) + 1)))) ^ (j + 1) / ((j : ℝ) + 1)) := by
    intro j
    rw [hGfun j]
    apply Summable.div_const
    have h := (summable_geometric_of_lt_one (Real.exp_pos (-(t * ((j : ℝ) + 1)))).le
      (hu1 j)).mul_left (Real.exp (-(t * ((j : ℝ) + 1))))
    refine h.congr (fun k => ?_)
    rw [pow_succ']
  have hGsum : ∀ j : ℕ, ∑' k : ℕ, (Real.exp (-(t * ((k : ℝ) + 1)))) ^ (j + 1) / ((j : ℝ) + 1)
      = Real.exp (-(t * ((j : ℝ) + 1))) / (1 - Real.exp (-(t * ((j : ℝ) + 1))))
        / ((j : ℝ) + 1) := by
    intro j
    rw [hGfun j, tsum_div_const]
    congr 1
    have hu0 : 0 ≤ Real.exp (-(t * ((j : ℝ) + 1))) := (Real.exp_pos _).le
    rw [show (fun k : ℕ => (Real.exp (-(t * ((j : ℝ) + 1)))) ^ (k + 1))
        = fun k : ℕ => Real.exp (-(t * ((j : ℝ) + 1))) * (Real.exp (-(t * ((j : ℝ) + 1)))) ^ k from
      funext fun k => pow_succ' _ k]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hu0 (hu1 j)]
    ring
  have hterm : ∀ j : ℕ, 1 / ((j : ℝ) + 1) * (1 / (t * ((j : ℝ) + 1)) - 1 / 2)
      ≤ ∑' k : ℕ, (Real.exp (-(t * ((k : ℝ) + 1)))) ^ (j + 1) / ((j : ℝ) + 1) := by
    intro j
    rw [hGsum j]
    have hpos : 0 ≤ 1 / ((j : ℝ) + 1) := by positivity
    have h := partLogL_term (t * ((j : ℝ) + 1)) (by positivity)
    calc 1 / ((j : ℝ) + 1) * (1 / (t * ((j : ℝ) + 1)) - 1 / 2)
        = (1 / (t * ((j : ℝ) + 1)) - 1 / 2) * (1 / ((j : ℝ) + 1)) := mul_comm _ _
      _ ≤ (Real.exp (-(t * ((j : ℝ) + 1))) / (1 - Real.exp (-(t * ((j : ℝ) + 1)))))
            * (1 / ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right h hpos
      _ = _ := by ring
  have hsa := partLogL_summable_a t ht0
  calc ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1) * (1 / (t * ((j : ℝ) + 1)) - 1 / 2)
      ≤ ∑ j ∈ Finset.range K, ∑' k : ℕ,
          (Real.exp (-(t * ((k : ℝ) + 1)))) ^ (j + 1) / ((j : ℝ) + 1) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = ∑' k : ℕ, ∑ j ∈ Finset.range K,
          (Real.exp (-(t * ((k : ℝ) + 1)))) ^ (j + 1) / ((j : ℝ) + 1) :=
        (Summable.tsum_finsetSum (fun j _ => hGs j)).symm
    _ ≤ ∑' k : ℕ, -Real.log (1 - Real.exp (-(t * ((k : ℝ) + 1)))) := by
        apply Summable.tsum_le_tsum _ (summable_sum (fun j _ => hGs j)) hsa
        intro k
        have hy0 : 0 < Real.exp (-(t * ((k : ℝ) + 1))) := Real.exp_pos _
        have hy1 : Real.exp (-(t * ((k : ℝ) + 1))) < 1 := by
          rw [Real.exp_lt_one_iff]
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith
        have hH := Real.hasSum_pow_div_log_of_abs_lt_one
          (by rw [abs_of_pos hy0]; exact hy1)
        exact sum_le_hasSum _ (fun j _ => by positivity) hH

theorem gf_lower (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.pi ^ 2 / (6 * t) - Real.log (1 / t) - 2 ≤
      Real.log (∑' k : ℕ, (pcount k : ℝ) * Real.exp (-(t * k))) := by
  have hB : ∀ M : ℕ, ∑ k ∈ Finset.range M, -Real.log (1 - Real.exp (-(t * ((k : ℝ) + 1))))
      ≤ Real.log (∑' k : ℕ, (pcount k : ℝ) * Real.exp (-(t * k))) := by
    intro M
    have h := partLogL_prodA t ht0 M
    have hR : ∏ k : Fin M, (1 - Real.exp (-(t * (((k : ℕ) : ℝ) + 1))))⁻¹
        = ∏ k ∈ Finset.range M, (1 - Real.exp (-(t * ((k : ℝ) + 1))))⁻¹ :=
      Fin.prod_univ_eq_prod_range (fun k : ℕ => (1 - Real.exp (-(t * ((k : ℝ) + 1))))⁻¹) M
    rw [hR] at h
    have hlt : ∀ k : ℕ, 0 < 1 - Real.exp (-(t * ((k : ℝ) + 1))) := by
      intro k
      have : Real.exp (-(t * ((k : ℝ) + 1))) < 1 := by
        rw [Real.exp_lt_one_iff]
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      linarith
    have hpos : 0 < ∏ k ∈ Finset.range M, (1 - Real.exp (-(t * ((k : ℝ) + 1))))⁻¹ :=
      Finset.prod_pos (fun k _ => inv_pos.mpr (hlt k))
    have hlog := Real.log_le_log hpos h
    rw [Real.log_prod (fun k _ => (inv_pos.mpr (hlt k)).ne')] at hlog
    simpa [Real.log_inv] using hlog
  have hC : ∑' k : ℕ, -Real.log (1 - Real.exp (-(t * ((k : ℝ) + 1))))
      ≤ Real.log (∑' k : ℕ, (pcount k : ℝ) * Real.exp (-(t * k))) := by
    apply Real.tsum_le_of_sum_range_le
    · intro k
      have : Real.exp (-(t * ((k : ℝ) + 1))) < 1 := by
        rw [Real.exp_lt_one_iff]
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      have : Real.log (1 - Real.exp (-(t * ((k : ℝ) + 1)))) ≤ 0 :=
        Real.log_nonpos (by linarith [Real.exp_pos (-(t * ((k : ℝ) + 1)))]) (by linarith [Real.exp_pos (-(t * ((k : ℝ) + 1)))])
      linarith
    · exact hB
  have hD := partLogL_tsum_lower t ht0 ⌈1 / t⌉₊
  have hE := partLogL_finite t ht0 ht1
  linarith

end RingCSP.Rcsp
