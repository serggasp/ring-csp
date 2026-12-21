module

public import RingCSP.Steps.BitsDefs
public import RingCSP.Steps.S15BitsCoord
public import RingCSP.Unif.PcUBits
public import RingCSP.Unif.PcCSize
public import RingCSP.Rcsp.PcBt2Vop

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc RingCSP.Unif

private theorem S16_WtLe_of_mem {f : V} {E W : ℕ} (hf : f ∈ VE E) (hEW : E ≤ W) :
    WtLe f W := by
  intro m hm
  rw [(mem_VE_iff E f).mp hf m hm]
  exact hEW

private theorem S16_WtLe_abr (a : V) (h i : ℕ) : WtLe (abr a h i) h := by
  classical
  intro m hm
  by_contra hlt'
  have hlt := not_le.mp hlt'
  apply (mem_support_iff.mp hm)
  unfold abr
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro h' hh'
  rw [MvPolynomial.coeff_smul, wcomp, coeff_weightedHomogeneousComponent]
  have : Finsupp.weight wt m ≠ h' := by
    have := Finset.mem_range.mp hh'
    unfold mwt at hlt
    omega
  simp [this]

private theorem S16_vop_mem (a : V) (r : ℤ) (E : ℕ) (f : V) (hf : f ∈ VE E) :
    vop a r f ∈ VE ((E : ℤ) + r).toNat := by
  by_cases hr : 0 ≤ (E : ℤ) + r
  · exact vop_mem_VE a r E f hf hr
  · rw [vop_eq_zero a r E f hf (by omega)]
    exact Submodule.zero_mem _

private theorem S16_eP_mem {E : ℕ} (σ : Nat.Partition E) : eP σ ∈ VE E := by
  have := eM_mem_VE σ.parts
  rwa [σ.parts_sum] at this

/-- Coordinates without the weight hypothesis. -/
private theorem S16_coord (c1 : ℕ) (hc1 : ∀ (E : ℕ) (ν : Nat.Partition E),
    l1 (dualF E ν) ≤ 2 ^ ((E + 1) ^ c1)) (E : ℕ) (ν : Nat.Partition E) (v : V) :
    |coordE E ν v| ≤ 2 ^ (E * E) * 2 ^ ((E + 1) ^ c1) * l1 v := by
  classical
  have hw : wcomp E v ∈ VE E := by
    unfold wcomp VE
    rw [mem_weightedHomogeneousSubmodule]
    exact weightedHomogeneousComponent_isWeightedHomogeneous E v
  rw [coordE_eq_hall]
  refine (abs_hall_le E (dualF_mem_VE E ν) hw).trans ?_
  have hfac : (E.factorial : ℚ) ≤ 2 ^ (E * E) := by
    have : E.factorial ≤ 2 ^ (E * E) := by
      calc E.factorial ≤ E ^ E := Nat.factorial_le_pow E
        _ ≤ (2 ^ E) ^ E := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le E
        _ = 2 ^ (E * E) := by rw [← pow_mul]
    exact_mod_cast this
  have hfn : (0 : ℚ) ≤ l1 (dualF E ν) := l1_nonneg _
  have hgn : (0 : ℚ) ≤ l1 (wcomp E v) := l1_nonneg _
  exact mul_le_mul (mul_le_mul hfac (hc1 E ν) hfn (by positivity)) (l1_wcomp_le E v) hgn
    (by positivity)

private theorem S16_toZ {v : V} (hv : v ∈ Lam) (E : ℕ) (ν : Nat.Partition E) (M : ℕ)
    (h : |coordE E ν v| ≤ (2 : ℚ) ^ M) : |toZ (coordE E ν v)| ≤ (2 : ℤ) ^ M := by
  have h1 := toZ_coordE hv E ν
  have h2 : |((toZ (coordE E ν v) : ℤ) : ℚ)| ≤ (2 : ℚ) ^ M := by rw [h1]; exact h
  exact_mod_cast h2

private theorem S16_K (N : ℕ) : (((2 * N + 2) ^ 3 * 4 ^ N : ℕ) : ℚ) ≤ 2 ^ (5 * N + 3) := by
  have h1 : 2 * N + 2 ≤ 2 ^ (N + 1) := by
    rw [pow_succ]; have := (Nat.lt_two_pow_self (n := N)); omega
  have : (2 * N + 2) ^ 3 * 4 ^ N ≤ 2 ^ (5 * N + 3) := by
    calc (2 * N + 2) ^ 3 * 4 ^ N ≤ (2 ^ (N + 1)) ^ 3 * (2 ^ 2) ^ N :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h1 3) le_rfl
      _ = 2 ^ (5 * N + 3) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  exact_mod_cast this

/-- The core bound for general partitions. -/
private theorem S16_core (c1 : ℕ) (hc1 : ∀ (E : ℕ) (ν : Nat.Partition E),
    l1 (dualF E ν) ≤ 2 ^ ((E + 1) ^ c1)) (h : ℕ) (s : ℤ) (hs1 : -(2 * (h : ℤ)) ≤ s)
    (hs2 : s ≤ 2 * (h : ℤ)) (μx μy μv ν : Nat.Partition h) :
    |coordE h ν (Qs (Phi (dualF h μx)) (eP μv) h s (eP μy))| ≤
      2 ^ (h * h + (h + 1) ^ c1 + (2 * h + 1) +
        ((4 * h) * (5 * (4 * h) + 3) + (3 * h + (h + 1) ^ c1)) + (4 * h) * (5 * (4 * h) + 3)) := by
  set N := 4 * h with hN
  set K : ℚ := (((2 * N + 2) ^ 3 * 4 ^ N : ℕ) : ℚ) with hK
  have hK0 : (0 : ℚ) ≤ K := by positivity
  have hKN : K ^ N ≤ 2 ^ (N * (5 * N + 3)) := by
    exact (pow_le_pow_left₀ hK0 (S16_K N) N).trans (le_of_eq (by rw [← pow_mul]; ring))
  set D : ℚ := 2 ^ ((h + 1) ^ c1) with hD
  have hf : l1 (dualF h μx) ≤ D := hc1 h μx
  have ha : l1 (Phi (dualF h μx)) ≤ 2 ^ h * D :=
    (l1_Phi_le _ _ (S16_WtLe_of_mem (dualF_mem_VE h μx) le_rfl)).trans
      (mul_le_mul_of_nonneg_left hf (by positivity))
  have hab : ∀ i, l1 (abr (Phi (dualF h μx)) h i) ≤ 2 ^ (3 * h + (h + 1) ^ c1) := by
    intro i
    refine (l1_abr_le _ h i).trans ?_
    calc (4 : ℚ) ^ h * l1 (Phi (dualF h μx)) ≤ 4 ^ h * (2 ^ h * D) :=
          mul_le_mul_of_nonneg_left ha (by positivity)
      _ ≤ _ := by
          rw [hD, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← mul_assoc, ← pow_add, ← pow_add]
          apply pow_le_pow_right₀ (by norm_num); omega
  have hterm : ∀ i ∈ Finset.range (2 * h + 1),
      l1 (((-1 : ℚ) ^ i) • vop (abr (Phi (dualF h μx)) h i) (s - h + i)
          (vop (eP μv) ((h : ℤ) - s - i) (eP μy))) ≤
        K ^ N * 2 ^ (3 * h + (h + 1) ^ c1) * (K ^ N * 1 * 1) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [l1_smul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hg := S16_vop_mem (eP μv) ((h : ℤ) - s - i) h (eP μy) (S16_eP_mem μy)
    have hin := l1_vop_le (eP μv) N h ((h : ℤ) - s - i) (eP μy)
      (S16_WtLe_of_mem (S16_eP_mem μv) (by omega)) (S16_eP_mem μy) (by omega)
      (by omega)
    have hin' : l1 (vop (eP μv) ((h : ℤ) - s - i) (eP μy)) ≤ K ^ N * 1 * 1 := by
      refine hin.trans ?_
      have := l1_nonneg (eP μy)
      have := l1_nonneg (eP μv)
      have hKN0 : 0 ≤ K ^ N := by positivity
      gcongr
      · exact l1_eM_le _
      · exact l1_eM_le _
    have hout := l1_vop_le (abr (Phi (dualF h μx)) h i) N _ (s - h + i) _
      (fun m hm => (S16_WtLe_abr _ _ _ m hm).trans (by omega)) hg (by omega)
      (by omega)
    refine hout.trans ?_
    have := l1_nonneg (vop (eP μv) ((h : ℤ) - s - i) (eP μy))
    have := l1_nonneg (abr (Phi (dualF h μx)) h i)
    have hKN0 : 0 ≤ K ^ N := by positivity
    gcongr
    exact hab i
  have hsum : l1 (Qs (Phi (dualF h μx)) (eP μv) h s (eP μy)) ≤
      ((2 * h + 1 : ℕ) : ℚ) * (K ^ N * 2 ^ (3 * h + (h + 1) ^ c1) * (K ^ N * 1 * 1)) := by
    have hQ : Qs (Phi (dualF h μx)) (eP μv) h s (eP μy) =
        ∑ i ∈ Finset.range (2 * h + 1),
          ((-1 : ℚ) ^ i) • vop (abr (Phi (dualF h μx)) h i) (s - h + i)
            (vop (eP μv) ((h : ℤ) - s - i) (eP μy)) := by
      unfold Qs
      rw [LinearMap.sum_apply]
      rfl
    rw [hQ]
    refine (l1_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hc : ((2 * h + 1 : ℕ) : ℚ) ≤ 2 ^ (2 * h + 1) := by
    have : 2 * h + 1 ≤ 2 ^ (2 * h + 1) := (Nat.lt_two_pow_self).le
    exact_mod_cast this
  refine (S16_coord c1 hc1 h ν _).trans ?_
  calc (2 : ℚ) ^ (h * h) * 2 ^ ((h + 1) ^ c1) * l1 (Qs (Phi (dualF h μx)) (eP μv) h s (eP μy))
      ≤ 2 ^ (h * h) * 2 ^ ((h + 1) ^ c1) *
        (((2 * h + 1 : ℕ) : ℚ) * (K ^ N * 2 ^ (3 * h + (h + 1) ^ c1) * (K ^ N * 1 * 1))) := by
        gcongr
    _ ≤ 2 ^ (h * h) * 2 ^ ((h + 1) ^ c1) *
        (2 ^ (2 * h + 1) * (2 ^ (N * (5 * N + 3)) * 2 ^ (3 * h + (h + 1) ^ c1) *
          (2 ^ (N * (5 * N + 3)) * 1 * 1))) := by
        gcongr
    _ = _ := by simp only [mul_one, ← pow_add]; congr 1; ring

private theorem S16_exp (c1 Ch lam : ℕ) (hl : 1 ≤ lam) (h : ℕ) (hh : h ≤ Ch * (lam + 1) ^ 2) :
    h * h + (h + 1) ^ c1 + (2 * h + 1) +
        ((4 * h) * (5 * (4 * h) + 3) + (3 * h + (h + 1) ^ c1)) + (4 * h) * (5 * (4 * h) + 3) ≤
      (lam + 1) ^ (8 + (Ch + 2) * (c1 + 2)) := by
  set t := h + 1 with ht
  set D := c1 + 2 with hDdef
  have ht1 : 1 ≤ t := by omega
  have hp : ∀ k, k ≤ D → t ^ k ≤ t ^ D := fun k hk => Nat.pow_le_pow_right ht1 hk
  have h1 : t ≤ t ^ D := by simpa using hp 1 (by omega)
  have h2 : t ^ 2 ≤ t ^ D := hp 2 (by omega)
  have hc : t ^ c1 ≤ t ^ D := hp c1 (by omega)
  have hsq : t ^ 2 = t * t := by ring
  have hM : h * h + t ^ c1 + (2 * h + 1) +
        ((4 * h) * (5 * (4 * h) + 3) + (3 * h + t ^ c1)) + (4 * h) * (5 * (4 * h) + 3) ≤
      192 * t ^ D := by
    have : h * h + (2 * h + 1) + (4 * h) * (5 * (4 * h) + 3) + 3 * h + (4 * h) * (5 * (4 * h) + 3)
        ≤ 190 * (t * t) := by rw [ht]; nlinarith
    nlinarith
  refine hM.trans ?_
  have hC1 : Ch + 1 ≤ (lam + 1) ^ Ch :=
    (Nat.lt_two_pow_self (n := Ch)).trans_le (Nat.pow_le_pow_left (by omega) Ch)
  have htl : t ≤ (lam + 1) ^ (Ch + 2) := by
    calc t ≤ (Ch + 1) * (lam + 1) ^ 2 := by
          rw [ht]; nlinarith [Nat.one_le_pow 2 (lam + 1) (by omega)]
      _ ≤ (lam + 1) ^ Ch * (lam + 1) ^ 2 := Nat.mul_le_mul_right _ hC1
      _ = _ := by rw [← pow_add]
  have h192 : 192 ≤ (lam + 1) ^ 8 :=
    calc 192 ≤ 2 ^ 8 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 8
  calc 192 * t ^ D ≤ (lam + 1) ^ 8 * ((lam + 1) ^ (Ch + 2)) ^ D :=
        Nat.mul_le_mul h192 (Nat.pow_le_pow_left htl D)
    _ = _ := by rw [← pow_mul, ← pow_add]

theorem bitsU_A : ∃ c₁ : ℕ, ∀ lam : ℕ, 1 ≤ lam → ∀ θ : ℕ, θ < 4 * hch lam + 1 →
    ∀ x y u v : ℕ, |ApcU lam θ x y u v| ≤ (2 : ℤ) ^ ((lam + 1) ^ c₁) := by
  obtain ⟨c1, hc1⟩ := bits_dualF
  obtain ⟨Ch, hCh⟩ := hch_le
  refine ⟨8 + (Ch + 2) * (c1 + 2), fun lam hl θ hθ x y u v => ?_⟩
  unfold ApcU
  split_ifs
  · have hs1 : -(2 * (hch lam : ℤ)) ≤ sθ lam θ := by unfold sθ; omega
    have hs2 : sθ lam θ ≤ 2 * (hch lam : ℤ) := by unfold sθ; omega
    have hmem : Qs (axU lam x) (bvU lam v) (hch lam) (sθ lam θ) (bvU lam y) ∈ Lam :=
      Qs_mem_Lam (Phi_Lam (dualF_mem_Lam _ _)) (eM_mem_Lam _) (eM_mem_Lam _) _ _
    refine S16_toZ hmem _ _ _ ?_
    refine (S16_core c1 hc1 (hch lam) (sθ lam θ) hs1 hs2 _ _ _ _).trans ?_
    exact pow_le_pow_right₀ (by norm_num) (S16_exp c1 Ch lam hl _ (hCh lam hl))
  · rw [abs_zero]; positivity

end RingCSP.Steps
