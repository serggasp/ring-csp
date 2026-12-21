module

public import RingCSP.Steps.S26Binom
public import RingCSP.Steps.S27Counts

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps

private theorem S28_logb_mono {x B : ℝ} (hx : 0 ≤ x) (hB : 1 ≤ B) (h : x ≤ B) :
    Real.logb 2 x ≤ Real.logb 2 B := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [Real.logb_zero]; exact Real.logb_nonneg (by norm_num) hB
  · exact Real.logb_le_logb_of_le (by norm_num) hx h

private theorem S28_width (t x y : ℕ) (B : ℝ) (hxy : x ≤ y) (hy : 1 ≤ y) (hB : 2 ≤ B)
    (h : 3 * (t : ℝ) ≤ B * y) : Real.logb 2 (t.choose x) ≤ y * Real.logb 2 B := by
  have h1 := logb_choose_width t x y hxy hy
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have hm : max 1 (Real.logb 2 (3 * t / y)) ≤ Real.logb 2 B := by
    apply max_le
    · rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hB
    · apply S28_logb_mono (by positivity) (by linarith)
      rw [div_le_iff₀ hy0]; exact h
  exact h1.trans (mul_le_mul_of_nonneg_left hm hy0.le)

private theorem S28_zero (x : ℕ) : Real.logb 2 ((0 : ℕ).choose x) ≤ 0 := by
  apply Real.logb_nonpos (by norm_num) (by positivity)
  rcases x with _ | x <;> simp

theorem twidth_le (n k Δ nb g ℓ ρ : ℕ) (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n)) (hg : 0 < g)
    (grp : Fin n → Fin g) (hS : SettingP n k Δ nb Φ) (hg2 : 2 ≤ g) (hgn : g ≤ n)
    (hgrp : ∀ a : Fin g, ((univ.filter fun v => grp v = a).card : ℝ) ≤ ⌈(n : ℝ) / g⌉₊)
    (hL : Light n Δ Φ D) (hρ : max 1 ℓ ≤ ρ) (i : ℕ) (hi : i ∈ ({0, 1} : Finset ℕ))
    (μ : Prof g (Mbound Φ D)) (hμ : Admissible hg grp Φ D k nb ρ i μ) :
    twidthP hg grp Φ D μ ≤
      6 * (k - 1 : ℕ) * (n + Real.logb 2 (2 * Δ)) +
        2 * k * ρ * Real.logb 2 (96 * Δ * Real.logb 2 (2 * Δ)) := by
  obtain ⟨hm1, hk, hΔ, -, hdeg, -, hnb1, hnb2⟩ := hS
  obtain ⟨-, hD, hDc, -⟩ := hL
  obtain ⟨-, hle, hsum, hρ1, hi0⟩ := hμ
  set P := univ.filter (fun p : Fin g × Fin g => p.1 < p.2) with hP
  set L := Real.logb 2 (2 * (Δ : ℝ)) with hLdef
  have hΔr : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simp; linarith
  have hL2 : L ≤ 2 * Δ := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) (show 2 * (Δ : ℝ) ≤ 2 ^ (2 * Δ) by
      exact_mod_cast (Nat.lt_two_pow_self (n := 2 * Δ)).le)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
    simpa using h
  -- `k ≥ 1`
  have hk1 : 1 ≤ k := by
    obtain ⟨E, hE⟩ := Finset.card_pos.1 (by omega : 0 < Φ.card)
    obtain ⟨hne, -, hc⟩ := hk E hE
    have := hne.card_pos; omega
  -- `m ≤ n Δ`
  have hmn : Φ.card ≤ n * Δ := by
    calc Φ.card = ∑ E ∈ Φ, 1 := by simp
      _ ≤ ∑ E ∈ Φ, (cvars E).card := Finset.sum_le_sum fun E hE => by
          obtain ⟨hne, hc, -⟩ := hk E hE
          rw [hc]; exact hne.card_pos
      _ = ∑ v : Fin n, (Φ.filter fun E => v ∈ cvars E).card := by
          have h : ∀ E : Clause n, (cvars E).card = ∑ v : Fin n, if v ∈ cvars E then 1 else 0 := by
            intro E; rw [Finset.sum_boole]; simp
          simp_rw [h, Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ ∑ _v : Fin n, Δ := Finset.sum_le_sum fun v _ => hdeg v
      _ = n * Δ := by simp
  -- the total width as a sum over the pairs `a < b`
  have htw : twidthP hg grp Φ D μ = 2 * ∑ p ∈ P, zwidth hg grp Φ D μ p := by
    set f := zwidth hg grp Φ D μ with hf
    have hpt : ∀ a b : Fin g, (if b ≠ a then f (ord a b) else 0) =
        (if a < b then f (a, b) else 0) + (if b < a then f (b, a) else 0) := by
      intro a b
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h, h.ne', not_lt.2 h.le, ord]
      · simp
      · simp [h, h.ne, not_lt.2 h.le, ord]
    have hPs : ∑ p ∈ P, f p = ∑ a : Fin g, ∑ b : Fin g, if a < b then f (a, b) else 0 := by
      rw [hP, Finset.sum_filter, Fintype.sum_prod_type]
    unfold twidthP cwidthP
    show ∑ a, ∑ b ∈ univ.filter (· ≠ a), f (ord a b) = _
    simp_rw [Finset.sum_filter, hpt, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => if b < a then f (b, a) else 0), hPs]
    ring
  -- the widths of the variables
  set t0 : Fin g × Fin g → ℕ := fun p => (testObjs hg grp Φ D p 0).card with ht0
  set t1 : Fin g × Fin g → ℕ := fun p => (testObjs hg grp Φ D p 1).card with ht1
  set x0 : Fin g × Fin g → ℕ := fun p => (μ.2 p.1 p.2 0 : ℕ) with hx0
  set x1 : Fin g × Fin g → ℕ := fun p => (μ.2 p.1 p.2 1 : ℕ) with hx1
  have hzc : ∀ p ∈ P, (zdom hg grp Φ D μ p).card = (t0 p).choose (x0 p) * (t1 p).choose (x1 p) := by
    intro p hp
    have hp' : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    simp only [zdom, hp', ite_true, card_product, card_powersetCard, ht0, ht1, hx0, hx1]
  have hzpos : ∀ p ∈ P, 0 < (zdom hg grp Φ D μ p).card := by
    intro p hp
    have hp' : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    rw [hzc p hp]
    exact Nat.mul_pos (Nat.choose_pos (by simpa using hle p.1 p.2 hp' 0))
      (Nat.choose_pos (by simpa using hle p.1 p.2 hp' 1))
  set T0 := ∑ p ∈ P, t0 p
  set T1 := ∑ p ∈ P, t1 p
  set X0 := ∑ p ∈ P, x0 p
  set X1 := ∑ p ∈ P, x1 p
  have hprod : ∏ p ∈ P, (zdom hg grp Φ D μ p).card ≤ T0.choose X0 * T1.choose X1 := by
    rw [Finset.prod_congr rfl hzc, Finset.prod_mul_distrib]
    exact Nat.mul_le_mul (prod_choose_le P t0 x0) (prod_choose_le P t1 x1)
  have hprod1 : 1 ≤ ∏ p ∈ P, (zdom hg grp Φ D μ p).card :=
    Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p hp => (hzpos p hp).ne')
  have hC0 : 0 < T0.choose X0 := Nat.pos_of_ne_zero fun h => by simp [h] at hprod; omega
  have hC1 : 0 < T1.choose X1 := Nat.pos_of_ne_zero fun h => by simp [h] at hprod; omega
  have hsplit : ∑ p ∈ P, zwidth hg grp Φ D μ p ≤
      Real.logb 2 (T0.choose X0) + Real.logb 2 (T1.choose X1) := by
    unfold zwidth
    rw [← Real.logb_prod _ _ fun p hp => by exact_mod_cast (hzpos p hp).ne',
      ← Real.logb_mul (by exact_mod_cast hC0.ne') (by exact_mod_cast hC1.ne')]
    apply Real.logb_le_logb_of_le (by norm_num)
    · rw [← Nat.cast_prod]; exact_mod_cast hprod1
    · rw [← Nat.cast_prod]; exact_mod_cast hprod
  -- sizes
  have hT0 : T0 ≤ (k - 1) * Φ.card := by
    have h := sum_testObjs_le k hg grp Φ D hk hD 0
    rw [card_objs_kind0, add_zero] at h; exact h
  have hT1 : T1 ≤ k * ∑ j, (D j).card := by
    have h := sum_testObjs_le k hg grp Φ D hk hD 1
    rw [card_objs_kind1, Nat.sub_add_cancel hk1] at h; exact h
  have hμ0 : ∑ a, (μ.1 a 0 : ℕ) ≤ nb + 1 := by
    split_ifs at hi0 <;> omega
  have hX0 : X0 ≤ (k - 1) * (nb + 1) := by
    have h := hsum 0
    simp only [Fin.val_zero, add_zero] at h
    exact h.trans (Nat.mul_le_mul_left _ hμ0)
  have hX1 : X1 ≤ k * ρ := by
    have h := hsum 1
    simp only [Fin.val_one, Nat.sub_add_cancel hk1] at h
    exact h.trans (Nat.mul_le_mul_left _ hρ1)
  have hDs : ((∑ j, (D j).card : ℕ) : ℝ) ≤ ℓ * (32 * Δ * L) := by
    push_cast
    calc ∑ j, ((D j).card : ℝ) ≤ ∑ _j : Fin ℓ, 32 * (Δ : ℝ) * L :=
          Finset.sum_le_sum fun j _ => (hDc j).le
      _ = ℓ * (32 * Δ * L) := by simp
  have hn : (n : ℝ) ≤ 2 * L * (nb + 1) := by
    rw [div_lt_iff₀ (by linarith)] at hnb1; nlinarith
  have hnbL : (nb : ℝ) * L ≤ n := by
    rw [le_div_iff₀ (by linarith)] at hnb2; exact hnb2
  -- kind 0
  have hA0 : Real.logb 2 (T0.choose X0) ≤ 3 * ((k - 1 : ℕ) : ℝ) * (n + L) := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have : T0 = 0 := by
        have : k - 1 = 0 := by omega
        rw [this, zero_mul] at hT0; omega
      rw [this]
      exact (S28_zero _).trans (by positivity)
    · have hy : 1 ≤ (k - 1) * (nb + 1) :=
        Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      have h8 : (2 : ℝ) ≤ (2 * Δ) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (show (2 : ℝ) ≤ 2 * Δ by linarith) 3
        norm_num at this; linarith
      have h := S28_width T0 X0 ((k - 1) * (nb + 1)) ((2 * Δ) ^ 3) hX0 hy h8 (by
        have hT0r : (T0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * Φ.card := by exact_mod_cast hT0
        have hmr : (Φ.card : ℝ) ≤ n * Δ := by exact_mod_cast hmn
        have hk0 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by positivity
        push_cast
        have h1 : (3 : ℝ) * Φ.card ≤ (2 * Δ) ^ 3 * (nb + 1) := by
          have hb : (0 : ℝ) ≤ (nb + 1) * Δ := by positivity
          have e2 : (n : ℝ) * Δ ≤ 2 * L * (nb + 1) * Δ := mul_le_mul_of_nonneg_right hn (by positivity)
          have e3 := mul_le_mul_of_nonneg_right hL2 hb
          have e4 : (0 : ℝ) ≤ Δ * Δ * (nb + 1) * (8 * Δ - 12) := by
            apply mul_nonneg (by positivity); linarith
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h1 hk0])
      rw [Real.logb_pow, ← hLdef] at h
      have hk0 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by positivity
      calc _ ≤ _ := h
        _ = 3 * ((k - 1 : ℕ) : ℝ) * ((nb + 1) * L) := by push_cast; ring
        _ ≤ 3 * ((k - 1 : ℕ) : ℝ) * (n + L) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
  -- kind 1
  have hA1 : Real.logb 2 (T1.choose X1) ≤ k * ρ * Real.logb 2 (96 * Δ * L) := by
    have hρ1' : 1 ≤ ρ := le_trans (le_max_left _ _) hρ
    have hy : 1 ≤ k * ρ := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h := S28_width T1 X1 (k * ρ) (96 * Δ * L) hX1 hy (by nlinarith) (by
      have hT1r : (T1 : ℝ) ≤ k * ((∑ j, (D j).card : ℕ) : ℝ) := by exact_mod_cast hT1
      have hℓρ : (ℓ : ℝ) ≤ ρ := by exact_mod_cast le_trans (le_max_right _ _) hρ
      have hk0 : (0 : ℝ) ≤ k := by positivity
      have hp : (0 : ℝ) ≤ 32 * Δ * L := by positivity
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hDs hk0, mul_le_mul_of_nonneg_right hℓρ hp])
    push_cast at h; exact h
  rw [htw]
  linarith

end RingCSP.Steps
