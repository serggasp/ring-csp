module

public import RingCSP.Zamir.ZSBounds

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- Natural number bound: `zFamBase m ≤ 2^{25 · size(zLg m)}`. -/
private theorem ZRateFam_fam_le (m : ℕ) :
    zFamBase m ≤ 2 ^ (25 * Nat.size (zLg m)) := by
  obtain ⟨ht2, h1, h2⟩ := zLg_spec m
  obtain ⟨hs2, hs1, hs3⟩ := zSm_spec m
  have hσ1 : 1 < Nat.size (zLg m) := Nat.lt_size.2 (by rw [pow_one]; exact ht2)
  have hσt : zLg m < 2 ^ Nat.size (zLg m) := Nat.lt_size_self _
  unfold zFamBase zLamm zBm zEm zL2m zK2m
  generalize zSm m = s at *
  generalize zLg m = t at *
  generalize Nat.size t = σ at *
  have hsu : s ≤ t + 1 := by
    have := Nat.le_self_pow (by norm_num : (4:ℕ) ≠ 0) (s - 1)
    have := le_trans this hs1
    omega
  have hU1 : 1 ≤ 2 ^ σ := Nat.one_le_two_pow
  have hs' : s ≤ 2 ^ σ := by omega
  have hE : Nat.size (2 * m) + 1 ≤ 4 * 2 ^ σ := by
    have hp : 2 * m < 2 ^ (t + 2) := by
      have e : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by ring
      omega
    have := Nat.size_le.2 hp
    omega
  have hL : 2 * Nat.size (max 1 (4 * m * m)) + 4 ≤ 16 * 2 ^ σ := by
    have hp : max 1 (4 * m * m) < 2 ^ (2 * t + 4) := by
      have e : 2 ^ (2 * t + 4) = 4 * (2 ^ (t + 1) * 2 ^ (t + 1)) := by ring
      have hP : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
      have hmm : (m + 4) * (m + 4) < 2 ^ (t + 1) * 2 ^ (t + 1) := by nlinarith
      rw [e]
      apply max_lt
      · nlinarith
      · nlinarith
    have := Nat.size_le.2 hp
    omega
  have hBpos : 0 < 2 * m / s + 1 := Nat.succ_pos _
  have hBs : 2 * m < (2 * m / s + 1) * s := by
    have := Nat.lt_mul_div_succ (2 * m) (show 0 < s by omega)
    linarith [Nat.mul_comm s (2 * m / s + 1)]
  generalize 2 * m / s + 1 = B at *
  have hlt : (B + 8 * m + 16 * s * m) / B < 2 + 4 * s + 8 * s * s := by
    rw [Nat.div_lt_iff_lt_mul hBpos]
    have h3 : s * (2 * m) < s * (B * s) := by nlinarith
    nlinarith
  have hQ1 : (B + 8 * m + 16 * s * m) / B + 1 ≤ 14 * (s * s) := by nlinarith
  have hss : s * s ≤ (2 ^ σ) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hs' hs'
  have hA2 : (B + 8 * m + 16 * s * m) / B + 1 ≤ 14 * (2 ^ σ) ^ 2 := by nlinarith
  have hfin : (Nat.size (2 * m) + 1) *
      (((B + 8 * m + 16 * s * m) / B + 1) * (2 * Nat.size (max 1 (4 * m * m)) + 4)) ^ 2
        ≤ 2 ^ 18 * (2 ^ σ) ^ 7 := by
    have h1' := Nat.mul_le_mul hA2 hL
    have h2' := Nat.pow_le_pow_left h1' 2
    have h3' := Nat.mul_le_mul hE h2'
    calc _ ≤ 4 * 2 ^ σ * (14 * (2 ^ σ) ^ 2 * (16 * 2 ^ σ)) ^ 2 := h3'
      _ = 200704 * (2 ^ σ) ^ 7 := by ring
      _ ≤ 2 ^ 18 * (2 ^ σ) ^ 7 := by gcongr; norm_num
  calc _ ≤ 2 ^ 18 * (2 ^ σ) ^ 7 := hfin
    _ = 2 ^ (18 + 7 * σ) := by ring
    _ ≤ 2 ^ (25 * σ) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The family size: `zFamBase m ^ B ≤ D 2^{c₀ r(m)} (m+1)^D`. -/
theorem zFamBase_pow_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ D : ℕ, ∀ m : ℕ,
      ((zFamBase m ^ zBm m : ℕ) : ℝ) ≤ D * (2 : ℝ) ^ (c₀ * zRate m) * ((m : ℝ) + 1) ^ D := by
  obtain ⟨D, hD1, hD2⟩ : ∃ D : ℕ, 5 ^ 50 ≤ D ∧ 50 ≤ D :=
    ⟨5 ^ 50 + 50, Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  refine ⟨100, by norm_num, D, fun m => ?_⟩
  obtain ⟨ht2, h1, h2⟩ := zLg_spec m
  have hsr := zSm_real m
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hzlg : zLg m ≤ m + 4 := le_trans (Nat.lt_two_pow_self (n := zLg m)).le h1
  have ht2R : (2:ℝ) ≤ ((zLg m : ℕ) : ℝ) := by exact_mod_cast ht2
  have hzx : ((zLg m : ℕ) : ℝ) ≤ Real.logb 2 ((m:ℝ) + 4) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast h1
  have hxlt : Real.logb 2 ((m:ℝ) + 4) < ((zLg m : ℕ) : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
    have e : ((zLg m : ℕ) : ℝ) + 1 = (((zLg m + 1 : ℕ)) : ℝ) := by push_cast; ring
    rw [e, Real.rpow_natCast]
    exact_mod_cast h2
  have hzlgR : ((zLg m : ℕ) : ℝ) ≤ (m:ℝ) + 4 := by exact_mod_cast hzlg
  have hℓ1 := one_le_loglog m
  have hBr : ((zBm m : ℕ) : ℝ) ≤ 2 * (m:ℝ) / (zSm m : ℝ) + 1 := by
    have h := (Nat.cast_div_le (α := ℝ) (m := 2 * m) (n := zSm m))
    unfold zBm
    push_cast at h ⊢
    linarith
  obtain ⟨k, hk⟩ : ∃ k, Nat.size (zLg m) = k + 1 :=
    ⟨Nat.size (zLg m) - 1, by
      have : 1 < Nat.size (zLg m) := Nat.lt_size.2 (by rw [pow_one]; exact ht2)
      omega⟩
  have hk2 : 2 ^ k ≤ zLg m := Nat.lt_size.1 (by rw [hk]; omega)
  have hk2R : (2:ℝ) ^ k ≤ ((zLg m : ℕ) : ℝ) := by exact_mod_cast hk2
  have hkℓ : (k:ℝ) ≤ Real.logb 2 (Real.logb 2 ((m:ℝ) + 4)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_natCast]
    linarith
  have hσR : ((Nat.size (zLg m) : ℕ) : ℝ) ≤ 2 * Real.logb 2 (Real.logb 2 ((m:ℝ) + 4)) := by
    rw [hk]
    push_cast
    linarith
  have F7 : zFamBase m ^ zBm m ≤ 2 ^ (25 * Nat.size (zLg m) * zBm m) := by
    calc zFamBase m ^ zBm m ≤ (2 ^ (25 * Nat.size (zLg m))) ^ zBm m :=
          Nat.pow_le_pow_left (ZRateFam_fam_le m) _
      _ = 2 ^ (25 * Nat.size (zLg m) * zBm m) := by rw [← pow_mul]
  have hnatR : ((zFamBase m ^ zBm m : ℕ) : ℝ)
      ≤ (2:ℝ) ^ (((25 * Nat.size (zLg m) * zBm m : ℕ)) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast F7
  unfold zRate
  set xr : ℝ := Real.logb 2 ((m:ℝ) + 4) with hxr
  set lr : ℝ := Real.logb 2 xr with hlr
  have hxpos : 0 < xr := by linarith
  have hxs4 : xr < (zSm m : ℝ) ^ 4 := hsr.2
  have hsx : xr ^ (1/4:ℝ) ≤ (zSm m : ℝ) := by
    calc xr ^ (1/4:ℝ) ≤ ((zSm m : ℝ) ^ 4) ^ (1/4:ℝ) :=
          Real.rpow_le_rpow hxpos.le hxs4.le (by norm_num)
      _ = (zSm m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
  have hpos4 : 0 < xr ^ (1/4:ℝ) := Real.rpow_pos_of_pos hxpos _
  have hl0 : 0 ≤ lr := by linarith
  have hN : ((25 * Nat.size (zLg m) * zBm m : ℕ) : ℝ)
      ≤ 100 * (m * lr / xr ^ (1/4:ℝ)) + 50 * lr := by
    push_cast
    have hBnn : (0:ℝ) ≤ zBm m := Nat.cast_nonneg _
    have h1' : 25 * ((Nat.size (zLg m) : ℕ) : ℝ) * (zBm m : ℝ) ≤ 50 * lr * (zBm m : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hBnn
    have h2' : 50 * lr * (zBm m : ℝ) ≤ 50 * lr * (2 * (m:ℝ) / (zSm m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hBr (by linarith)
    have h3' : lr * m / (zSm m : ℝ) ≤ lr * m / xr ^ (1/4:ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg hl0 hm0) hpos4 hsx
    have h4' : 50 * lr * (2 * (m:ℝ) / (zSm m : ℝ) + 1)
        = 100 * (lr * m / (zSm m : ℝ)) + 50 * lr := by ring
    have h5' : (m:ℝ) * lr / xr ^ (1/4:ℝ) = lr * m / xr ^ (1/4:ℝ) := by ring
    rw [h5']
    linarith
  have h50 : (2:ℝ) ^ (50 * lr) = xr ^ (50:ℕ) := by
    have h2l : (2:ℝ) ^ lr = xr := Real.rpow_logb (by norm_num) (by norm_num) hxpos
    rw [← h2l, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hx5 : xr ≤ 5 * ((m:ℝ) + 1) := by linarith
  have hxpow : xr ^ (50:ℕ) ≤ (5 * ((m:ℝ) + 1)) ^ (50:ℕ) := pow_le_pow_left₀ hxpos.le hx5 50
  rw [mul_pow] at hxpow
  have hpowD : ((m:ℝ) + 1) ^ (50:ℕ) ≤ ((m:ℝ) + 1) ^ D :=
    pow_le_pow_right₀ (by linarith) hD2
  have h5D : (5:ℝ) ^ (50:ℕ) ≤ (D:ℝ) := by exact_mod_cast hD1
  have hpos2 : (0:ℝ) < (2:ℝ) ^ (100 * (m * lr / xr ^ (1/4:ℝ))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  calc ((zFamBase m ^ zBm m : ℕ) : ℝ)
      ≤ (2:ℝ) ^ (((25 * Nat.size (zLg m) * zBm m : ℕ)) : ℝ) := hnatR
    _ ≤ (2:ℝ) ^ (100 * (m * lr / xr ^ (1/4:ℝ)) + 50 * lr) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hN
    _ = (2:ℝ) ^ (100 * (m * lr / xr ^ (1/4:ℝ))) * xr ^ (50:ℕ) := by
        rw [Real.rpow_add (by norm_num), h50]
    _ ≤ (2:ℝ) ^ (100 * (m * lr / xr ^ (1/4:ℝ))) * ((5:ℝ) ^ (50:ℕ) * ((m:ℝ) + 1) ^ (50:ℕ)) :=
        mul_le_mul_of_nonneg_left hxpow hpos2.le
    _ ≤ (2:ℝ) ^ (100 * (m * lr / xr ^ (1/4:ℝ))) * ((D:ℝ) * ((m:ℝ) + 1) ^ D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h5D hpowD (by positivity) (by positivity)) hpos2.le
    _ = (D:ℝ) * (2:ℝ) ^ (100 * (m * lr / xr ^ (1/4:ℝ))) * ((m:ℝ) + 1) ^ D := by ring

end RingCSP.Zamir
